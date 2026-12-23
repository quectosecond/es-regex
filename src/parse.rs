//! The pattern parser: ECMA-262 2026 §22.2.1, the grammar
//! `Pattern[+UnicodeMode, ~UnicodeSetsMode, +NamedCaptureGroups]`, with the
//! early errors of §22.2.1.1.
//!
//! One pass over the pattern's characters, with their byte offsets, and an
//! **explicit stack of open groups instead of Rust recursion**: the pattern
//! is untrusted, and nesting is bounded by
//! [`Options::max_nesting_depth`], not by the thread's stack. Disjunction,
//! Alternative and Term are not functions calling each other; each open
//! group is a [`Frame`] holding where its alternatives and terms begin on
//! two shared stacks, and `|` and `)` fold those stacks into nodes.
//!
//! Under `u`, none of Annex B applies (B.1.2: "none of these extensions
//! change the syntax of Unicode patterns"), so every form only Annex B
//! allows is an error of kind [`ErrorKind::AnnexB`], whose message says the
//! syntax is valid only without the `u` flag. For `\k` that depends on the
//! whole pattern: without `u`, a pattern with a GroupName is parsed with
//! NamedCaptureGroups (B.1.2.9), where `\k` must begin `\k<name>` as under
//! `u`, so a malformed `\k` is an Annex B form only in a pattern with no
//! named group ([`has_group_name`]).
//!
//! Limits are checked as the structures they bound are built: the length
//! first, the nesting depth and group count as groups open, and a running
//! lower bound on the expanded size E as nodes are made (lowering checks E
//! itself).
//!
//! Early errors that need the whole pattern (a backreference number against
//! the group count, `\k<name>` against the names, MightBothParticipate) are
//! checked once parsing ends. A backreference outside the bounded class is
//! refused with [`ErrorKind::Backreference`] only after parsing and
//! lowering have passed (`backref.rs`), so that error means the pattern was
//! found valid. Property escapes are
//! resolved here against the Unicode tables (`unicode/mod.rs`), with their
//! early errors, and group names checked against ID_Start and ID_Continue.

use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::ast::{
    Assertion, Ast, ClassItem, Node, NodeId, NodeKind, Perl, Property, FLAG_I, FLAG_M, FLAG_S,
    NO_PARENT,
};
use crate::error::{AnnexB, Error, ErrorKind};
use crate::options::Options;
use crate::set::{CodePointSet, MAX};
use crate::unicode;

// Verus only (P3): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::ast::{children_before, kind_below, repeat_ordered, repeats_ordered};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

/// Parses `pattern` into an [`Ast`], or says why it is refused.
// Verus (P3): proven to return, on every pattern and every `Options`,
// without a panic or an overflow; the tree it returns has every child
// before its parent (`Ast::wf`), which the walks over it rely on. (P3b,
// the class check: and the facts `Ast::ordered` states, which lowering
// hands on to the backreference class check.)
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Ok(ast) ==> ast.wf(),
        r matches Ok(ast) ==> ast.ordered(),
))]
pub(crate) fn parse(pattern: &str, opts: &Options) -> Result<Ast, Error> {
    // Spans are `u32`; no option lifts that bound.
    let max = opts
        .max_pattern_len
        .min(usize::try_from(u32::MAX).unwrap_or(usize::MAX));
    if pattern.len() > max {
        return Err(Error::new(ErrorKind::PatternTooLong { max }, 0..0));
    }
    #[cfg(verus_keep_ghost)]
    proof! { crate::trusted::axiom_str_bytes(pattern); }
    let mut p = parser(pattern, opts);
    p.run()?;
    p.finish()
}

/// What the last term of the current alternative is, which decides whether
/// a quantifier may follow it (Term :: Atom Quantifier).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Last {
    /// No term yet: the start of an alternative.
    Nothing,
    /// An atom, which a quantifier may follow.
    Atom,
    /// A lookahead: quantifiable only under Annex B (QuantifiableAssertion).
    Lookahead,
    /// `^`, `$`, `\b`, `\B` or a lookbehind: never quantifiable.
    Assertion,
    /// A quantified atom: a second quantifier has nothing to repeat.
    Quantified,
}

/// What an open group is.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum FrameKind {
    /// The pattern itself: the bottom of the stack, never popped.
    Root,
    /// `(...)` or `(?<name>...)` (Some(group index)), or `(?:...)` (None).
    Group(Option<u32>),
    /// `(?ims-ims:...)` with at least one modifier.
    Modified { add: u8, remove: u8 },
    /// A lookaround.
    Look { behind: bool, negative: bool },
}

/// An open group: where its pieces start on the shared stacks.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Frame {
    kind: FrameKind,
    /// Byte offset of its `(`.
    start: usize,
    /// Its current alternative's terms are `terms[terms_base..]`.
    terms_base: usize,
    /// Its finished alternatives are `alts[alts_base..]`.
    alts_base: usize,
    /// Byte offset where its current alternative starts.
    alt_start: usize,
}

/// A named group, before the names are sorted.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Named {
    name: String,
    index: u32,
    /// The span of `(?<name>`.
    start: usize,
    end: usize,
}

/// A `\k<name>`, resolved once every name is known.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct NamedRef {
    name: String,
    node: NodeId,
    start: usize,
    end: usize,
}

/// One end of a class range, or a class escape.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum ClassAtom {
    Char(u32),
    Perl(Perl),
    Property(Property),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Parser<'a> {
    src: &'a str,
    /// Byte offset of the next character; always on a character boundary.
    pos: usize,
    opts: &'a Options,
    nodes: Vec<Node>,
    children: Vec<NodeId>,
    class_items: Vec<ClassItem>,
    /// The open groups, the root at the bottom.
    frames: Vec<Frame>,
    /// The terms of every open alternative, innermost last.
    terms: Vec<NodeId>,
    /// The finished alternatives of every open group, innermost last.
    alts: Vec<NodeId>,
    last: Last,
    group_count: u32,
    named: Vec<Named>,
    named_refs: Vec<NamedRef>,
    /// The DecimalEscape nodes, in source order.
    backrefs: Vec<NodeId>,
    /// ID_Start and ID_Continue, decoded when a group name first needs them
    /// (a code point outside ASCII).
    id_sets: Option<(CodePointSet, CodePointSet)>,
    /// A lower bound on the expanded size E of the IR the nodes made so far
    /// will lower to: the number of nodes other than non-capturing and
    /// modifier groups, each of which becomes an IR node that counts at
    /// least 1.
    expanded_lower: u64,
}

/// A byte offset as a span bound; [`parse`] refused patterns longer than
/// `u32::MAX`, so this never saturates.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == if x <= u32::MAX { x as u32 } else { u32::MAX },
))]
fn off(x: usize) -> u32 {
    u32::try_from(x).unwrap_or(u32::MAX)
}

/// SyntaxCharacter (§22.2.1), and `/`: the characters IdentityEscape takes
/// under `u` outside a class.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_syntax_or_slash(c: char) -> bool {
    matches!(
        c,
        '^' | '$' | '\\' | '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '|' | '/'
    )
}

/// Compares two DecimalDigits by their mathematical values, exactly, for
/// numbers of any length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn cmp_decimal(a: &str, b: &str) -> Ordering {
    let a = a.trim_start_matches('0');
    let b = b.trim_start_matches('0');
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

/// DecimalDigits at the start of `b`: its value, saturated, and its length.
// Verus (P3): a function with a loop, where it was a closure in
// `braced_quantifier` over `take_while(..).count()` and a `fold`, which
// this Verus's vstd does not specify (and an attribute on a closure bound
// by `let` is unstable Rust).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.1 <= b@.len(),
))]
fn digits(b: &[u8]) -> (u64, usize) {
    let mut v = 0u64;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= b.len(),
        decreases b@.len() - n,
    ))]
    while let Some(&d) = b.get(n) {
        if !d.is_ascii_digit() {
            break;
        }
        v = v.saturating_mul(10).saturating_add(u64::from(d - b'0'));
        n += 1;
    }
    (v, n)
}

/// A parser at the start of `src`.
// Verus (P3): a free function, where it was `Parser::new`: on an associated
// function without a receiver, `verus_spec`'s `ensures` makes this Verus
// report `cannot find function` (as `pikevm::sparse_set`). `src` holds at
// most `isize::MAX` bytes (`trusted::axiom_str_bytes`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        src.spec_bytes().len() <= isize::MAX,
    ensures
        r.wf(),
        r.src == src,
        r.opts == opts,
))]
fn parser<'a>(src: &'a str, opts: &'a Options) -> Parser<'a> {
    Parser {
        src,
        pos: 0,
        opts,
        nodes: Vec::new(),
        children: Vec::new(),
        class_items: Vec::new(),
        frames: alloc::vec![Frame {
            kind: FrameKind::Root,
            start: 0,
            terms_base: 0,
            alts_base: 0,
            alt_start: 0,
        }],
        terms: Vec::new(),
        alts: Vec::new(),
        last: Last::Nothing,
        group_count: 0,
        named: Vec::new(),
        named_refs: Vec::new(),
        backrefs: Vec::new(),
        id_sets: None,
        expanded_lower: 0,
    }
}

impl<'a> Parser<'a> {
    // ---- characters ----

    // Verus (P3): a character exactly when one begins at `pos` (`at_char`),
    // ending within the pattern: what every loop's progress rests on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Some <==> self.at_char(),
            r matches Some(c) ==> self.pos + c.len_utf8() <= self.src_len(),
    ))]
    fn peek(&self) -> Option<char> {
        #[cfg(verus_keep_ghost)]
        proof! { lemma_str(self.src); }
        self.src.get(self.pos..)?.chars().next()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn peek2(&self) -> Option<char> {
        let mut it = self.src.get(self.pos..)?.chars();
        it.next();
        it.next()
    }

    // Verus (P3): past the character `peek` finds, if any; nothing else
    // changes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
            r is Some <==> old(self).at_char(),
            r is Some ==> old(self).pos < final(self).pos,
            r is None ==> final(self).pos == old(self).pos,
    ))]
    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    // Verus (P3): past `c` if it is next; nothing else changes. A `match`,
    // where it was `if self.peek() == Some(c)`: this Verus's vstd does not
    // specify `==` on `Option<char>`, and `c`'s length needs `c` to be the
    // character found.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
            r ==> old(self).pos < final(self).pos,
            !r ==> final(self).pos == old(self).pos,
    ))]
    fn eat(&mut self, c: char) -> bool {
        match self.peek() {
            Some(x) if x == c => {
                self.pos += c.len_utf8();
                true
            }
            _ => false,
        }
    }

    /// The offset just past the next character (or the end): the end of an
    /// error span that includes the character that broke a rule.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
    ))]
    fn pos_incl(&self) -> usize {
        self.pos + self.peek().map_or(0, char::len_utf8)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn err(kind: ErrorKind, start: usize, end: usize) -> Error {
        Error::new(kind, start..end)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn annex_b(form: AnnexB, start: usize, end: usize) -> Error {
        Error::new(ErrorKind::AnnexB(form), start..end)
    }

    /// Four hex digits, consumed only if all four are there.
    // Verus (P3): four bytes on, or none, and at most 0xFFFF.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
            r is None ==> final(self).pos == old(self).pos,
            r matches Some(v) ==> v <= 0xFFFF,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn hex4(&mut self) -> Option<u32> {
        let b = self.src.as_bytes().get(self.pos..)?.get(..4)?;
        let mut v = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == 4,
                it.index() == 0 ==> v == 0,
                it.index() == 1 ==> v < 0x10,
                it.index() == 2 ==> v < 0x100,
                it.index() == 3 ==> v < 0x1000,
                it.index() == 4 ==> v < 0x1_0000,
        ))]
        for &x in b {
            v = v * 16 + char::from(x).to_digit(16)?;
        }
        // Four ASCII bytes: `pos + 4` is a character boundary.
        self.pos += 4;
        Some(v)
    }

    // ---- nodes ----

    /// Makes a node, within the limits: ids are `u32` with [`NO_PARENT`]
    /// reserved, and the running lower bound on E must stay within
    /// [`Options::max_expanded_size`], so that a pattern over it is refused
    /// as soon as the bound passes it rather than after the whole tree is
    /// built.
    // Verus (P3): the node is added at the end, its children before it.
    // (P3b, the class check: a repetition's bounds in order.)
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            kind_below(kind, old(self).nodes@.len() as int, old(self).children@),
            repeat_ordered(kind),
        ensures
            r is Ok ==> {
                &&& final(self).wf()
                &&& *final(self) == Self {
                    nodes: final(self).nodes,
                    expanded_lower: final(self).expanded_lower,
                    ..*old(self)
                }
                &&& final(self).nodes@.len() == old(self).nodes@.len() + 1
            },
            r matches Ok(id) ==> id == old(self).nodes@.len(),
    ))]
    fn node(&mut self, kind: NodeKind, start: usize, end: usize) -> Result<NodeId, Error> {
        let id = u32::try_from(self.nodes.len())
            .ok()
            .filter(|&id| id != NO_PARENT)
            .ok_or_else(|| Self::err(ErrorKind::TooManyNodes { max: NO_PARENT }, start, end))?;
        if !matches!(
            kind,
            NodeKind::Group { capture: None, .. } | NodeKind::Modified { .. }
        ) {
            self.expanded_lower += 1;
            if self.expanded_lower > u64::from(self.opts.max_expanded_size) {
                return Err(Self::err(
                    ErrorKind::ExpandedSizeTooLarge {
                        max: self.opts.max_expanded_size,
                    },
                    start,
                    end,
                ));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = self.nodes@; }
        self.nodes.push(Node {
            kind,
            start: off(start),
            end: off(end),
            parent: NO_PARENT,
        });
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_push_node(before, self.nodes@, self.children@);
            lemma_push_ordered(before, self.nodes@);
        }
        Ok(id)
    }

    // Verus (P3): a parent set, no node's kind changed.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            *final(self) == (Self { nodes: final(self).nodes, ..*old(self) }),
            final(self).nodes@.len() == old(self).nodes@.len(),
    ))]
    fn adopt(&mut self, parent: NodeId, child: NodeId) {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = self.nodes@; }
        if let Some(n) = self.nodes.get_mut(child as usize) {
            n.parent = parent;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_same_kinds(before, self.nodes@, self.children@);
            lemma_kinds_ordered(before, self.nodes@);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn node_start(&self, id: NodeId) -> usize {
        self.nodes.get(id as usize).map_or(0, |n| n.start as usize)
    }

    /// Ends a term that is a single node spanning `start..self.pos`.
    // Verus (P3): the node's children come before it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            kind_below(kind, old(self).nodes@.len() as int, old(self).children@),
            repeat_ordered(kind),
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self))
                && final(self).pos == old(self).pos,
    ))]
    fn push_term(&mut self, kind: NodeKind, start: usize, last: Last) -> Result<NodeId, Error> {
        let id = self.node(kind, start, self.pos)?;
        self.terms.push(id);
        self.last = last;
        Ok(id)
    }

    // Verus (P3): the innermost open group, whose alternatives begin within
    // `alts`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.alts_base <= self.alts@.len(),
            r.start <= self.src_len(),
            self.frames@.len() > 0 ==> r == self.frames@.last(),
            self.frames@.len() == 0 ==> r.alts_base == 0,
    ))]
    fn frame(&self) -> Frame {
        // The root frame is never popped, so there is always one.
        self.frames.last().copied().unwrap_or(Frame {
            kind: FrameKind::Root,
            start: 0,
            terms_base: 0,
            alts_base: 0,
            alt_start: 0,
        })
    }

    /// Folds the current alternative's terms (Alternative) into one node:
    /// `Empty`, the single term, or a `Concat`.
    // Verus (P3): the node it returns is held by the caller (`holds(1)`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).holds(1)
                && final(self).read_from(old(self)) && final(self).pos == old(self).pos,
            r matches Ok(id) ==> id < final(self).nodes@.len(),
    ))]
    fn finish_alternative(&mut self, end: usize) -> Result<NodeId, Error> {
        let f = self.frame();
        let base = f.terms_base.min(self.terms.len());
        match self.terms.len() - base {
            0 => self.node(NodeKind::Empty, f.alt_start, end),
            1 => Ok(self.terms.pop().unwrap_or_default()),
            n => {
                let first = off(self.children.len());
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost c0 = self.children@; }
                self.children.extend_from_slice(&self.terms[base..]);
                self.terms.truncate(base);
                #[cfg(verus_keep_ghost)]
                proof! { lemma_children_grow(self.nodes@, c0, self.children@); }
                let len = off(n);
                let id = self.node(NodeKind::Concat { first, len }, f.alt_start, end)?;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.wf(),
                        self.read_from(&*old(self)),
                        self.pos == old(self).pos,
                        self.holds(1),
                        id < self.nodes@.len(),
                        first + n == self.children@.len(),
                ))]
                for i in first as usize..first as usize + n {
                    let c = self.children[i];
                    self.adopt(id, c);
                }
                Ok(id)
            }
        }
    }

    /// Folds the current group's alternatives (Disjunction) into one node:
    /// the single alternative, or an `Alt`.
    // Verus (P3): as `finish_alternative`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).holds(1)
                && final(self).read_from(old(self)) && final(self).pos == old(self).pos,
            r matches Ok(id) ==> id < final(self).nodes@.len(),
    ))]
    fn finish_disjunction(&mut self, end: usize) -> Result<NodeId, Error> {
        let alt = self.finish_alternative(end)?;
        self.alts.push(alt);
        let base = self.frame().alts_base.min(self.alts.len());
        let n = self.alts.len() - base;
        if n == 1 {
            return Ok(self.alts.pop().unwrap_or_default());
        }
        let first = off(self.children.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost c0 = self.children@; }
        self.children.extend_from_slice(&self.alts[base..]);
        self.alts.truncate(base);
        #[cfg(verus_keep_ghost)]
        proof! { lemma_children_grow(self.nodes@, c0, self.children@); }
        let start = self.node_start(self.children[first as usize]);
        let id = self.node(NodeKind::Alt { first, len: off(n) }, start, end)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.read_from(&*old(self)),
                self.pos == old(self).pos,
                self.holds(1),
                id < self.nodes@.len(),
                first + n == self.children@.len(),
        ))]
        for i in first as usize..first as usize + n {
            let c = self.children[i];
            self.adopt(id, c);
        }
        Ok(id)
    }

    // ---- the main loop ----

    // Verus (P3): every iteration moves `pos` on or returns, so the loop
    // ends within the pattern's length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self)),
    ))]
    fn run(&mut self) -> Result<(), Error> {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.read_from(old(self)),
            decreases self.src_len() - self.pos,
        ))]
        while let Some(c) = self.peek() {
            let start = self.pos;
            match c {
                '|' => {
                    let alt = self.finish_alternative(start)?;
                    self.alts.push(alt);
                    self.bump();
                    if let Some(f) = self.frames.last_mut() {
                        f.alt_start = self.pos;
                    }
                    self.last = Last::Nothing;
                }
                '(' => self.open_group()?,
                ')' => self.close_group()?,
                '*' | '+' | '?' => {
                    self.bump();
                    let (min, max) = match c {
                        '*' => (0, None),
                        '+' => (1, None),
                        _ => (0, Some(1)),
                    };
                    self.quantifier(start, min, max)?;
                }
                '{' => match self.braced_quantifier()? {
                    Some((min, max)) => self.quantifier(start, min, max)?,
                    // ExtendedPatternCharacter (B.1.2): `{` as a literal.
                    None => return Err(Self::annex_b(AnnexB::LoneBrace, start, start + 1)),
                },
                '}' => return Err(Self::annex_b(AnnexB::LoneCloseBrace, start, start + 1)),
                ']' => return Err(Self::annex_b(AnnexB::LoneCloseBracket, start, start + 1)),
                '[' => self.class()?,
                '^' | '$' => {
                    self.bump();
                    let a = if c == '^' {
                        Assertion::Start
                    } else {
                        Assertion::End
                    };
                    self.push_term(NodeKind::Assert(a), start, Last::Assertion)?;
                }
                '.' => {
                    self.bump();
                    self.push_term(NodeKind::Dot, start, Last::Atom)?;
                }
                '\\' => self.atom_escape()?,
                // PatternCharacter: SourceCharacter but not SyntaxCharacter.
                _ => {
                    self.bump();
                    self.push_term(NodeKind::Char(u32::from(c)), start, Last::Atom)?;
                }
            }
        }
        // The end of the pattern: every group must be closed.
        if self.frames.len() > 1 {
            let s = self.frame().start;
            return Err(Self::err(ErrorKind::UnclosedGroup, s, s + 1));
        }
        Ok(())
    }

    /// A quantifier `start..self.pos` (its `?` not yet read) applied to the
    /// last term.
    // Verus (P3b, the class check): its bounds in order, as the repetition
    // it makes keeps them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            max matches Some(m) ==> min <= m,
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self)),
    ))]
    fn quantifier(&mut self, start: usize, min: u64, max: Option<u64>) -> Result<(), Error> {
        let greedy = !self.eat('?');
        match self.last {
            Last::Atom => {}
            Last::Lookahead => {
                return Err(Self::annex_b(AnnexB::QuantifiedLookahead, start, self.pos))
            }
            Last::Assertion => {
                return Err(Self::err(ErrorKind::QuantifiedAssertion, start, self.pos))
            }
            Last::Nothing | Last::Quantified => {
                return Err(Self::err(ErrorKind::NothingToRepeat, start, self.pos))
            }
        }
        let Some(body) = self.terms.pop() else {
            return Err(Self::err(ErrorKind::NothingToRepeat, start, self.pos));
        };
        let bstart = self.node_start(body);
        let id = self.node(
            NodeKind::Repeat {
                min,
                max,
                greedy,
                body,
            },
            bstart,
            self.pos,
        )?;
        self.adopt(id, body);
        self.terms.push(id);
        self.last = Last::Quantified;
        Ok(())
    }

    /// At a `{`: the braced QuantifierPrefix `{n}`, `{n,}` or `{n,m}`
    /// (consumed), or `None` if the text is not one (nothing consumed).
    // Verus (P3): `pos` moves on exactly when it is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
            r matches Ok(Some(_)) ==> old(self).pos < final(self).pos,
            !(r matches Ok(Some(_))) ==> final(self).pos == old(self).pos,
            r matches Ok(Some((min, Some(max)))) ==> min <= max,
    ))]
    fn braced_quantifier(&mut self) -> Result<Option<(u64, Option<u64>)>, Error> {
        let start = self.pos;
        let rest = self.src.as_bytes().get(start + 1..).unwrap_or(&[]);
        let (min, n1) = digits(rest);
        if n1 == 0 {
            return Ok(None);
        }
        let after = &rest[n1..];
        let (max, len) = match after.first() {
            Some(b'}') => (Some(min), n1 + 1),
            Some(b',') => match after.get(1) {
                Some(b'}') => (None, n1 + 2),
                _ => {
                    let (max, n2) = digits(&after[1..]);
                    // Verus (P3): `matches!`, where it was `!= Some(&b'}')`,
                    // which this Verus's vstd does not specify for a
                    // reference.
                    if n2 == 0 || !matches!(after.get(1 + n2), Some(b'}')) {
                        return Ok(None);
                    }
                    // §22.2.1.1: "It is a Syntax Error if the MV of the first
                    // DecimalDigits is larger than the MV of the second."
                    // Saturated values decide unless both saturated.
                    let out_of_order = if min == u64::MAX && max == u64::MAX {
                        let a = core::str::from_utf8(&rest[..n1]).unwrap_or("");
                        let b = core::str::from_utf8(&after[1..1 + n2]).unwrap_or("");
                        cmp_decimal(a, b) == Ordering::Greater
                    } else {
                        min > max
                    };
                    let end = start + 1 + n1 + 1 + n2 + 1;
                    if out_of_order {
                        return Err(Self::err(ErrorKind::QuantifierOutOfOrder, start, end));
                    }
                    (Some(max), n1 + 1 + n2 + 1)
                }
            },
            _ => return Ok(None),
        };
        // All ASCII: `start + 1 + len` is a character boundary.
        self.pos = start + 1 + len;
        Ok(Some((min, max)))
    }

    // ---- groups ----

    // Verus (P3): past the `(` at `pos`, at least.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).at_char(),
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self))
                && old(self).pos < final(self).pos,
    ))]
    fn open_group(&mut self) -> Result<(), Error> {
        let start = self.pos;
        self.bump(); // `(`
        if self.frames.len() > self.opts.max_nesting_depth as usize {
            return Err(Self::err(
                ErrorKind::NestingTooDeep {
                    max: self.opts.max_nesting_depth,
                },
                start,
                start + 1,
            ));
        }
        let kind = if self.eat('?') {
            match self.peek() {
                Some(':') => {
                    self.bump();
                    FrameKind::Group(None)
                }
                Some('=') | Some('!') => {
                    let negative = self.bump() == Some('!');
                    FrameKind::Look {
                        behind: false,
                        negative,
                    }
                }
                Some('<') => {
                    self.bump();
                    if self.eat('=') {
                        FrameKind::Look {
                            behind: true,
                            negative: false,
                        }
                    } else if self.eat('!') {
                        FrameKind::Look {
                            behind: true,
                            negative: true,
                        }
                    } else {
                        // GroupSpecifier :: ? GroupName
                        let name = self.group_name(start)?;
                        let index = self.new_group(start)?;
                        self.named.push(Named {
                            name,
                            index,
                            start,
                            end: self.pos,
                        });
                        FrameKind::Group(Some(index))
                    }
                }
                Some('i' | 'm' | 's' | '-') => self.modifiers(start)?,
                _ => {
                    return Err(Self::err(ErrorKind::InvalidGroup, start, self.pos_incl()));
                }
            }
        } else {
            FrameKind::Group(Some(self.new_group(start)?))
        };
        self.frames.push(Frame {
            kind,
            start,
            terms_base: self.terms.len(),
            alts_base: self.alts.len(),
            alt_start: self.pos,
        });
        self.last = Last::Nothing;
        Ok(())
    }

    /// Numbers a new capturing group, within the limit.
    // Verus (P3): a group's `(` was read since the last group was numbered,
    // so the count stays within `pos`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).group_count < old(self).pos,
        ensures
            *final(self) == (Self { group_count: final(self).group_count, ..*old(self) }),
            r is Ok ==> final(self).wf(),
    ))]
    fn new_group(&mut self, start: usize) -> Result<u32, Error> {
        let max = self.opts.max_groups;
        match self.group_count.checked_add(1) {
            Some(n) if n <= max => {
                self.group_count = n;
                Ok(n)
            }
            _ => Err(Self::err(ErrorKind::TooManyGroups { max }, start, self.pos)),
        }
    }

    /// `(?` RegularExpressionModifiers [`-` RegularExpressionModifiers] `:`,
    /// with the early errors of §22.2.1.1 for both forms of Atom.
    // Verus (P3): only `pos` moves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
    ))]
    fn modifiers(&mut self, start: usize) -> Result<FrameKind, Error> {
        let mut sides = [0u8; 2];
        let mut side = 0;
        let mut dash = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.moved_from(old(self)),
                side < 2,
            decreases self.src_len() - self.pos,
        ))]
        loop {
            let cs = self.pos;
            match self.peek() {
                Some(':') => {
                    self.bump();
                    break;
                }
                Some('-') if !dash => {
                    self.bump();
                    dash = true;
                    side = 1;
                }
                Some(c @ ('i' | 'm' | 's')) => {
                    self.bump();
                    let bit = match c {
                        'i' => FLAG_I,
                        'm' => FLAG_M,
                        _ => FLAG_S,
                    };
                    // "It is a Syntax Error if the source text matched by
                    // RegularExpressionModifiers contains the same code point
                    // more than once."
                    if sides[side] & bit != 0 {
                        return Err(Self::err(ErrorKind::ModifierRepeated, cs, self.pos));
                    }
                    sides[side] |= bit;
                }
                // Anything else, `(?i)` included: RegularExpressionModifier
                // is one of i, m, s, and the list ends with `:`.
                _ => return Err(Self::err(ErrorKind::InvalidGroup, start, self.pos_incl())),
            }
        }
        // Verus (P3): the two sides by index, where it was `let [add, remove] =
        // sides`, a slice pattern, which this Verus does not support.
        let (add, remove) = (sides[0], sides[1]);
        if dash {
            // "It is a Syntax Error if the source text matched by the first
            // RegularExpressionModifiers and the source text matched by the
            // second RegularExpressionModifiers are both empty."
            if add == 0 && remove == 0 {
                return Err(Self::err(ErrorKind::ModifiersEmpty, start, self.pos));
            }
            // "... if any code point in the source text matched by the first
            // RegularExpressionModifiers is also contained in the source text
            // matched by the second RegularExpressionModifiers."
            if add & remove != 0 {
                return Err(Self::err(
                    ErrorKind::ModifierAddedAndRemoved,
                    start,
                    self.pos,
                ));
            }
        }
        Ok(if add == 0 && remove == 0 {
            FrameKind::Group(None) // `(?:`
        } else {
            FrameKind::Modified { add, remove }
        })
    }

    // Verus (P3): past the `)` at `pos`, at least.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).at_char(),
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self))
                && old(self).pos < final(self).pos,
    ))]
    fn close_group(&mut self) -> Result<(), Error> {
        let close = self.pos;
        if self.frames.len() <= 1 {
            return Err(Self::err(ErrorKind::UnmatchedCloseParen, close, close + 1));
        }
        self.bump(); // `)`
        let body = self.finish_disjunction(close)?;
        let Some(f) = self.frames.pop() else {
            return Err(Self::err(ErrorKind::UnmatchedCloseParen, close, close + 1));
        };
        let (kind, last) = match f.kind {
            FrameKind::Group(capture) => (NodeKind::Group { capture, body }, Last::Atom),
            FrameKind::Modified { add, remove } => {
                (NodeKind::Modified { add, remove, body }, Last::Atom)
            }
            FrameKind::Look { behind, negative } => (
                NodeKind::Look {
                    behind,
                    negative,
                    body,
                },
                if behind {
                    Last::Assertion
                } else {
                    Last::Lookahead
                },
            ),
            FrameKind::Root => {
                return Err(Self::err(ErrorKind::UnmatchedCloseParen, close, close + 1))
            }
        };
        let id = self.push_term(kind, f.start, last)?;
        self.adopt(id, body);
        Ok(())
    }

    /// GroupName :: `<` RegExpIdentifierName `>`, its `<` already read;
    /// returns the name's code points as a string (escapes resolved).
    ///
    /// RegExpIdentifierStart is IdentifierStartChar (UnicodeIDStart, that is
    /// ID_Start, or `$` or `_`) or `\` RegExpUnicodeEscapeSequence[+UnicodeMode]
    /// whose value is one; RegExpIdentifierPart is IdentifierPartChar
    /// (UnicodeIDContinue, that is ID_Continue, or `$`, ZWNJ or ZWJ) or such
    /// an escape (§22.2.1, §22.2.1.1; ECMA-262 §12.7). ASCII is decided
    /// here, any other code point by the Unicode tables (`unicode/mod.rs`).
    /// Surrogates are never either.
    // Verus (P3): only `pos` and the decoded tables change; past the `>`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            *final(self) == (Self { pos: final(self).pos, id_sets: final(self).id_sets, ..*old(self) }),
            old(self).pos <= final(self).pos,
            r is Ok ==> old(self).pos < final(self).pos,
    ))]
    fn group_name(&mut self, start: usize) -> Result<String, Error> {
        let mut name = String::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                *self == (Self { pos: self.pos, id_sets: self.id_sets, ..*old(self) }),
                old(self).pos <= self.pos,
            decreases self.src_len() - self.pos,
        ))]
        loop {
            let cs = self.pos;
            let cp = match self.bump() {
                None => return Err(Self::err(ErrorKind::InvalidGroupName, start, self.pos)),
                Some('>') if !name.is_empty() => return Ok(name),
                Some('\\') => {
                    if !self.eat('u') {
                        return Err(Self::err(ErrorKind::InvalidGroupName, cs, self.pos_incl()));
                    }
                    match self.unicode_escape() {
                        Some(v) => v,
                        None => return Err(Self::err(ErrorKind::InvalidGroupName, cs, self.pos)),
                    }
                }
                Some(c) => u32::from(c),
            };
            let first = name.is_empty();
            let ok = match u8::try_from(cp) {
                Ok(b) if b.is_ascii() => {
                    b.is_ascii_alphabetic()
                        || b == b'$'
                        || b == b'_'
                        || (!first && b.is_ascii_digit())
                }
                _ if (0xD800..=0xDFFF).contains(&cp) => false,
                // ZWNJ and ZWJ: IdentifierPartChar, not IdentifierStartChar.
                _ if cp == 0x200C || cp == 0x200D => !first,
                _ => {
                    let (id_start, id_continue) = self.id_sets.get_or_insert_with(unicode::id_sets);
                    if first {
                        id_start.contains(cp)
                    } else {
                        id_continue.contains(cp)
                    }
                }
            };
            match char::from_u32(cp) {
                Some(c) if ok => name.push(c),
                _ => return Err(Self::err(ErrorKind::InvalidGroupName, cs, self.pos)),
            }
        }
    }

    // ---- escapes ----

    /// `\` AtomEscape, outside a class.
    // Verus (P3): past the `\` at `pos`, at least.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).at_char(),
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self))
                && old(self).pos < final(self).pos,
    ))]
    fn atom_escape(&mut self) -> Result<(), Error> {
        let start = self.pos;
        self.bump(); // `\`
        let Some(c) = self.peek() else {
            return Err(Self::err(ErrorKind::TrailingBackslash, start, self.pos));
        };
        match c {
            'b' | 'B' => {
                self.bump();
                let a = if c == 'b' {
                    Assertion::WordBoundary
                } else {
                    Assertion::NotWordBoundary
                };
                self.push_term(NodeKind::Assert(a), start, Last::Assertion)?;
            }
            // DecimalEscape :: NonZeroDigit DecimalDigits? [lookahead ∉
            // DecimalDigit]: every following digit belongs to it.
            '1'..='9' => {
                let mut n: u32 = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.wf(),
                        self.moved_from(old(self)),
                        old(self).pos < self.pos,
                    decreases self.src_len() - self.pos,
                ))]
                while let Some(d) = self.peek().and_then(|c| c.to_digit(10)) {
                    self.bump();
                    n = n.saturating_mul(10).saturating_add(d);
                }
                let id = self.push_term(NodeKind::Backref(n), start, Last::Atom)?;
                self.backrefs.push(id);
            }
            'd' | 'D' | 's' | 'S' | 'w' | 'W' => {
                self.bump();
                self.push_term(NodeKind::Perl(perl(c)), start, Last::Atom)?;
            }
            'p' | 'P' => {
                let p = self.property(start)?;
                self.push_term(NodeKind::Property(p), start, Last::Atom)?;
            }
            // [+NamedCaptureGroups] k GroupName: under `u` a `\k` must name a
            // group. Without `u` the same holds in a pattern with a named
            // group (B.1.2.9); in one with none, `\k` is an identity escape.
            'k' => {
                self.bump();
                if !self.eat('<') {
                    return Err(if has_group_name(self.src) {
                        Self::err(ErrorKind::KWithoutGroupName, start, self.pos)
                    } else {
                        Self::annex_b(AnnexB::BareK, start, self.pos)
                    });
                }
                let name = match self.group_name(start) {
                    Ok(name) => name,
                    Err(e) if !has_group_name(self.src) => {
                        return Err(Self::annex_b(AnnexB::BareK, start, e.span().end))
                    }
                    Err(e) => return Err(e),
                };
                let node = self.push_term(
                    NodeKind::NamedBackref { first: 0, len: 0 },
                    start,
                    Last::Atom,
                )?;
                self.named_refs.push(NamedRef {
                    name,
                    node,
                    start,
                    end: self.pos,
                });
            }
            _ => {
                let cp = self.character_escape(start, false)?;
                self.push_term(NodeKind::Char(cp), start, Last::Atom)?;
            }
        }
        Ok(())
    }

    /// CharacterEscape, after the `\` at `start`: the code point it denotes.
    /// `in_class` admits ClassEscape's `\-`.
    // Verus (P3): only `pos` moves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
    ))]
    fn character_escape(&mut self, start: usize, in_class: bool) -> Result<u32, Error> {
        let Some(c) = self.bump() else {
            return Err(Self::err(ErrorKind::TrailingBackslash, start, self.pos));
        };
        Ok(match c {
            // ControlEscape.
            'f' => 0x0C,
            'n' => 0x0A,
            'r' => 0x0D,
            't' => 0x09,
            'v' => 0x0B,
            // `c` AsciiLetter: the letter's value modulo 32.
            'c' => match self.peek() {
                Some(l) if l.is_ascii_alphabetic() => {
                    self.bump();
                    u32::from(l) % 32
                }
                _ => return Err(Self::annex_b(AnnexB::ControlEscape, start, self.pos)),
            },
            // `0` [lookahead ∉ DecimalDigit]; with a digit after it, a
            // LegacyOctalEscapeSequence (B.1.2).
            '0' => {
                if self.peek().is_some_and(|d| d.is_ascii_digit()) {
                    return Err(Self::annex_b(AnnexB::LegacyOctal, start, self.pos_incl()));
                }
                0
            }
            // HexEscapeSequence :: x HexDigit HexDigit.
            'x' => {
                let b = self.src.as_bytes().get(self.pos..).unwrap_or(&[]);
                // Verus (P3): the closures' types written out, where they
                // were `|&x| char::from(x).to_digit(16)`, for their
                // postcondition, a digit below 16, which a closure's
                // specification needs in this Verus.
                match (
                    b.first().and_then(
                        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(d) ==> d < 16))]
                        |x: &u8| -> Option<u32> { char::from(*x).to_digit(16) },
                    ),
                    b.get(1).and_then(
                        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(d) ==> d < 16))]
                        |x: &u8| -> Option<u32> { char::from(*x).to_digit(16) },
                    ),
                ) {
                    (Some(h), Some(l)) => {
                        self.pos += 2;
                        h * 16 + l
                    }
                    _ => return Err(Self::annex_b(AnnexB::HexEscape, start, self.pos)),
                }
            }
            // RegExpUnicodeEscapeSequence[+UnicodeMode].
            'u' => match self.unicode_escape() {
                Some(v) => v,
                None => return Err(Self::annex_b(AnnexB::UnicodeEscape, start, self.pos)),
            },
            // IdentityEscape[+UnicodeMode] :: SyntaxCharacter | `/`; and
            // ClassEscape :: [+UnicodeMode] `-`.
            c if is_syntax_or_slash(c) || (in_class && c == '-') => u32::from(c),
            _ => return Err(Self::annex_b(AnnexB::IdentityEscape, start, self.pos)),
        })
    }

    /// RegExpUnicodeEscapeSequence[+UnicodeMode], after its `u`:
    /// `u{` CodePoint `}` (any number of hex digits, value at most 10FFFF),
    /// `u` HexLeadSurrogate `\u` HexTrailSurrogate (one code point), or `u`
    /// Hex4Digits (which may be a lone surrogate). `None` if malformed.
    // Verus (P3): only `pos` moves; a value of `u{...}` stays within
    // 0x10FFFF as its digits are read, so it cannot overflow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
    ))]
    fn unicode_escape(&mut self) -> Option<u32> {
        if self.eat('{') {
            let mut v = 0u32;
            let mut any = false;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    self.moved_from(old(self)),
                    v <= MAX,
                decreases self.src_len() - self.pos,
            ))]
            // Verus (P3): the closure's return type written out, for its
            // postcondition, a digit below 16 (as `\x`'s).
            while let Some(d) = self.peek().and_then(
                #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(d) ==> d < 16))]
                |c| -> Option<u32> { c.to_digit(16) },
            ) {
                self.bump();
                any = true;
                // v <= MAX before the step, so this cannot overflow.
                v = v * 16 + d;
                if v > MAX {
                    return None;
                }
            }
            return (any && self.eat('}')).then_some(v);
        }
        let v = self.hex4()?;
        if (0xD800..=0xDBFF).contains(&v) {
            let save = self.pos;
            if self.eat('\\') && self.eat('u') {
                if let Some(t) = self.hex4() {
                    if (0xDC00..=0xDFFF).contains(&t) {
                        #[cfg(verus_keep_ghost)]
                        proof! { lemma_surrogates((v - 0xD800) as u32); }
                        return Some(0x1_0000 + ((v - 0xD800) << 10) + (t - 0xDC00));
                    }
                }
            }
            self.pos = save;
        }
        Some(v)
    }

    /// The ASCII letters, digits and `_` at `pos`, consumed: their span.
    // Verus (P3): a method, where it was a closure in `property` taking the
    // parser (an attribute on a closure bound by `let` is unstable Rust).
    // Only `pos` moves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
    ))]
    fn word(&mut self) -> (usize, usize) {
        let s = self.pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.moved_from(old(self)),
            decreases self.src_len() - self.pos,
        ))]
        while self
            .peek()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            self.bump();
        }
        (s, self.pos)
    }

    /// `\p{...}` or `\P{...}` (CharacterClassEscape[+UnicodeMode]), at the
    /// `p` of the escape starting at `start`.
    ///
    /// UnicodePropertyValueExpression :: UnicodePropertyName `=`
    /// UnicodePropertyValue | LoneUnicodePropertyNameOrValue, where a name
    /// is ASCII letters and `_`, and a value or lone name may hold digits
    /// too. The early errors of §22.2.1.1, in order: the name of
    /// `name=value` must be one of Table 64's six
    /// ([`ErrorKind::UnknownPropertyName`]); a lone name must not be a
    /// property of strings (Table 66, [`PROPERTIES_OF_STRINGS`]), which only
    /// the `v` flag allows ([`ErrorKind::PropertyOfStrings`]); and the value,
    /// or the lone name, must be one ECMA-262 accepts, spelled exactly
    /// ([`ErrorKind::UnknownPropertyValue`]), which the Unicode tables
    /// decide (`unicode/mod.rs`).
    // Verus (P3): only `pos` moves, past the `p` or `P` at `pos` at least.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).at_char(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
            old(self).pos < final(self).pos,
    ))]
    fn property(&mut self, start: usize) -> Result<Property, Error> {
        let negated = self.bump() == Some('P');
        if !self.eat('{') {
            return Err(Self::annex_b(
                AnnexB::PropertyEscapeWithoutBraces,
                start,
                self.pos,
            ));
        }
        let name = self.word();
        let mut value = None;
        if self.eat('=') {
            let name_text = self.src.get(name.0..name.1).unwrap_or("");
            let v = self.word();
            if name_text.is_empty() || name_text.bytes().any(|b| b.is_ascii_digit()) || v.0 == v.1 {
                return Err(Self::err(
                    ErrorKind::InvalidPropertyEscape,
                    start,
                    self.pos_incl(),
                ));
            }
            value = Some(v);
        }
        if name.0 == name.1 || !self.eat('}') {
            return Err(Self::err(
                ErrorKind::InvalidPropertyEscape,
                start,
                self.pos_incl(),
            ));
        }
        let name_text = self.src.get(name.0..name.1).unwrap_or("");
        let resolved = match value {
            Some(v) => {
                let value_text = self.src.get(v.0..v.1).unwrap_or("");
                // "It is a Syntax Error if the source text matched by
                // UnicodePropertyName is not a Unicode property name or
                // property alias listed in the "Property name and aliases"
                // column of Table 64."
                // "It is a Syntax Error if the source text matched by
                // UnicodePropertyValue is not a property value or property
                // value alias for the Unicode property or property alias
                // given by the source text matched by UnicodePropertyName
                // listed in PropertyValueAliases.txt."
                match unicode::lookup(name_text, value_text) {
                    Ok(p) => p,
                    Err(unicode::Unknown::Name) => {
                        return Err(Self::err(ErrorKind::UnknownPropertyName, start, self.pos))
                    }
                    Err(unicode::Unknown::Value) => {
                        return Err(Self::err(ErrorKind::UnknownPropertyValue, start, self.pos))
                    }
                }
            }
            None => {
                // "It is a Syntax Error if the enclosing Pattern does not
                // have a [UnicodeSetsMode] parameter and the source text
                // matched by LoneUnicodePropertyNameOrValue is a binary
                // property of strings listed in the "Property name" column
                // of Table 66."
                if PROPERTIES_OF_STRINGS.contains(&name_text) {
                    return Err(Self::err(ErrorKind::PropertyOfStrings, start, self.pos));
                }
                // "It is a Syntax Error if the source text matched by
                // LoneUnicodePropertyNameOrValue is not a Unicode property
                // value or property value alias for the General_Category
                // (gc) property listed in PropertyValueAliases.txt, nor a
                // binary property or binary property alias listed in the
                // "Property name and aliases" column of Table 65, nor a
                // binary property of strings listed in the "Property name"
                // column of Table 66."
                unicode::lookup_lone(name_text)
                    .ok_or_else(|| Self::err(ErrorKind::UnknownPropertyValue, start, self.pos))?
            }
        };
        Ok(Property {
            negated,
            value: resolved,
        })
    }

    // ---- classes ----

    /// CharacterClass :: `[` ClassContents `]` | `[^` ClassContents `]`,
    /// where under `u` without `v` ClassContents is empty or
    /// NonemptyClassRanges: atoms, and ranges `atom-atom`, read greedily
    /// left to right, a `-` before `]` being literal.
    // Verus (P3): past the `[` at `pos`, at least; every item read moves
    // `pos` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).at_char(),
        ensures
            r is Ok ==> final(self).wf() && final(self).read_from(old(self))
                && old(self).pos < final(self).pos,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn class(&mut self) -> Result<(), Error> {
        let start = self.pos;
        self.bump(); // `[`
        let negated = self.eat('^');
        let first = off(self.class_items.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                *self == (Self { pos: self.pos, class_items: self.class_items, ..*old(self) }),
                old(self).pos < self.pos,
                first <= self.class_items@.len(),
            decreases self.src_len() - self.pos,
        ))]
        loop {
            match self.peek() {
                None => return Err(Self::err(ErrorKind::UnclosedClass, start, start + 1)),
                Some(']') => {
                    self.bump();
                    break;
                }
                Some(_) => {}
            }
            let a_start = self.pos;
            let a = self.class_atom()?;
            if self.peek() == Some('-') && !matches!(self.peek2(), Some(']') | None) {
                self.bump(); // `-`
                let b = self.class_atom()?;
                match (a, b) {
                    (ClassAtom::Char(x), ClassAtom::Char(y)) => {
                        // "It is a Syntax Error if ... the CharacterValue of
                        // the first ClassAtom is strictly greater than the
                        // CharacterValue of the second ClassAtom."
                        if x > y {
                            return Err(Self::err(ErrorKind::RangeOutOfOrder, a_start, self.pos));
                        }
                        self.class_items.push(ClassItem::Range(x, y));
                    }
                    // "It is a Syntax Error if IsCharacterClass of the first
                    // ClassAtom is true or IsCharacterClass of the second
                    // ClassAtom is true and this production has a
                    // [UnicodeMode] parameter."
                    _ => return Err(Self::annex_b(AnnexB::ClassEscapeInRange, a_start, self.pos)),
                }
            } else {
                self.class_items.push(match a {
                    ClassAtom::Char(x) => ClassItem::Char(x),
                    ClassAtom::Perl(p) => ClassItem::Perl(p),
                    ClassAtom::Property(p) => ClassItem::Property(p),
                });
            }
        }
        let len = off(self.class_items.len()) - first;
        self.push_term(
            NodeKind::Class {
                negated,
                first,
                len,
            },
            start,
            Last::Atom,
        )?;
        Ok(())
    }

    /// ClassAtom: `-`, a character other than `\` and `]`, or `\`
    /// ClassEscape. The caller has checked that the next character exists
    /// and is not `]`.
    // Verus (P3): only `pos` moves, on by an atom read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).moved_from(old(self)),
            r is Ok ==> old(self).pos < final(self).pos,
    ))]
    fn class_atom(&mut self) -> Result<ClassAtom, Error> {
        let start = self.pos;
        match self.peek() {
            Some('\\') => {}
            Some(c) => {
                self.bump();
                return Ok(ClassAtom::Char(u32::from(c)));
            }
            None => return Err(Self::err(ErrorKind::UnclosedClass, start, start)),
        }
        self.bump(); // `\`
        let Some(c) = self.peek() else {
            return Err(Self::err(ErrorKind::TrailingBackslash, start, self.pos));
        };
        Ok(match c {
            // ClassEscape :: b (U+0008, backspace).
            'b' => {
                self.bump();
                ClassAtom::Char(0x08)
            }
            'd' | 'D' | 's' | 'S' | 'w' | 'W' => {
                self.bump();
                ClassAtom::Perl(perl(c))
            }
            'p' | 'P' => ClassAtom::Property(self.property(start)?),
            // No DecimalEscape in a class; Annex B reads `\1` to `\7` there
            // as legacy octal (and `\8`, `\9` as identity escapes, which
            // `character_escape` refuses as such).
            '1'..='7' => {
                return Err(Self::annex_b(AnnexB::LegacyOctal, start, self.pos_incl()));
            }
            // No ClassEscape takes `k`. Without `u`, `[\k]` is an identity
            // escape only in a pattern with no named group:
            // SourceCharacterIdentityEscape[+NamedCaptureGroups] excludes
            // `k` (B.1.2, B.1.2.9).
            'k' => {
                self.bump();
                return Err(if has_group_name(self.src) {
                    Self::err(ErrorKind::KWithoutGroupName, start, self.pos)
                } else {
                    Self::annex_b(AnnexB::IdentityEscape, start, self.pos)
                });
            }
            _ => ClassAtom::Char(self.character_escape(start, true)?),
        })
    }

    // ---- the checks that need the whole pattern ----

    // Verus (P3): the tree it returns has every child before its parent.
    // (P3b, the class check: and its repetitions' bounds and its group count
    // as `Ast::ordered` states them.)
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Ok(ast) ==> ast.wf(),
            r matches Ok(ast) ==> ast.ordered(),
    ))]
    fn finish(self) -> Result<Ast, Error> {
        // Verus (P3): a binding of its own, where it was `mut self`, which
        // this Verus does not support.
        let mut p = self;
        // §22.2.1.1, AtomEscape :: DecimalEscape: "It is a Syntax Error if
        // the CapturingGroupNumber of DecimalEscape is strictly greater than
        // CountLeftCapturingParensWithin(the Pattern containing AtomEscape)."
        // Annex B would read such an escape as legacy octal or identity.
        for &id in &p.backrefs {
            if let Some(n) = p.nodes.get(id as usize) {
                if matches!(n.kind, NodeKind::Backref(k) if k > p.group_count) {
                    return Err(Self::annex_b(
                        AnnexB::BackreferenceBeyondGroups,
                        n.start as usize,
                        n.end as usize,
                    ));
                }
            }
        }

        // Root: the last alternative of the pattern.
        let end = p.src.len();
        let root = p.finish_disjunction(end)?;

        let mut named = core::mem::take(&mut p.named);
        named.sort_by(|a, b| a.name.cmp(&b.name).then(a.index.cmp(&b.index)));
        p.check_duplicate_names(root, &named)?;

        // §22.2.1.1, AtomEscape :: k GroupName: "It is a Syntax Error if
        // GroupSpecifiersThatMatch(GroupName) is empty." `named` is sorted
        // by name, so a name's groups are one run of it, which the reference
        // points at: two binary searches, nothing copied.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                children_before(p.nodes@, p.children@),
                repeats_ordered(p.nodes@),
                p.group_count <= isize::MAX,
                root < p.nodes@.len(),
        ))]
        for r in core::mem::take(&mut p.named_refs) {
            let lo = named.partition_point(|n| n.name < r.name);
            let hi = named.partition_point(|n| n.name <= r.name);
            if hi <= lo {
                // Without `u`, a pattern with no named group reads `\k` as an
                // identity escape (B.1.2.9).
                return Err(if named.is_empty() {
                    Self::annex_b(AnnexB::BareK, r.start, r.end)
                } else {
                    Self::err(ErrorKind::UndefinedGroupName, r.start, r.end)
                });
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = p.nodes@; }
            if let Some(n) = p.nodes.get_mut(r.node as usize) {
                n.kind = NodeKind::NamedBackref {
                    first: off(lo),
                    len: off(hi - lo),
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_same_kinds(before, p.nodes@, p.children@);
                lemma_kinds_ordered(before, p.nodes@);
            }
        }

        Ok(Ast {
            nodes: p.nodes,
            children: p.children,
            class_items: p.class_items,
            root,
            group_count: p.group_count,
            names: named.into_iter().map(|n| (n.name, n.index)).collect(),
        })
    }

    /// §22.2.1.1, Pattern: "It is a Syntax Error if Pattern contains two
    /// distinct GroupSpecifiers x and y such that CapturingGroupName(x) is
    /// CapturingGroupName(y) and such that MightBothParticipate(x, y) is
    /// true."
    ///
    /// MightBothParticipate (§22.2.1.4) is false exactly when some
    /// Disjunction holds x in one Alternative and y in another, that is,
    /// when the lowest common ancestor of the two group nodes is an `Alt`
    /// (any other ancestor, or one group inside the other, puts them in one
    /// alternative of every enclosing disjunction). `named` is sorted by
    /// name and then by group index, which is the groups' pre-order, and
    /// for groups g1 < g2 < g3 in pre-order the common ancestor of g1 and g3
    /// is the higher of those of (g1, g2) and (g2, g3), each alternative's
    /// groups being contiguous in pre-order. So checking each name's
    /// adjacent pairs checks every pair.
    ///
    /// The ancestors are found in one pre-order walk (an explicit stack),
    /// which keeps the open ancestors of the current node with the times
    /// they were entered, increasing from the root. When a group g2 is
    /// entered, the previous group g1 of its name was entered earlier, at
    /// t1, and their common ancestor is the deepest open ancestor entered
    /// at or before t1: an open node entered later began after g1 and holds
    /// g2, so it cannot hold g1. That is a binary search over the open
    /// ancestors, so the check costs O(n + g log d) for n nodes, g named
    /// groups and depth d, whatever the nesting. Of the pairs that fail,
    /// the one reported is the first in `named`'s order.
    // Verus (P3): the walk ends because every child comes before its parent
    // (`children_before`): each node it visits replaces itself on the stack
    // by nodes of smaller index, so `walk_measure`, which weighs a node to
    // visit b^(id + 1) for a b above any node's number of children,
    // decreases.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
    ))]
    #[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn check_duplicate_names(&self, root: NodeId, named: &[Named]) -> Result<(), Error> {
        // Verus (P3): `names_repeat`, a loop, where it was
        // `named.windows(2).any(..)`, which this Verus's vstd does not
        // specify.
        if !names_repeat(named) {
            return Ok(());
        }
        // By group index: its position in `named` (NONE if unnamed), and
        // the time the walk entered it.
        const NONE: u32 = u32::MAX;
        let groups = self.group_count as usize + 1;
        let mut position = alloc::vec![NONE; groups];
        // Verus (P3): `k` counted by hand, where it was `enumerate`.
        let mut k = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                k == it.index(),
                it.seq().len() == named.len(),
                forall|p: int| 0 <= p < position@.len()
                    ==> #[trigger] position@[p] == NONE || position@[p] < named@.len(),
        ))]
        for n in named.iter() {
            if let Some(p) = position.get_mut(n.index as usize) {
                *p = off(k);
            }
            k += 1;
        }
        let mut entered = alloc::vec![0u32; groups];
        let mut first_failure: Option<usize> = None;
        // The open ancestors of the node being visited: (node, entry time).
        let mut open: Vec<(NodeId, u32)> = Vec::new();
        // (node, whether its subtree is done).
        let mut stack: Vec<(NodeId, bool)> = alloc::vec![(root, false)];
        let mut time = 0u32;
        // Verus (P3): the base of the walk's weights, above any node's
        // number of children.
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost b: nat = self.children@.len() + 3; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                forall|p: int| 0 <= p < position@.len()
                    ==> #[trigger] position@[p] == NONE || position@[p] < named@.len(),
            decreases walk_measure(stack@, b),
        ))]
        while let Some((id, done)) = stack.pop() {
            // Verus (P3): what the pop took off, a node to visit weighing at
            // least one; `m`, what is left.
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost m = walk_measure(stack@, b); }
            #[cfg(verus_keep_ghost)]
            proof! { lemma_walk_step(b, id as nat, 0); }
            if done {
                open.pop();
                continue;
            }
            let Some(n) = self.nodes.get(id as usize) else {
                continue;
            };
            time = time.saturating_add(1);
            if let NodeKind::Group {
                capture: Some(g), ..
            } = n.kind
            {
                let k = position.get(g as usize).copied().unwrap_or(NONE);
                if k != NONE {
                    let k = k as usize;
                    if let Some(t) = entered.get_mut(g as usize) {
                        *t = time;
                    }
                    if k > 0 && named[k - 1].name == named[k].name {
                        let t1 = entered
                            .get(named[k - 1].index as usize)
                            .copied()
                            .unwrap_or(0);
                        let j = open.partition_point(|&(_, t)| t <= t1);
                        let in_alt = j
                            .checked_sub(1)
                            .and_then(|j| open.get(j))
                            .and_then(|&(a, _)| self.nodes.get(a as usize))
                            .is_some_and(|a| matches!(a.kind, NodeKind::Alt { .. }));
                        if !in_alt && first_failure.is_none_or(|f| k < f) {
                            first_failure = Some(k);
                        }
                    }
                }
            }
            let first_child = stack.len();
            // Verus (P3): the node's children come before it.
            #[cfg(verus_keep_ghost)]
            proof! { assert(kind_below(self.nodes@[id as int].kind, id as int, self.children@)); }
            match n.kind {
                NodeKind::Concat { first, len } | NodeKind::Alt { first, len } => {
                    let first = first as usize;
                    let kids = self
                        .children
                        .get(first..first.saturating_add(len as usize))
                        .unwrap_or(&[]);
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost s0 = stack@; }
                    stack.push((id, true));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(s0, (id, true), b);
                        lemma_walk_step(b, id as nat, kids@.len());
                    }
                    // Verus (P3): a loop, where it was
                    // `stack.extend(kids.iter().rev().map(|&c| (c, false)))`:
                    // this Verus's vstd specifies neither `Vec::extend` nor
                    // `Rev` of a slice's iterator.
                    let mut i = kids.len();
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            i <= kids@.len(),
                            walk_measure(stack@, b) + i * pow(b as int, id as nat)
                                <= m + 1 + kids@.len() * pow(b as int, id as nat),
                        decreases i,
                    ))]
                    while i > 0 {
                        i -= 1;
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost s1 = stack@; }
                        stack.push((kids[i], false));
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_walk_push(s1, (kids@[i as int], false), b);
                            lemma_walk_child(b, kids@[i as int], id as nat, i as nat);
                        }
                    }
                }
                NodeKind::Group { body, .. }
                | NodeKind::Modified { body, .. }
                | NodeKind::Look { body, .. }
                | NodeKind::Repeat { body, .. } => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost s0 = stack@; }
                    stack.push((id, true));
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost s1 = stack@; }
                    stack.push((body, false));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(s0, (id, true), b);
                        lemma_walk_push(s1, (body, false), b);
                        lemma_walk_step(b, id as nat, 1);
                        lemma_walk_child(b, body, id as nat, 0);
                    }
                }
                _ => {}
            }
            // Only a node with children is an ancestor of anything.
            if stack.len() > first_child {
                open.push((id, time));
            }
        }
        match first_failure.and_then(|k| named.get(k)) {
            Some(n) => Err(Self::err(ErrorKind::DuplicateGroupName, n.start, n.end)),
            None => Ok(()),
        }
    }
}

/// Whether two neighbours in `named` have one name.
// Verus (P3): a loop, where `check_duplicate_names` called
// `named.windows(2).any(..)`, which this Verus's vstd does not specify.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn names_repeat(named: &[Named]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
        decreases named@.len() - i,
    ))]
    while i < named.len() {
        if named[i - 1].name == named[i].name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the pattern holds a GroupSpecifier `(?<name>`: a `(?<` not
/// followed by `=` or `!`, outside a class, its `(` not escaped. Without the
/// `u` flag, ParsePattern (B.1.2.9) parses such a pattern again with
/// NamedCaptureGroups, where `\k` must begin `\k<name>` (and `[\k]` is no
/// identity escape), so whether a malformed `\k` is an Annex B form depends
/// on it. A scan of the bytes, which both grammars tokenise alike here
/// (every byte that matters is ASCII, and a multi-byte character holds
/// none).
// Verus (P3): every step moves `i` on, by one or two, within a string of
// at most `isize::MAX` bytes, so `i + 3` cannot overflow.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn has_group_name(src: &str) -> bool {
    let b = src.as_bytes();
    let mut in_class = false;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { crate::trusted::axiom_str_bytes(src); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@.len() <= isize::MAX,
            i <= b@.len() + 1,
        decreases b@.len() + 1 - i,
    ))]
    while let Some(&c) = b.get(i) {
        match c {
            b'\\' => i += 1,
            b'[' => in_class = true,
            b']' => in_class = false,
            b'(' if !in_class
                && b.get(i + 1) == Some(&b'?')
                && b.get(i + 2) == Some(&b'<')
                && !matches!(b.get(i + 3), Some(b'=' | b'!')) =>
            {
                return true;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Table 66: the binary properties of strings, valid only under `v`.
// Verus (P3): `'static` written out, which a constant's references have
// anyway: this Verus turns a constant into a function, where the lifetime
// cannot be elided.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[allow(clippy::redundant_static_lifetimes)] // for the verifier
const PROPERTIES_OF_STRINGS: [&'static str; 7] = [
    "Basic_Emoji",
    "Emoji_Keycap_Sequence",
    "RGI_Emoji_Modifier_Sequence",
    "RGI_Emoji_Flag_Sequence",
    "RGI_Emoji_Tag_Sequence",
    "RGI_Emoji_ZWJ_Sequence",
    "RGI_Emoji",
];

/// The CharacterClassEscape of `d`, `D`, `s`, `S`, `w`, `W`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn perl(c: char) -> Perl {
    match c {
        'd' => Perl::Digit,
        'D' => Perl::NotDigit,
        's' => Perl::Space,
        'S' => Perl::NotSpace,
        'w' => Perl::Word,
        _ => Perl::NotWord,
    }
}

// Verus only (P3): what the parser keeps between its steps, and the
// measure of the duplicate names' walk; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl<'a> Parser<'a> {
    /// The pattern's length in bytes.
    spec fn src_len(&self) -> nat {
        self.src.spec_bytes().len()
    }

    /// A character begins at `pos`: `peek` finds one, and `bump` moves on.
    spec fn at_char(&self) -> bool {
        &&& self.pos < self.src_len()
        &&& is_char_boundary(self.src.spec_bytes(), self.pos as int)
    }

    /// What every step keeps: `pos` within a pattern of at most
    /// `isize::MAX` bytes, and the group count within `pos` (each group
    /// read its `(`), so offsets plus a little and the count plus one
    /// cannot overflow; the running bound on E within its limit; every
    /// open group's alternatives beginning within `alts`, the inner ones
    /// no earlier; the ids held in `children`, `terms` and `alts` no more
    /// than the nodes made (each node is held at most once), which keeps
    /// the lists' `u32` offsets exact; every held id a node; and every
    /// node's children before it.
    spec fn wf(&self) -> bool {
        &&& self.src_len() <= isize::MAX
        &&& self.pos <= self.src_len()
        &&& self.group_count <= self.pos
        &&& self.expanded_lower <= self.opts.max_expanded_size
        &&& forall|i: int| 0 <= i < self.frames@.len() ==> {
            &&& (#[trigger] self.frames@[i]).alts_base <= self.alts@.len()
            &&& self.frames@[i].start <= self.src_len()
        }
        &&& forall|i: int, j: int| 0 <= i <= j < self.frames@.len()
            ==> (#[trigger] self.frames@[i]).alts_base <= (#[trigger] self.frames@[j]).alts_base
        &&& self.holds(0)
        &&& self.nodes@.len() <= u32::MAX + 1
        &&& forall|i: int| 0 <= i < self.terms@.len() ==> (#[trigger] self.terms@[i]) < self.nodes@.len()
        &&& forall|i: int| 0 <= i < self.alts@.len() ==> (#[trigger] self.alts@[i]) < self.nodes@.len()
        &&& children_before(self.nodes@, self.children@)
        &&& repeats_ordered(self.nodes@)
    }

    /// The ids in `children`, `terms` and `alts`, and `held` more that
    /// the caller holds, are no more than the nodes made.
    spec fn holds(&self, held: nat) -> bool {
        self.children@.len() + self.terms@.len() + self.alts@.len() + held <= self.nodes@.len()
    }

    /// `self` is `before` with only `pos` moved, forward.
    spec fn moved_from(&self, before: &Self) -> bool {
        &&& *self == Self { pos: self.pos, ..*before }
        &&& before.pos <= self.pos
    }

    /// The same pattern and options as `before`, `pos` not moved back.
    spec fn read_from(&self, before: &Self) -> bool {
        &&& self.src == before.src
        &&& self.opts == before.opts
        &&& before.pos <= self.pos
    }
}

/// A string's bytes are its code points' UTF-8 encodings, so it holds a
/// code point exactly when it holds a byte, and its first code point's
/// encoding is within its bytes; and the end of `s` is a boundary.
proof fn lemma_str(s: &str)
    ensures
        is_char_boundary(s.spec_bytes(), s.spec_bytes().len() as int),
        forall|t: &str| #![trigger t.spec_bytes()]
            (t@.len() == 0 <==> t.spec_bytes().len() == 0)
            && (t@.len() > 0 ==> encode_scalar(t@[0] as u32).len() <= t.spec_bytes().len()),
{
    encode_utf8_valid_utf8(s@);
    is_char_boundary_start_end_of_seq(s.spec_bytes());
    assert forall|t: &str| #![trigger t.spec_bytes()]
        (t@.len() == 0 <==> t.spec_bytes().len() == 0)
        && (t@.len() > 0 ==> encode_scalar(t@[0] as u32).len() <= t.spec_bytes().len()) by {
        if t@.len() > 0 {
            char_is_scalar(t@[0]);
            assert(encode_utf8(t@) == encode_scalar(t@[0] as u32) + encode_utf8(t@.drop_first()));
        }
    }
}

/// `children_before` holds of a list of children that grew.
proof fn lemma_children_grow(nodes: Seq<Node>, c0: Seq<NodeId>, c1: Seq<NodeId>)
    requires
        children_before(nodes, c0),
        c0.len() <= c1.len(),
        forall|j: int| 0 <= j < c0.len() ==> c1[j] == c0[j],
    ensures
        children_before(nodes, c1),
{
    assert forall|i: int| 0 <= i < nodes.len() implies kind_below(#[trigger] nodes[i].kind, i, c1) by {
        assert(kind_below(nodes[i].kind, i, c0));
    }
}

/// `children_before` holds with a node added at the end whose children
/// come before it.
proof fn lemma_push_node(n0: Seq<Node>, n1: Seq<Node>, children: Seq<NodeId>)
    requires
        children_before(n0, children),
        n1.len() == n0.len() + 1,
        forall|i: int| 0 <= i < n0.len() ==> n1[i] == n0[i],
        kind_below(n1[n0.len() as int].kind, n0.len() as int, children),
    ensures
        children_before(n1, children),
{
    assert forall|i: int| 0 <= i < n1.len() implies kind_below(#[trigger] n1[i].kind, i, children) by {
        if i < n0.len() {
            assert(kind_below(n0[i].kind, i, children));
        }
    }
}

/// `children_before` holds with nodes changed but not their kinds, or
/// changed to kinds with no children.
proof fn lemma_same_kinds(n0: Seq<Node>, n1: Seq<Node>, children: Seq<NodeId>)
    requires
        children_before(n0, children),
        n1.len() == n0.len(),
        forall|i: int| 0 <= i < n0.len() ==> #[trigger] n1[i].kind == n0[i].kind
            || n1[i].kind is NamedBackref,
    ensures
        children_before(n1, children),
{
    assert forall|i: int| 0 <= i < n1.len() implies kind_below(#[trigger] n1[i].kind, i, children) by {
        assert(kind_below(n0[i].kind, i, children));
    }
}

/// `repeats_ordered` holds with a node added at the end whose bounds are in
/// order (P3b, the class check).
proof fn lemma_push_ordered(n0: Seq<Node>, n1: Seq<Node>)
    requires
        repeats_ordered(n0),
        n1.len() == n0.len() + 1,
        forall|i: int| 0 <= i < n0.len() ==> n1[i] == n0[i],
        repeat_ordered(n1[n0.len() as int].kind),
    ensures
        repeats_ordered(n1),
{
    assert forall|i: int| 0 <= i < n1.len() implies repeat_ordered(#[trigger] n1[i].kind) by {
        if i < n0.len() {
            assert(repeat_ordered(n0[i].kind));
        }
    }
}

/// `repeats_ordered` holds with nodes changed but not their kinds, or
/// changed to named backreferences (P3b, the class check).
proof fn lemma_kinds_ordered(n0: Seq<Node>, n1: Seq<Node>)
    requires
        repeats_ordered(n0),
        n1.len() == n0.len(),
        forall|i: int| 0 <= i < n0.len() ==> #[trigger] n1[i].kind == n0[i].kind
            || n1[i].kind is NamedBackref,
    ensures
        repeats_ordered(n1),
{
    assert forall|i: int| 0 <= i < n1.len() implies repeat_ordered(#[trigger] n1[i].kind) by {
        assert(repeat_ordered(n0[i].kind));
    }
}

/// The duplicate names' walk: a node to visit weighs b^(id + 1), a
/// finished subtree's marker 1.
spec fn walk_weight(e: (NodeId, bool), b: nat) -> nat {
    if e.1 { 1 } else { pow(b as int, (e.0 + 1) as nat) as nat }
}

/// The walk's measure: the weights of its stack.
spec fn walk_measure(s: Seq<(NodeId, bool)>, b: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { walk_measure(s.drop_last(), b) + walk_weight(s.last(), b) }
}

/// Pushing adds the weight pushed.
proof fn lemma_walk_push(s: Seq<(NodeId, bool)>, e: (NodeId, bool), b: nat)
    ensures
        walk_measure(s.push(e), b) == walk_measure(s, b) + walk_weight(e, b),
{
    assert(s.push(e).drop_last() =~= s);
}

/// A node to visit, b^(id + 1), outweighs a done marker and `k` nodes of
/// at most b^id each, for `k` at most b - 2.
proof fn lemma_walk_step(b: nat, id: nat, k: nat)
    requires
        k + 2 <= b,
    ensures
        pow(b as int, id) >= 1,
        1 + k * pow(b as int, id) < pow(b as int, id + 1),
{
    lemma_pow_positive(b as int, id);
    reveal(pow);
    assert(pow(b as int, id + 1) == b * pow(b as int, id));
    assert(1 + k * pow(b as int, id) < b * pow(b as int, id)) by (nonlinear_arith)
        requires
            pow(b as int, id) >= 1,
            k + 2 <= b;
}

/// A child, below `id`, weighs at most b^id; and the kids loop's sum.
proof fn lemma_walk_child(b: nat, c: NodeId, id: nat, i: nat)
    requires
        b >= 1,
        c < id,
    ensures
        walk_weight((c, false), b) <= pow(b as int, id),
        (i + 1) * pow(b as int, id) == i * pow(b as int, id) + pow(b as int, id),
{
    lemma_pow_increases(b, (c + 1) as nat, id);
    lemma_pow_positive(b as int, (c + 1) as nat);
    assert((i + 1) * pow(b as int, id) == i * pow(b as int, id) + pow(b as int, id))
        by (nonlinear_arith);
}

/// A high surrogate's offset, at most 0x3FF, shifted by ten is at most
/// 0xF_FC00: the code point of a pair, 0x1_0000 plus that plus a low
/// surrogate's offset, cannot overflow.
proof fn lemma_surrogates(x: u32)
    requires
        x <= 0x3FF,
    ensures
        x << 10 <= 0xF_FC00,
{
    assert(x << 10 <= 0xF_FC00) by (bit_vector)
        requires
            x <= 0x3FF;
}
} // verus!

#[cfg(test)]
mod tests;

// This file includes material copied from or derived from ECMAScript® 2026
// Language Specification https://tc39.es/ecma262/. Copyright © Ecma
// International. The early-error rules of §22.2.1.1 and the sentence of
// B.1.2 quoted in its comments are reproduced under Ecma's alternative
// copyright notice and copyright licence, whose full text is in
// THIRD-PARTY-NOTICES.md. (The statement stands at the end of the file so
// that no line of the compiled code moves.)
