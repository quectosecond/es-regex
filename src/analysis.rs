//! The analysis of a regular pattern (`ARCHITECTURE.md`, "Analysis and
//! the plan"): where it is anchored, and which of L0's literal shapes
//! (`src/literal.rs`) it has, if any.
//!
//! It reads the IR of a pattern the IR classifies as regular. Capture
//! groups are transparent, as they are to L3: the set semantics has no
//! captures (`ARCHITECTURE.md`, "The semantics the engine computes").
//!
//! **Anchoring** is ECMA-262's `^` and `$` without the `m` flag, the input's
//! start and end only ([`Assertion::InputStart`], [`Assertion::InputEnd`]);
//! under `m` the IR holds line assertions instead, which anchor nothing. A
//! node is anchored at the start when every match of it begins at the
//! input's start: an `InputStart`; a concatenation whose first child that
//! is not zero-width-only is anchored, with every child before it
//! zero-width-only; an alternation whose every alternative is; a group or
//! a repetition with a minimum of at least one, over an anchored body. The
//! end is the mirror image. Both are computed in one pass over the IR's
//! post-order, with no recursion. The rule is sound, not complete: it may
//! miss an anchor (`(?:^a|^b)` is found, `(?:^)?^a` too, but not every
//! spelling), never invent one.
//!
//! **Shapes.** The pattern is flattened into its top-level items
//! (concatenations and groups opened, empty nodes and `x{0}` dropped);
//! leading `^`s and trailing `$`s are the anchors; any other assertion
//! leaves the pattern to the automata. What remains is a shape when it is:
//! - a run of single code points, each from a set (a literal character, a
//!   class, `.`, `\d`, an alternation of single code points), counted
//!   repetitions `x{n}` expanded: a literal if every set is one code
//!   point ([`Literal::Text`]), else [`Literal::Fixed`];
//! - one such set repeated `{min,max}`, `*`, `+` or `?`
//!   ([`Literal::Run`]);
//! - one alternation of literals, nested alternations flattened
//!   ([`Literal::OneOf`]);
//! - unanchored, a literal, `.*` or `[^]*`, a literal ([`Literal::Gap`]),
//!   with no line terminator in the literals when the gap is `.*`.
//!
//! These cover json-schema-check's shapes (`src/ecma.rs` there: exact,
//! prefix, suffix, contains, the fixed run, the alternation of literals,
//! the run of one class, the gap), on the IR rather than on the source
//! text, so that every spelling of a shape is found (escapes, groups,
//! `x{n}`) and `.`, `\s` and every class mean exactly what they mean to L3.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::{Assertion, Ir, IrKind, PatternClass};
use crate::literal::{CharSet, Literal};
use crate::set::{self, CodePointSet};

// Verus only (P3b): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::ast::list_below;
#[cfg(verus_keep_ghost)]
use crate::ir::ir_kind_below;
#[cfg(verus_keep_ghost)]
use crate::nfa::{lemma_pow_next, lemma_weigh_below, weigh};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What the analysis found.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Analysis {
    /// Every match begins at the input's start.
    pub(crate) anchored_start: bool,
    /// Every match ends at the input's end.
    pub(crate) anchored_end: bool,
    /// The L0 shape, if the pattern has one.
    pub(crate) shape: Option<Literal>,
}

/// Analyses a regular pattern's IR.
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires ir.wf()))]
pub(crate) fn analyse(ir: &Ir) -> Analysis {
    let (anchored_start, anchored_end) = anchoring(ir);
    Analysis {
        anchored_start,
        anchored_end,
        shape: shape(ir),
    }
}

/// Whether the root is anchored at the start and at the end, by the rule
/// of the module's header, bottom-up over the post-order.
// Verus (P3b): the nodes visited by index, where they were by
// `iter().enumerate()` (this Verus's vstd does not specify `Enumerate`),
// and a concatenation's children from the last by a loop counting down,
// where it was a `for` over `iter().rev()` (nor `Rev` of a slice's
// iterator); the order is unchanged. A node's three bits are stored one
// by one, where they were by a destructuring assignment (not supported by
// this Verus).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn anchoring(ir: &Ir) -> (bool, bool) {
    let n = ir.nodes.len();
    // Per node: matches only the empty string, anchored at the start,
    // anchored at the end.
    let mut zero = vec![false; n];
    let mut start = vec![false; n];
    let mut end = vec![false; n];
    let get = |v: &[bool], i: u32| v.get(i as usize).copied().unwrap_or(false);
    for i in 0..n {
        let (z, s, e) = match ir.nodes[i].kind {
            IrKind::Empty => (true, false, false),
            IrKind::Assert(a) => (true, a == Assertion::InputStart, a == Assertion::InputEnd),
            // A lookaround is zero-width and anchors nothing here; regular
            // patterns have none.
            IrKind::Look { .. } => (true, false, false),
            IrKind::Set { .. } | IrKind::Backref { .. } => (false, false, false),
            IrKind::Group { body, .. } => (get(&zero, body), get(&start, body), get(&end, body)),
            IrKind::Repeat { min, max, body, .. } => {
                let z = max == Some(0) || get(&zero, body);
                if min >= 1 {
                    (z, get(&start, body), get(&end, body))
                } else {
                    (z, false, false)
                }
            }
            IrKind::Concat { first, len } => {
                let kids = ir.list(first, len);
                let z = kids.iter().all(|&c| get(&zero, c));
                // The first child, past zero-width ones, that is anchored.
                let mut s = false;
                for &c in kids {
                    if get(&start, c) {
                        s = true;
                        break;
                    }
                    if !get(&zero, c) {
                        break;
                    }
                }
                let mut e = false;
                let mut j = kids.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= kids@.len(),
                    decreases j,
                ))]
                while j > 0 {
                    j -= 1;
                    let c = kids[j];
                    if get(&end, c) {
                        e = true;
                        break;
                    }
                    if !get(&zero, c) {
                        break;
                    }
                }
                (z, s, e)
            }
            IrKind::Alt { first, len } => {
                let kids = ir.list(first, len);
                (
                    kids.iter().all(|&c| get(&zero, c)),
                    kids.iter().all(|&c| get(&start, c)),
                    kids.iter().all(|&c| get(&end, c)),
                )
            }
        };
        if let (Some(zi), Some(si), Some(ei)) = (zero.get_mut(i), start.get_mut(i), end.get_mut(i))
        {
            *zi = z;
            *si = s;
            *ei = e;
        }
    }
    (get(&start, ir.root), get(&end, ir.root))
}

/// The node, with groups opened.
// Verus (P3b): what it returns is the kind of a node at or below `node`
// (the IR's shape), so that its children come before `node`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
    ensures
        r matches Some(k) ==> node < ir.nodes@.len() && ir_kind_below(k, node as int, ir.children@),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn open(ir: &Ir, mut node: u32) -> Option<IrKind> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost node0 = node; }
    // Each step goes to a child, which has a smaller index: at most n steps.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            node <= node0,
            node < node0 ==> node0 < ir.nodes@.len(),
    ))]
    for _ in 0..=ir.nodes.len() {
        match ir.nodes.get(node as usize)?.kind {
            IrKind::Group { body, .. } => node = body,
            k => {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_below_more(k, node as int, node0 as int, ir.children@); }
                return Some(k);
            }
        }
    }
    None
}

/// The top-level items of `node`: concatenations and groups opened, empty
/// nodes and repetitions of at most zero dropped, in order.
// Verus (P3b): the walk ends because each node taken is replaced by its
// children, which come before it (`stack_weight`). A concatenation's
// children are pushed by a loop from the last, where they were by
// `extend` of a reversed iterator (this Verus's vstd specifies neither
// `Rev` of a slice's iterator nor `Vec::extend`), after reserving room
// for them, as `extend` does; the order is unchanged.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn items(ir: &Ir, node: u32) -> Option<Vec<IrKind>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost b = walk_base(ir); }
    let mut out = Vec::new();
    let mut stack = vec![node];
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ir.wf(),
            b == walk_base(ir),
        decreases stack_weight(b, stack@),
    ))]
    while let Some(n) = stack.pop() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = stack@; }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_pow_positive(b as int, (n + 1) as nat); }
        match ir.nodes.get(n as usize)?.kind {
            IrKind::Group { body, .. } => {
                stack.push(body);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ir_kind_below(ir.nodes@[n as int].kind, n as int, ir.children@));
                    lemma_pushed(ir, s0, seq![body], n);
                    assert(stack@ =~= s0 + seq![body]);
                }
            }
            IrKind::Concat { first, len } => {
                let kids = ir.list(first, len);
                stack.reserve(kids.len());
                let mut j = kids.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= kids@.len(),
                        stack@ == s0 + reversed(kids@).take(kids@.len() - j),
                    decreases j,
                ))]
                while j > 0 {
                    j -= 1;
                    stack.push(kids[j]);
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(stack@ =~= s0 + reversed(kids@).take(kids@.len() - j)); }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(reversed(kids@).take(kids@.len() as int) =~= reversed(kids@));
                    assert(ir_kind_below(ir.nodes@[n as int].kind, n as int, ir.children@));
                    lemma_pushed_list(ir, s0, first, len, n);
                }
            }
            IrKind::Empty | IrKind::Repeat { max: Some(0), .. } => {}
            k => out.push(k),
        }
    }
    Some(out)
}

/// The set of code points `node` matches if it matches exactly one code
/// point of a set: a set, or an alternation of such (through groups).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
fn as_set(ir: &Ir, node: u32) -> Option<CodePointSet> {
    as_set_kind(ir, open(ir, node)?)
}

/// [`as_set`] for an item already taken out of the IR. The intervals are
/// gathered and normalised once, so a wide alternation costs
/// O(R·log R), not a union per alternative.
// Verus (P3b): the walk ends as `items`'s, once past the first kind,
// which is given (and whose list may hold anything): after it, every
// kind is a node's (`open`), whose children come before it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn as_set_kind(ir: &Ir, kind: IrKind) -> Option<CodePointSet> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b = walk_base(ir);
        let ghost mut given = true;
        let ghost mut bound: u32 = 0;
    }
    let mut ranges: Vec<(u32, u32)> = Vec::new();
    let mut stack: Vec<u32> = Vec::new();
    let mut next = Some(kind);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next is Some,
            !given ==> ir_kind_below(next->0, bound as int, ir.children@),
        decreases
            (if given { 1nat } else { 0nat }),
            weigh(b, bound) + stack_weight(b, stack@),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = stack@; }
        match next? {
            IrKind::Set { first, len } => ranges.extend_from_slice(ir.set(first, len)),
            IrKind::Alt { first, len } => {
                stack.extend_from_slice(ir.list(first, len));
                #[cfg(verus_keep_ghost)]
                proof! {
                    if !given {
                        assert(stack@ =~= s0 + ir.children@.subrange(first as int, first + len));
                        lemma_list_room(ir, first, len, bound);
                        lemma_weight_append(b, s0, ir.children@.subrange(first as int, first + len));
                    }
                }
            }
            _ => return None,
        }
        next = match stack.pop() {
            Some(n) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_pow_positive(b as int, (bound + 1) as nat);
                    given = false;
                    bound = n;
                }
                Some(open(ir, n)?)
            }
            None => break,
        };
    }
    Some(CodePointSet::from_ranges(&ranges))
}

/// The one code point of a set of one.
// Verus (P3b): the one interval read by its index, where it was matched
// by a slice pattern (not supported by this Verus).
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn single(s: &CodePointSet) -> Option<char> {
    let r = s.ranges();
    if r.len() == 1 && r[0].0 == r[0].1 {
        char::from_u32(r[0].0)
    } else {
        None
    }
}

/// The literal `node` is, if it matches exactly one string: single code
/// points and counted repetitions of them, in sequence.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn literal(ir: &Ir, node: u32) -> Option<String> {
    let mut out = String::new();
    for item in items(ir, node)? {
        let (c, times) = match item {
            IrKind::Set { first, len } => {
                (single(&CodePointSet::from_ranges(ir.set(first, len)))?, 1)
            }
            IrKind::Repeat {
                min,
                max: Some(max),
                body,
                ..
            } if min == max => (single(&as_set(ir, body)?)?, min),
            IrKind::Alt { .. } => (single(&as_set_kind(ir, item)?)?, 1),
            _ => return None,
        };
        for _ in 0..times {
            out.push(c);
        }
    }
    Some(out)
}

/// The alternatives of an alternation, nested alternations (through
/// groups) flattened, each a literal.
// Verus (P3b): the walk ends as `items`'s. The stack is made by a loop
// from the last child, with room for them all, where it was collected
// from a reversed iterator, and grown by such a loop, after reserving
// room, where it was by `extend` (this Verus's vstd specifies neither
// `Rev` of a slice's iterator nor `Vec::extend`); the order is unchanged.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn literals(ir: &Ir, first: u32, len: u32) -> Option<Vec<String>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost b = walk_base(ir); }
    let mut out = Vec::new();
    let kids = ir.list(first, len);
    let mut stack: Vec<u32> = Vec::with_capacity(kids.len());
    let mut j = kids.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= kids@.len(),
        decreases j,
    ))]
    while j > 0 {
        j -= 1;
        stack.push(kids[j]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ir.wf(),
            b == walk_base(ir),
        decreases stack_weight(b, stack@),
    ))]
    while let Some(n) = stack.pop() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = stack@; }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_pow_positive(b as int, (n + 1) as nat); }
        match open(ir, n)? {
            IrKind::Alt { first, len } => {
                let kids = ir.list(first, len);
                stack.reserve(kids.len());
                let mut j = kids.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= kids@.len(),
                        stack@ == s0 + reversed(kids@).take(kids@.len() - j),
                    decreases j,
                ))]
                while j > 0 {
                    j -= 1;
                    stack.push(kids[j]);
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(stack@ =~= s0 + reversed(kids@).take(kids@.len() - j)); }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(reversed(kids@).take(kids@.len() as int) =~= reversed(kids@));
                    lemma_pushed_list(ir, s0, first, len, n);
                }
            }
            _ => out.push(literal(ir, n)?),
        }
    }
    Some(out)
}

/// The L0 shape of the pattern, if it has one: never for a pattern with
/// lookarounds or backreferences.
// Verus (P3b): the leading `^`s and trailing `$`s counted by loops, where
// they were by `take_while(..).count()` (this Verus's vstd specifies
// neither `TakeWhile` nor `Rev` of a slice's iterator); the counts are
// the same, and `rest.len() - trail` is proven not to underflow. The
// one item of `middle` read by its index, where it was matched by a slice
// pattern (not supported by this Verus).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn shape(ir: &Ir) -> Option<Literal> {
    if ir.class != PatternClass::Regular {
        return None;
    }
    let all = items(ir, ir.root)?;
    let is = |k: &IrKind, a: Assertion| matches!(k, IrKind::Assert(x) if *x == a);
    let mut lead = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lead <= all@.len(),
        decreases all@.len() - lead,
    ))]
    while lead < all.len() && is(&all[lead], Assertion::InputStart) {
        lead += 1;
    }
    let rest = all.get(lead..)?;
    let mut trail = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            trail <= rest@.len(),
        decreases rest@.len() - trail,
    ))]
    while trail < rest.len() && is(&rest[rest.len() - 1 - trail], Assertion::InputEnd) {
        trail += 1;
    }
    let middle = rest.get(..rest.len() - trail)?;
    let (start, end) = (lead > 0, trail > 0);
    if middle.iter().any(|k| matches!(k, IrKind::Assert(_))) {
        return None;
    }
    if let Some(s) = fixed(ir, middle, start, end) {
        return Some(s);
    }
    if middle.len() == 1 {
        if let IrKind::Repeat { min, max, body, .. } = middle[0] {
            let set = as_set(ir, body)?;
            return Some(Literal::Run {
                set: CharSet::new(set.ranges()),
                min,
                max,
                start,
                end,
            });
        }
    }
    if middle.len() == 1 {
        if let IrKind::Alt { first, len } = middle[0] {
            let mut texts = literals(ir, first, len)?;
            if start && end {
                texts.sort_unstable();
                texts.dedup();
            }
            return Some(Literal::OneOf { texts, start, end });
        }
    }
    if !start && !end {
        return gap(ir, middle);
    }
    None
}

/// A run of single code points, each from a set, with counted repetitions
/// `x{n}` expanded: a [`Literal::Text`] if every set is a single code
/// point, else a [`Literal::Fixed`].
// Verus (P3b): the text gathered by a loop, where it was collected from
// `filter_map` (which this Verus's vstd does not specify); the same code
// points are pushed in the same order. `ids` is searched by a slice of a
// key (`Vec<T>` borrowed as `[T]`), whose order is the key's
// (`trusted.rs`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn fixed(ir: &Ir, middle: &[IrKind], start: bool, end: bool) -> Option<Literal> {
    let mut sets: Vec<CodePointSet> = Vec::new();
    // Each distinct set once, found by its intervals.
    let mut ids: BTreeMap<Vec<(u32, u32)>, u32> = BTreeMap::new();
    let mut atoms: Vec<u32> = Vec::new();
    for &item in middle {
        let (set, times) = match item {
            IrKind::Set { .. } | IrKind::Alt { .. } => (as_set_kind(ir, item)?, 1),
            IrKind::Repeat {
                min,
                max: Some(max),
                body,
                ..
            } if min == max => (as_set(ir, body)?, min),
            _ => return None,
        };
        #[cfg(verus_keep_ghost)]
        proof! { crate::trusted::axiom_vec_slice_ordering_matches::<(u32, u32)>(); }
        let id = match ids.get(set.ranges()) {
            Some(&i) => i,
            None => {
                let i = u32::try_from(sets.len()).ok()?;
                ids.insert(set.ranges().to_vec(), i);
                sets.push(set);
                i
            }
        };
        for _ in 0..times {
            atoms.push(id);
        }
    }
    let chars: Option<Vec<char>> = sets.iter().map(single).collect();
    if let Some(chars) = chars {
        let mut text = String::new();
        for &a in atoms.iter() {
            if let Some(&c) = chars.get(a as usize) {
                text.push(c);
            }
        }
        return Some(Literal::Text { text, start, end });
    }
    Some(Literal::Fixed {
        atoms,
        sets: sets.iter().map(|s| CharSet::new(s.ranges())).collect(),
        start,
        end,
    })
}

/// `a.*b` and `a[^]*b`, unanchored: a literal, a `{0,}` repetition of `.`
/// (no line terminator) or of every code point, a literal.
// Verus (P3b): `text` requires the IR's shape (it calls `as_set`), so its
// closure carries a specification, an attribute on the closure, which is
// the tail of a block, where it was the `let`'s initializer (an attribute
// there is unstable Rust). `at + 1` cannot overflow: `at` indexes
// `middle`, whose length is a `usize` (vstd's `axiom_spec_len`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn gap(ir: &Ir, middle: &[IrKind]) -> Option<Literal> {
    let dot = CodePointSet::from_ranges(set::LINE_TERMINATOR).complement();
    let all = CodePointSet::all();
    let at = middle.iter().position(|k| {
        matches!(
            k,
            IrKind::Repeat {
                min: 0,
                max: None,
                ..
            }
        )
    })?;
    let IrKind::Repeat { body, .. } = *middle.get(at)? else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! { vstd::slice::axiom_spec_len(middle); }
    let gap = as_set(ir, body)?;
    let line = if gap == dot {
        true
    } else if gap == all {
        false
    } else {
        return None;
    };
    let text = {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            requires
                ir.wf(),
        ))]
        |part: &[IrKind]| -> Option<String> {
            let mut out = String::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    ir.wf(),
            ))]
            for &item in part {
                let (c, times) = match item {
                    IrKind::Set { .. } | IrKind::Alt { .. } => {
                        (single(&as_set_kind(ir, item)?)?, 1)
                    }
                    IrKind::Repeat {
                        min,
                        max: Some(max),
                        body,
                        ..
                    } if min == max => (single(&as_set(ir, body)?)?, min),
                    _ => return None,
                };
                for _ in 0..times {
                    out.push(c);
                }
            }
            Some(out)
        }
    };
    let first = text(middle.get(..at)?)?;
    let second = text(middle.get(at + 1..)?)?;
    let has_lt = |s: &str| {
        s.chars()
            .any(|c| matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}'))
    };
    if first.is_empty() || second.is_empty() || (line && (has_lt(&first) || has_lt(&second))) {
        return None;
    }
    Some(Literal::Gap {
        first,
        second,
        line,
    })
}

// Verus only (P3b): the walks' measure and its lemmas, erased by plain
// rustc. A node to visit weighs b^(n + 1) (`nfa::weigh`), b above any
// child list's length, so that a node's children, which come before it,
// weigh less in all than the node.
#[cfg(verus_keep_ghost)]
verus! {
/// The base of the walks' weights: above any child list's length.
spec fn walk_base(ir: &Ir) -> nat {
    ir.children@.len() + 2
}

/// The weights of a stack of nodes to visit.
spec fn stack_weight(b: nat, s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        stack_weight(b, s.drop_last()) + weigh(b, s.last())
    }
}

/// `s` from the last.
spec fn reversed(s: Seq<u32>) -> Seq<u32> {
    Seq::new(s.len(), |i: int| s[s.len() - 1 - i])
}

/// The weights of two stacks, one on the other, add.
proof fn lemma_weight_append(b: nat, s: Seq<u32>, t: Seq<u32>)
    ensures
        stack_weight(b, s + t) == stack_weight(b, s) + stack_weight(b, t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
    } else {
        lemma_weight_append(b, s, t.drop_last());
        assert((s + t).drop_last() =~= s + t.drop_last());
        assert((s + t).last() == t.last());
    }
}

/// Nodes below `n` weigh at most b^n each.
proof fn lemma_weight_below(b: nat, t: Seq<u32>, n: u32)
    requires
        b >= 2,
        forall|i: int| 0 <= i < t.len() ==> t[i] < n,
    ensures
        stack_weight(b, t) <= t.len() * pow(b as int, n as nat),
    decreases t.len(),
{
    if t.len() > 0 {
        let p = pow(b as int, n as nat);
        assert forall|i: int| 0 <= i < t.drop_last().len() implies t.drop_last()[i] < n by {
            assert(t.drop_last()[i] == t[i]);
        }
        lemma_weight_below(b, t.drop_last(), n);
        lemma_weigh_below(b, t.last(), n);
        assert((t.len() - 1) * p + p == t.len() * p) by (nonlinear_arith);
    }
}

/// Fewer than b nodes below `n` weigh less than `n`.
proof fn lemma_room_below(b: nat, t: Seq<u32>, n: u32)
    requires
        b >= 2,
        t.len() < b,
        forall|i: int| 0 <= i < t.len() ==> t[i] < n,
    ensures
        stack_weight(b, t) < weigh(b, n),
{
    lemma_weight_below(b, t, n);
    lemma_pow_next(b, n as nat);
    let p = pow(b as int, n as nat);
    assert(t.len() * p < b * p) by (nonlinear_arith)
        requires
            t.len() < b,
            p >= 1;
}

/// Pushing nodes below `n`, fewer than b, where `n` was taken, leaves the
/// stack lighter than it was with `n`.
proof fn lemma_pushed(ir: &Ir, s: Seq<u32>, t: Seq<u32>, n: u32)
    requires
        t.len() < walk_base(ir),
        forall|i: int| 0 <= i < t.len() ==> t[i] < n,
    ensures
        stack_weight(walk_base(ir), s + t) < stack_weight(walk_base(ir), s) + weigh(walk_base(ir), n),
{
    lemma_weight_append(walk_base(ir), s, t);
    lemma_room_below(walk_base(ir), t, n);
}

/// The same for the children of a list below `n`, pushed from the last.
proof fn lemma_pushed_list(ir: &Ir, s: Seq<u32>, first: u32, len: u32, n: u32)
    requires
        list_below(first, len, n as int, ir.children@),
    ensures
        stack_weight(walk_base(ir), s + reversed(ir.children@.subrange(first as int, first + len)))
            < stack_weight(walk_base(ir), s) + weigh(walk_base(ir), n),
{
    let t = reversed(ir.children@.subrange(first as int, first + len));
    assert forall|i: int| 0 <= i < t.len() implies t[i] < n by {
        assert(t[i] == ir.children@[first + (len - 1 - i)]);
    }
    lemma_pushed(ir, s, t, n);
}

/// The children of a list below `n` weigh less than `n`.
proof fn lemma_list_room(ir: &Ir, first: u32, len: u32, n: u32)
    requires
        list_below(first, len, n as int, ir.children@),
    ensures
        stack_weight(walk_base(ir), ir.children@.subrange(first as int, first + len)) < weigh(walk_base(ir), n),
{
    let t = ir.children@.subrange(first as int, first + len);
    assert forall|i: int| 0 <= i < t.len() implies t[i] < n by {
        assert(t[i] == ir.children@[first + i]);
    }
    lemma_room_below(walk_base(ir), t, n);
}

/// Children below a node are below any node after it.
proof fn lemma_below_more(k: IrKind, i: int, j: int, children: Seq<u32>)
    requires
        ir_kind_below(k, i, children),
        i <= j,
    ensures
        ir_kind_below(k, j, children),
{
}
} // verus!

#[cfg(test)]
mod tests;
