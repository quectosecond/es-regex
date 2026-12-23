//! Backreferences in the bounded class (`ARCHITECTURE.md`,
//! "Backreferences"): the class check, and the **finite-memory product**,
//! the regular pattern the matchers run in place of a pattern with
//! backreferences.
//!
//! **The class** (the maintainer, 2026-11-07, widened 2026-11-08). A
//! backreference X `\n` or `\k<name>` (which names every group of the
//! name) **can read** group G when the lowest node holding both is a
//! concatenation that matches G's child first: written first, or written
//! after where the concatenation is matched backwards, inside a lookbehind
//! (§22.2.2 compiles a lookbehind's body with direction backward), and no
//! negative lookaround and no `{0}` lies between G and that node. An X
//! that can read no group always reads undefined, which
//! BackreferenceMatcher matches as the empty string, on every path: G
//! comes later, G is still open (X inside it), G lies in another
//! alternative, G is inside a negative lookaround that X is outside (the
//! continuation after it runs with the captures from before it,
//! §22.2.2.4), or G is under `{0}`; a quantifier around both resets G at
//! each iteration
//! (RepeatMatcher resets the groups inside the quantified atom), so no
//! earlier iteration's value is seen. Such an X is accepted wherever it is,
//! whatever its groups. An X that can read a group is accepted when it is
//! inside no lookaround, and every group it can read is inside no
//! lookaround, inside no quantifier but `?`, `{0,1}`, `{0}` and `{1}`, and
//! matches finitely many strings, at most [`Options::max_backref_values`]
//! of them by the count below; otherwise the pattern is refused with the
//! condition that failed ([`Backreference`]), or the limit.
//!
//! **Why the product is ECMA-262's answer.** In the class, a group G that a
//! backreference can read is traversed at most once on any path of the
//! backtracking search (§22.2.2): no quantifier repeats it, and one of at
//! most one iteration is, for is-match, an alternation: `(x)?` is
//! `(?:(x)|)`, since the empty iteration ECMA-262 rejects past the minimum
//! leaves G unset, which a backreference reads as the empty string, at
//! the same position, as it reads an empty capture; `(x){1}` is `(x)`;
//! `(x){0}` never sets G. G is never reset afterwards, and outside every
//! lookaround its capture is set when G closes and kept to the end, so X
//! reads the text G matched on the same path, or nothing. With X's value
//! a function of the path, the only state is which value each group
//! took, a finite set, so the pattern is regular. The lookarounds of the
//! pattern read no group's value and are not read through one (a
//! backreference inside one reads nothing), so they stay zero-width
//! conditions at a boundary; an empty iteration of a loop changes no
//! carried value, since no group a backreference can read is inside a
//! loop, so rejecting it removes no state the product reaches. The
//! premise of `ARCHITECTURE.md` ("The semantics the engine computes") then
//! gives the rest; the reference matcher checks it on every test and fuzz
//! input.
//!
//! **The product, as built.** A rewrite of the IR, not of the NFA, so that
//! every rung (L0, L1, L3, the lookaround passes) and the bound apply to
//! the result as they do to any regular pattern. The rewrite evaluates the
//! IR with a **context**, the value of each group carried at that point
//! (absent: not set), from the root down: a node that holds no group whose
//! value is carried is copied under the context, each backreference in it
//! becoming the literal text of the value it reads (each code point's case
//! closure under `i` at the backreference, since BackreferenceMatcher
//! compares Canonicalize under the flags in force there, §22.2.2.7.2), or
//! the empty string if it reads none; a node that holds one (a
//! concatenation, alternation, group, or repetition of at most one
//! iteration above it, the "spine") gives one
//! output per context it can end in: a concatenation threads the contexts
//! through its children, an alternation unions them (and `?` unions its
//! body's with the empty string), and a group whose
//! value is carried splits its body by value: its body's paths are
//! enumerated (a zero-width part kept whole, as one atom), each path's
//! strings spelled out, and for each string v the alternatives of the
//! paths that spell it, each set narrowed to v's code point, become the
//! group's output in the context with the group set to v. A group that
//! every backreference able to read it reads under `i` is split by case
//! class instead, its strings keyed by each code point's simple case
//! folding and each set narrowed to the class, since such a backreference
//! compares Canonicalize of both sides (§22.2.2.7.2): `^([a-z]{2})\1$`
//! under `i` carries 676 values, not the 2,916 strings of its closed sets
//! (decided by the goals: it changes no verdict and refuses less). A
//! context keeps
//! a group only while a backreference that reads it lies ahead (its last
//! one has a larger node number), and outputs ending in the same context
//! are merged into one alternation. Where a concatenation's entry splits
//! into several contexts, what it holds so far becomes a prefix they share
//! ([`Fork`]), built once if they end in one context:
//! `^x{1000}(a|...|j)\1$` is `^x{1000}(?:aa|...|jj)$`, the size of the
//! same pattern with the run after. What lies between a split and the
//! merge is one copy per context, which a tree must hold. So the product
//! grows with the values of the groups alive together, and with what
//! lies while they are. Contexts are interned, so passing, comparing and
//! keying one costs O(1); building one is charged its length.
//! Lookarounds are copied with their index: every copy reads the one row
//! of their pass, as the copies a counted repetition makes do (`look.rs`);
//! the indices are renumbered densely, in their order, if a copy is
//! dropped.
//!
//! **The bound** is the general one with E taken as the product's
//! expanded size E', capped by [`Options::max_backref_product`]: at most
//! 4·(k + 1)·(E' + 1)·(n + 1) steps on n code points, k the pattern's
//! lookarounds (copies share their pass, so k does not grow).
//!
//! **Limits.** Three quantities are new here, each with its limit and its
//! error, refused as soon as a running count passes it:
//! - the strings a group may match, counted before anything is built as an
//!   upper bound ([`Options::max_backref_values`],
//!   [`ErrorKind::TooManyBackrefValues`]): per path, the product of its
//!   sets' sizes (4·n for a set of n code points under `i` when a
//!   backreference under `i` reads it inside another group, the most a
//!   case closure holds, [`MAX_FOLD_CLASS`]); a zero-width path counts
//!   one; a backreference counts one plus what it may read;
//! - the work ([`Options::max_backref_work`],
//!   [`ErrorKind::BackrefWorkTooLarge`]): each backreference related to
//!   each group it names (a step per level of nesting walked), each atom
//!   of each path enumerated (a path copied where it branches, extended
//!   in place where it does not), each string spelled out (its length),
//!   each case closure taken, and each context built or projected (its
//!   length, times the comparisons of its lookup);
//! - the product ([`Options::max_backref_product`],
//!   [`ErrorKind::BackrefProductTooLarge`]): every node built, and the
//!   final expanded size E'.
//!
//! And an old one: every set node the product builds, copies included,
//! counts its intervals against `Options::max_set_ranges`, as lowering
//! counts the input's, since every later stage reads a set once per node.
//!
//! Everything is a loop over explicit stacks, never recursion.
//!
//! [`Options::max_backref_values`]: crate::Options::max_backref_values
//! [`Options::max_backref_work`]: crate::Options::max_backref_work
//! [`Options::max_backref_product`]: crate::Options::max_backref_product

use alloc::collections::{btree_map, BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

use crate::error::{Backreference, Error, ErrorKind};
use crate::ir::{Ir, IrKind, IrNode, PatternClass};
use crate::options::Options;
use crate::set::CodePointSet;
use crate::unicode::{self, codec};

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::ir::{ir_children_before, ir_kind_below, ranges_ordered};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// No node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const NONE: u32 = u32::MAX;

/// The most code points a class of simple case folding holds: four, such
/// as U+0398, U+03B8, U+03D1 and U+03F4 (a test checks it against the
/// tables).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_FOLD_CLASS: u64 = 4;

/// The flag of a node inside a quantifier, and inside a lookaround.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const IN_REPEAT: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const IN_LOOK: u8 = 2;

/// The output arena's flags: the node matches something, and it can
/// consume a code point.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ALIVE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CONSUMES: u8 = 2;

/// What the product did with a pattern's backreferences.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
// Verus (P3b): visible to the proof, which builds one in `product` (P1 kept
// it opaque: it reads none of its fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Summary {
    /// The backreference nodes.
    pub(crate) readers: u32,
    /// Those that read no group's value on any path (forward references,
    /// references inside their own group, from another alternative): each
    /// matches the empty string.
    pub(crate) unset: u32,
    /// The groups whose values the product carries.
    pub(crate) groups: u32,
    /// Their distinct values, summed.
    pub(crate) values: u32,
    /// The pattern's own expanded size E (the product's is the IR's).
    pub(crate) expanded_size: u32,
}

/// A pattern's product: a regular IR, and what was done.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Product {
    pub(crate) ir: Ir,
    pub(crate) summary: Summary,
}

/// How the product treats the backreferences.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Readers {
    /// As ECMA-262 does.
    Read,
    /// As if every one read nothing (each matches the empty string): the
    /// tests' measure of whether a backreference decides a verdict.
    #[cfg(test)]
    Empty,
}

/// The language of an IR node as the class check counts it.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Lang {
    /// It matches some string (assertions and lookarounds taken as true).
    alive: bool,
    /// It matches some string of at least one code point.
    consumes: bool,
    /// It matches infinitely many strings.
    infinite: bool,
    /// An upper bound on its strings: its paths, each counted as the
    /// product of its sets' sizes (one for a zero-width node).
    count: u64,
    /// The same with every set of n code points counted 4·n: an upper bound
    /// on the strings of its case closure.
    count_i: u64,
    /// An upper bound on the case classes of its strings (strings equal
    /// under Canonicalize with `i` counted once): its paths, each counted
    /// as the product of its sets' classes; the count of a group every
    /// backreference reads under `i`.
    count_c: u64,
}

/// Σ_{t = min}^{max} b^t, saturating.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        min <= max,
))]
fn powers(b: u64, min: u32, max: u32) -> u64 {
    match b {
        0 => u64::from(min == 0),
        1 => u64::from(max - min) + 1,
        _ => {
            let mut p: u64 = 1;
            let mut sum: u64 = 0;
            for t in 0..=max {
                if t >= min {
                    sum = sum.saturating_add(p);
                }
                if t == max {
                    break;
                }
                p = p.saturating_mul(b);
                // b^(t + 1) saturates, and some later term, t + 1 or min,
                // is within max: so does the sum.
                if p == u64::MAX {
                    return u64::MAX;
                }
            }
            sum
        }
    }
}

/// The number of code points of a set.
// Verus (P3b): a loop, where it was `r.iter().fold(..)`, which this Verus's
// vstd does not specify.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ranges_ordered(r@),
))]
fn set_size(r: &[(u32, u32)]) -> u64 {
    let mut t = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == r@.as_ref(),
            ranges_ordered(r@),
    ))]
    for &(lo, hi) in r.iter() {
        t = t.saturating_add(u64::from(hi - lo) + 1);
    }
    t
}

/// A context: the value (an index into the group's [`Values`]) of each
/// group carried at a point, sorted by group; a group absent is not set.
/// Contexts are interned ([`Ctxs`]): the evaluation passes their ids, so
/// that copying, comparing and keying one costs O(1), and building one
/// is charged as work.
type Ctx = Vec<(u32, u32)>;

/// The interned contexts, by id (0 the empty one), and the memo of
/// [`Build::project`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Ctxs {
    list: Vec<Ctx>,
    ids: BTreeMap<Ctx, u32>,
    projected: BTreeMap<(u32, u32), u32>,
}

impl Ctxs {
    // Verus (P3b): an associated function of `Ctxs`, where it was
    // `Default::default`: this Verus takes a postcondition on a trait's
    // method only if the trait declares it, and the product needs to know
    // the interner starts with the empty context alone.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.list@.len() == 1,
            r.list@[0]@.len() == 0,
    ))]
    fn new() -> Self {
        let mut ids = BTreeMap::new();
        ids.insert(Vec::new(), 0);
        Self {
            list: vec![Vec::new()],
            ids,
            projected: BTreeMap::new(),
        }
    }
}

/// A shared prefix of a concatenation's entries: the output nodes before
/// the point where the entry it ended split into several contexts, below
/// its own parent prefix. It is used where it first lands and copied for
/// every later use.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Fork {
    parent: Option<u32>,
    depth: u32,
    seq: Vec<u32>,
    used: bool,
}

/// A concatenation's partial output: a shared prefix, the nodes since it,
/// and the context it ends in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Entry {
    fork: Option<u32>,
    seq: Vec<u32>,
    ctx: u32,
}

/// A group's distinct values, interned.
#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Values {
    ids: BTreeMap<Vec<u32>, u32>,
    list: Vec<Vec<u32>>,
}

/// One atom of a path through a group's body: a set (its slot in the
/// output's intervals), or a zero-width node of the output, kept whole.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Atom {
    Set(u32, u32),
    Zero(u32),
}

/// The output arena: nodes built in any order, children before parents,
/// with unreachable ones left behind; [`Build::finish`] compacts it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Out {
    nodes: Vec<IrNode>,
    children: Vec<u32>,
    ranges: Vec<(u32, u32)>,
    /// [`ALIVE`] and [`CONSUMES`], per node.
    flags: Vec<u8>,
    /// The output slot of each slot of the input IR copied so far.
    slots: BTreeMap<(u32, u32), (u32, u32)>,
    /// The slots of single code points, and of their case closures.
    singles: BTreeMap<(u32, bool), (u32, u32)>,
}

/// One step of the evaluation of the spine.
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Frame {
    /// Evaluate input node `node` under context `ctx`: its outputs go on
    /// the results stack.
    Eval { node: u32, ctx: u32 },
    /// A concatenation: the entries still to extend with child `idx`,
    /// those extended, and the entry whose child's outputs are on the
    /// results stack, if any.
    Concat {
        node: u32,
        idx: u32,
        todo: Vec<Entry>,
        done: Vec<Entry>,
        waiting: Option<Entry>,
    },
    /// An alternation: the outputs of its children before `idx`, and
    /// whether child `idx - 1`'s outputs are on the results stack.
    Alt {
        node: u32,
        idx: u32,
        ctx: u32,
        acc: Vec<(u32, u32)>,
        waiting: bool,
    },
    /// A group whose body's outputs are on the results stack: split by
    /// value if the product carries its value.
    Group {
        node: u32,
        index: u32,
        carried: bool,
    },
    /// A repetition of at most one iteration (`?`, `{0,1}`, `{1}`) whose
    /// body's outputs are on the results stack: those, and for `?` the
    /// empty string in context `ctx` (`(x)?` is `(?:(x)|)` for is-match).
    Once { node: u32, ctx: u32, optional: bool },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Build<'a> {
    ir: &'a Ir,
    opts: &'a Options,
    /// The span of the first backreference: where a limit of the product
    /// is reported.
    span: (u32, u32),
    /// The groups each backreference may read a value of.
    readable: BTreeMap<u32, Vec<u32>>,
    /// By group index: the largest node number of a backreference that
    /// may read it (0: none, the group is not carried).
    last_reader: Vec<u32>,
    /// The input nodes that hold a carried group, or are one.
    spine: Vec<bool>,
    out: Out,
    values: BTreeMap<u32, Values>,
    ctxs: Ctxs,
    forks: Vec<Fork>,
    work: u64,
    built: u64,
    /// What is counted against `max_set_ranges` (`ir.rs`): the work of
    /// building the input's sets, and the intervals of every set node
    /// the product builds, copies included.
    set_cost: u64,
    /// By group index: whether the group's values are its case classes
    /// (every backreference that can read it is under `i`).
    canonical: Vec<bool>,
}

impl Build<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn product_error(&self) -> Error {
        Error::new(
            ErrorKind::BackrefProductTooLarge {
                max: self.opts.max_backref_product,
            },
            self.span.0 as usize..self.span.1 as usize,
        )
    }

    // Verus (P3b): the work, the measure of every loop that charges each step.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok ==> final(self).work == old(self).work + w
                && final(self).work <= final(self).opts.max_backref_work,
            *final(self) == (Build { work: final(self).work, ..*old(self) }),
            r is Ok ==> final(self).kept(old(self)),
            r is Ok && old(self).wf() ==> final(self).wf(),
    ))]
    fn charge(&mut self, w: u64) -> Result<(), Error> {
        self.work = self.work.saturating_add(w);
        if self.work > u64::from(self.opts.max_backref_work) {
            return Err(work_error(self.opts, self.span));
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(n) ==> id < self.ir.nodes@.len() && n == self.ir.nodes@[id as int],
    ))]
    fn node(&self, id: u32) -> Result<IrNode, Error> {
        self.ir
            .nodes
            .get(id as usize)
            .copied()
            .ok_or_else(|| self.product_error())
    }

    /// Adds a node to the output, its flags computed from its children's;
    /// a set node's intervals are charged against `max_set_ranges`, as
    /// lowering charges every set node of the input, since the later
    /// stages read a set once per node.
    // Verus (P3b): the new node's children exist already, so they come
    // before it; the nodes built stay within `max_backref_product`, and
    // a set node built leaves the intervals counted within
    // `max_set_ranges`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ir_kind_below(kind, old(self).out.nodes@.len() as int, old(self).out.children@),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& id == old(self).out.nodes@.len()
                &&& final(self).out.nodes@ == old(self).out.nodes@.push(IrNode { kind, start, end })
                &&& final(self).out.children@ == old(self).out.children@
                &&& final(self).work == old(self).work
                &&& final(self).forks == old(self).forks
                &&& final(self).ctxs == old(self).ctxs
                &&& final(self).set_cost >= old(self).set_cost
                &&& kind is Set ==> final(self).set_cost <= final(self).opts.max_set_ranges
            },
    ))]
    fn push(&mut self, kind: IrKind, start: u32, end: u32) -> Result<u32, Error> {
        self.built += 1;
        if self.built > u64::from(self.opts.max_backref_product) {
            return Err(self.product_error());
        }
        if let IrKind::Set { len, .. } = kind {
            self.set_cost = self.set_cost.saturating_add(u64::from(len));
            if self.set_cost > u64::from(self.opts.max_set_ranges) {
                return Err(Error::new(
                    ErrorKind::TooManySetRanges {
                        max: self.opts.max_set_ranges,
                    },
                    start as usize..end as usize,
                ));
            }
        }
        let flag = |c: u32| self.out.flags.get(c as usize).copied().unwrap_or(0);
        let f = match kind {
            IrKind::Empty | IrKind::Assert(_) | IrKind::Look { .. } => ALIVE,
            IrKind::Set { len, .. } => {
                if len > 0 {
                    ALIVE | CONSUMES
                } else {
                    0
                }
            }
            IrKind::Concat { first, len } => {
                let kids = self.out_list(first, len);
                let alive = kids.iter().all(|&c| flag(c) & ALIVE != 0);
                let consumes = kids.iter().any(|&c| flag(c) & CONSUMES != 0);
                if !alive {
                    0
                } else if consumes {
                    ALIVE | CONSUMES
                } else {
                    ALIVE
                }
            }
            IrKind::Alt { first, len } => {
                let kids = self.out_list(first, len);
                kids.iter()
                    .map(|&c| if flag(c) & ALIVE != 0 { flag(c) } else { 0 })
                    .fold(0, |a, b| a | b)
            }
            IrKind::Repeat { min, max, body, .. } => {
                let b = flag(body);
                let alive = min == 0 || b & ALIVE != 0;
                let consumes = b & CONSUMES != 0 && max != Some(0);
                match (alive, consumes) {
                    (false, _) => 0,
                    (true, true) => ALIVE | CONSUMES,
                    (true, false) => ALIVE,
                }
            }
            // Never built in the output.
            IrKind::Group { .. } | IrKind::Backref { .. } => return Err(self.product_error()),
        };
        let id = u32::try_from(self.out.nodes.len()).map_err(|_| self.product_error())?;
        self.out.nodes.push(IrNode { kind, start, end });
        self.out.flags.push(f);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_push_node(old(self).out.nodes@, self.out.nodes@, self.out.children@);
        }
        Ok(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            first + len <= self.out.children@.len() ==> r@
                == self.out.children@.subrange(first as int, first + len),
    ))]
    fn out_list(&self, first: u32, len: u32) -> &[u32] {
        // Verus (P3b): a vector's length is a `usize`.
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.out.children@.len() == self.out.children.len()); }
        let first = first as usize;
        self.out
            .children
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    /// A child list in the output.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ids_ok(kids@, old(self).out.nodes@.len()),
        ensures
            r matches Ok((first, len)) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& final(self).out.nodes@ == old(self).out.nodes@
                &&& final(self).work == old(self).work
                &&& final(self).forks == old(self).forks
                &&& final(self).ctxs == old(self).ctxs
                &&& len == kids@.len()
                &&& crate::ast::list_below(
                    first,
                    len,
                    final(self).out.nodes@.len() as int,
                    final(self).out.children@,
                )
            },
    ))]
    fn list(&mut self, kids: &[u32]) -> Result<(u32, u32), Error> {
        let first = u32::try_from(self.out.children.len()).map_err(|_| self.product_error())?;
        let len = u32::try_from(kids.len()).map_err(|_| self.product_error())?;
        self.out.children.extend_from_slice(kids);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_children_grow(self.out.nodes@, old(self).out.children@, self.out.children@);
        }
        Ok((first, len))
    }

    /// The concatenation of `kids`: the empty node for none, the one for
    /// one.
    // Verus (P3b): a match on the length, where it was on the slice
    // (`[]`, `&[one]`): this Verus does not support slice patterns.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ids_ok(kids@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& id < final(self).out.nodes@.len()
                &&& final(self).work == old(self).work
                &&& final(self).forks == old(self).forks
                &&& final(self).ctxs == old(self).ctxs
            },
    ))]
    fn concat(&mut self, kids: Vec<u32>, start: u32, end: u32) -> Result<u32, Error> {
        match kids.len() {
            0 => self.push(IrKind::Empty, start, end),
            1 => Ok(kids[0]),
            _ => {
                let (first, len) = self.list(&kids)?;
                self.push(IrKind::Concat { first, len }, start, end)
            }
        }
    }

    /// The alternation of `kids`: the empty set for none, the one for one.
    // Verus (P3b): a match on the length, as `concat`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ids_ok(kids@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& id < final(self).out.nodes@.len()
                &&& final(self).work == old(self).work
                &&& final(self).forks == old(self).forks
                &&& final(self).ctxs == old(self).ctxs
            },
    ))]
    fn alt(&mut self, kids: Vec<u32>, start: u32, end: u32) -> Result<u32, Error> {
        match kids.len() {
            0 => self.push(IrKind::Set { first: 0, len: 0 }, start, end),
            1 => Ok(kids[0]),
            _ => {
                let (first, len) = self.list(&kids)?;
                self.push(IrKind::Alt { first, len }, start, end)
            }
        }
    }

    /// The output slot of the input set `ranges[first..first + len]`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).kept(old(self))
                && final(self).work == old(self).work,
    ))]
    fn slot(&mut self, first: u32, len: u32) -> Result<(u32, u32), Error> {
        if let Some(&s) = self.out.slots.get(&(first, len)) {
            return Ok(s);
        }
        let r = self.ir.set(first, len);
        let s = self.new_slot(r)?;
        self.out.slots.insert((first, len), s);
        Ok(s)
    }

    /// The intervals of output slot `(first, len)`, copied.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() <= self.out.ranges@.len(),
    ))]
    fn slot_ranges(&self, first: u32, len: u32) -> Vec<(u32, u32)> {
        self.out
            .ranges
            .get(first as usize..(first as usize).saturating_add(len as usize))
            .unwrap_or(&[])
            .to_vec()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).wf(),
        ensures
            res is Ok ==> final(self).wf() && final(self).kept(old(self))
                && final(self).work == old(self).work,
    ))]
    fn new_slot(&mut self, r: &[(u32, u32)]) -> Result<(u32, u32), Error> {
        let first = u32::try_from(self.out.ranges.len()).map_err(|_| self.product_error())?;
        let len = u32::try_from(r.len()).map_err(|_| self.product_error())?;
        self.out.ranges.extend_from_slice(r);
        Ok((first, len))
    }

    /// The slot of the code point `c`, or of its case closure if
    /// `ignore_case`: the code points whose simple case folding is `c`'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).kept(old(self)),
    ))]
    fn single(&mut self, c: u32, ignore_case: bool) -> Result<(u32, u32), Error> {
        if let Some(&s) = self.out.singles.get(&(c, ignore_case)) {
            return Ok(s);
        }
        let one = CodePointSet::from_ranges(&[(c, c)]);
        let s = if ignore_case {
            let mut w = 0;
            let closed = unicode::case_closure(&one, &mut w);
            self.charge(w)?;
            self.new_slot(closed.ranges())?
        } else {
            self.new_slot(one.ranges())?
        };
        self.out.singles.insert((c, ignore_case), s);
        Ok(s)
    }

    /// The id of context `c`, interned: a new one charged its length times
    /// the comparisons a lookup makes.
    // Verus (P3b): a context is charged at least its length, which keeps
    // every interned one within `max_backref_work` entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            c@.len() <= u32::MAX as nat + 1,
        ensures
            r is Ok ==> final(self).wf() && final(self).kept(old(self))
                && final(self).work > old(self).work,
    ))]
    fn intern(&mut self, c: Ctx) -> Result<u32, Error> {
        if let Some(&id) = self.ctxs.ids.get(&c) {
            let bits = 64 - (self.ctxs.list.len() as u64).leading_zeros();
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::std_specs::bits::axiom_u64_leading_zeros(self.ctxs.list.len() as u64);
                lemma_intern_charge(c@.len(), bits as nat);
            }
            self.charge(1 + c.len() as u64 * u64::from(bits))?;
            return Ok(id);
        }
        let bits = 64 - (self.ctxs.list.len() as u64).leading_zeros();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::bits::axiom_u64_leading_zeros(self.ctxs.list.len() as u64);
            lemma_intern_charge(c@.len(), if bits >= 1 { bits as nat } else { 1 });
        }
        self.charge(1 + 2 * c.len() as u64 * u64::from(bits.max(1)))?;
        let id = u32::try_from(self.ctxs.list.len()).map_err(|_| self.product_error())?;
        self.ctxs.ids.insert(c.clone(), id);
        self.ctxs.list.push(c);
        Ok(id)
    }

    /// Context `ctx` with group `g` set to value `v`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).kept(old(self))
                && final(self).work > old(self).work,
    ))]
    fn with(&mut self, ctx: u32, g: u32, v: u32) -> Result<u32, Error> {
        let mut c = self
            .ctxs
            .list
            .get(ctx as usize)
            .cloned()
            .ok_or_else(|| self.product_error())?;
        let at = c.partition_point(|&(h, _)| h < g);
        c.insert(at, (g, v));
        self.intern(c)
    }

    /// Context `ctx` with only the groups a backreference after input
    /// node `node` may still read: memoised, a new projection charged its
    /// length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).wf() && final(self).kept(old(self)),
    ))]
    fn project(&mut self, ctx: u32, node: u32) -> Result<u32, Error> {
        if ctx == 0 {
            return Ok(0);
        }
        if let Some(&p) = self.ctxs.projected.get(&(ctx, node)) {
            return Ok(p);
        }
        let mut c = self
            .ctxs
            .list
            .get(ctx as usize)
            .cloned()
            .ok_or_else(|| self.product_error())?;
        self.charge(1 + c.len() as u64)?;
        c.retain(|&(g, _)| self.last_reader.get(g as usize).is_some_and(|&x| x > node));
        let p = self.intern(c)?;
        self.ctxs.projected.insert((ctx, node), p);
        Ok(p)
    }

    /// Backreference `x` under context `ctx`: the literal of the value it
    /// reads, or the empty string.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& id < final(self).out.nodes@.len()
                &&& final(self).work > old(self).work
            },
    ))]
    fn reader(&mut self, x: u32, ctx: u32) -> Result<u32, Error> {
        let node = self.node(x)?;
        let IrKind::Backref { ignore_case, .. } = node.kind else {
            return Err(self.product_error());
        };
        let ctx = self
            .ctxs
            .list
            .get(ctx as usize)
            .ok_or_else(|| self.product_error())?;
        // The value it reads: the one entry of the context among the groups
        // it can read (of one name, at most one is set), found from the
        // shorter side, each probe a binary search of the other, charged.
        let gs = self.readable.get(&x).map_or(&[][..], Vec::as_slice);
        let probes = gs.len().min(ctx.len()) as u64;
        let value = if gs.len() <= ctx.len() {
            gs.iter().find_map(|g| {
                ctx.binary_search_by_key(g, |&(h, _)| h)
                    .ok()
                    .and_then(|i| ctx.get(i))
                    .copied()
            })
        } else {
            // Verus (P3b): `copied` after `find`, where it was before: a
            // provided method of `Iterator`, which this Verus cannot specify.
            ctx.iter()
                .find(|(h, _)| gs.binary_search(h).is_ok())
                .copied()
        };
        self.charge(1 + probes)?;
        let Some((g, v)) = value else {
            return self.push(IrKind::Empty, node.start, node.end);
        };
        let text = self
            .values
            .get(&g)
            .and_then(|vals| vals.list.get(v as usize))
            .cloned()
            .ok_or_else(|| self.product_error())?;
        let mut kids = Vec::with_capacity(text.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.after(&s0),
                ids_ok(kids@, self.out.nodes@.len()),
        ))]
        for c in text {
            let (first, len) = self.single(c, ignore_case)?;
            kids.push(self.push(IrKind::Set { first, len }, node.start, node.end)?);
        }
        self.concat(kids, node.start, node.end)
    }

    /// Input node `root`, which holds no carried group, under `ctx`: copied
    /// with its groups opened and each backreference resolved.
    // Verus (P3b): every step is charged, so the walk ends within
    // `max_backref_work` steps, whatever the input's shape.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& id < final(self).out.nodes@.len()
                &&& final(self).work > old(self).work
            },
    ))]
    fn subst(&mut self, root: u32, ctx: u32) -> Result<u32, Error> {
        let mut stack = vec![(root, false)];
        let mut res: Vec<u32> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.after(&s0),
                ids_ok(res@, self.out.nodes@.len()),
                res@.len() > 0 ==> self.work > s0.work,
            decreases self.opts.max_backref_work - self.work,
        ))]
        while let Some((id, done)) = stack.pop() {
            self.charge(1)?;
            let n = self.node(id)?;
            let (s, e) = (n.start, n.end);
            match (n.kind, done) {
                (IrKind::Concat { first, len } | IrKind::Alt { first, len }, false) => {
                    stack.push((id, true));
                    for &c in self.ir.list(first, len).iter().rev() {
                        stack.push((c, false));
                    }
                }
                (
                    IrKind::Repeat { body, .. }
                    | IrKind::Look { body, .. }
                    | IrKind::Group { body, .. },
                    false,
                ) => {
                    stack.push((id, true));
                    stack.push((body, false));
                }
                (IrKind::Concat { len, .. } | IrKind::Alt { len, .. }, true) => {
                    let base = res
                        .len()
                        .checked_sub(len as usize)
                        .ok_or_else(|| self.product_error())?;
                    let kids = res.split_off(base);
                    let (first, len) = self.list(&kids)?;
                    let kind = if matches!(n.kind, IrKind::Concat { .. }) {
                        IrKind::Concat { first, len }
                    } else {
                        IrKind::Alt { first, len }
                    };
                    res.push(self.push(kind, s, e)?);
                }
                (
                    IrKind::Repeat {
                        min, max, greedy, ..
                    },
                    true,
                ) => {
                    let body = res.pop().ok_or_else(|| self.product_error())?;
                    let kind = IrKind::Repeat {
                        min,
                        max,
                        greedy,
                        body,
                    };
                    res.push(self.push(kind, s, e)?);
                }
                (
                    IrKind::Look {
                        behind,
                        negative,
                        index,
                        ..
                    },
                    true,
                ) => {
                    let body = res.pop().ok_or_else(|| self.product_error())?;
                    let kind = IrKind::Look {
                        behind,
                        negative,
                        index,
                        body,
                    };
                    res.push(self.push(kind, s, e)?);
                }
                // A group is its body: the product has no captures.
                (IrKind::Group { .. }, true) => {}
                (IrKind::Empty, _) => res.push(self.push(IrKind::Empty, s, e)?),
                (IrKind::Assert(a), _) => res.push(self.push(IrKind::Assert(a), s, e)?),
                (IrKind::Set { first, len }, _) => {
                    let (first, len) = self.slot(first, len)?;
                    res.push(self.push(IrKind::Set { first, len }, s, e)?);
                }
                (IrKind::Backref { .. }, _) => res.push(self.reader(id, ctx)?),
            }
        }
        // Verus (P3b): a match on the length, as `concat`.
        match res.len() {
            1 => Ok(res[0]),
            _ => Err(self.product_error()),
        }
    }

    /// A copy of the output's subtree at `root`.
    // Verus (P3b): the walk ends because every output node's children come
    // before it (`Build::wf`): each node it visits replaces itself on the
    // stack by nodes of smaller index, so `walk_measure`, which weighs a
    // node to visit b^(id + 1) for a b above any node's number of children,
    // decreases. The nodes it visits are those of the arena as it was at
    // the start; the copies go after them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            root < old(self).out.nodes@.len(),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& id < final(self).out.nodes@.len()
                &&& final(self).work == old(self).work
                &&& final(self).forks == old(self).forks
                &&& final(self).ctxs == old(self).ctxs
            },
    ))]
    fn copy(&mut self, root: u32) -> Result<u32, Error> {
        let mut stack = vec![(root, false)];
        let mut res: Vec<u32> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *self;
            // The base of the walk's weights, above any node's number of
            // children.
            let ghost b: nat = self.out.children@.len() + 3;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s0.wf(),
                self.wf(),
                self.after(&s0),
                self.work == s0.work,
                self.forks == s0.forks,
                self.ctxs == s0.ctxs,
                b == s0.out.children@.len() + 3,
                forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).0 < s0.out.nodes@.len(),
                ids_ok(res@, self.out.nodes@.len()),
            decreases walk_measure(stack@, b),
        ))]
        while let Some((id, done)) = stack.pop() {
            // Verus (P3b): what the pop took off, a node to visit weighing
            // at least one; `m`, what is left.
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost m = walk_measure(stack@, b); }
            #[cfg(verus_keep_ghost)]
            proof! { lemma_walk_step(b, id as nat, 0); }
            let n = *self
                .out
                .nodes
                .get(id as usize)
                .ok_or_else(|| self.product_error())?;
            let (s, e) = (n.start, n.end);
            // Verus (P3b): the node is one of the arena at the start, whose
            // children come before it.
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(n == s0.out.nodes@[id as int]);
                assert(ir_kind_below(s0.out.nodes@[id as int].kind, id as int, s0.out.children@));
            }
            match (n.kind, done) {
                (IrKind::Concat { first, len } | IrKind::Alt { first, len }, false) => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st0 = stack@; }
                    stack.push((id, true));
                    let kids = self.out_list(first, len).to_vec();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(st0, (id, true), b);
                        lemma_walk_step(b, id as nat, kids@.len());
                        assert forall|j: int| 0 <= j < kids@.len() implies #[trigger] kids@[j] < id by {
                            assert(self.out.children@[first + j] == s0.out.children@[first + j]);
                        }
                    }
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            it.seq().len() == kids@.len(),
                            forall|j: int| 0 <= j < it.seq().len() ==> *(#[trigger] it.seq()[j]) < id,
                            id < s0.out.nodes@.len(),
                            b >= 3,
                            forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).0 < s0.out.nodes@.len(),
                            walk_measure(stack@, b) + (kids@.len() - it.index()) * pow(b as int, id as nat)
                                <= m + 1 + kids@.len() * pow(b as int, id as nat),
                    ))]
                    for &c in kids.iter().rev() {
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost st1 = stack@; }
                        stack.push((c, false));
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_walk_push(st1, (c, false), b);
                            assert(b >= 3);
                            lemma_walk_child(b, c, id as nat, (kids@.len() - it.index() - 1) as nat);
                        }
                    }
                }
                (IrKind::Repeat { body, .. } | IrKind::Look { body, .. }, false) => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st0 = stack@; }
                    stack.push((id, true));
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st1 = stack@; }
                    stack.push((body, false));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(st0, (id, true), b);
                        lemma_walk_push(st1, (body, false), b);
                        lemma_walk_step(b, id as nat, 1);
                        lemma_walk_child(b, body, id as nat, 0);
                    }
                }
                (IrKind::Concat { len, .. } | IrKind::Alt { len, .. }, true) => {
                    let base = res
                        .len()
                        .checked_sub(len as usize)
                        .ok_or_else(|| self.product_error())?;
                    let kids = res.split_off(base);
                    let (first, len) = self.list(&kids)?;
                    let kind = if matches!(n.kind, IrKind::Concat { .. }) {
                        IrKind::Concat { first, len }
                    } else {
                        IrKind::Alt { first, len }
                    };
                    res.push(self.push(kind, s, e)?);
                }
                (IrKind::Repeat { .. } | IrKind::Look { .. }, true) => {
                    let body = res.pop().ok_or_else(|| self.product_error())?;
                    let kind = match n.kind {
                        IrKind::Repeat {
                            min, max, greedy, ..
                        } => IrKind::Repeat {
                            min,
                            max,
                            greedy,
                            body,
                        },
                        IrKind::Look {
                            behind,
                            negative,
                            index,
                            ..
                        } => IrKind::Look {
                            behind,
                            negative,
                            index,
                            body,
                        },
                        _ => return Err(self.product_error()),
                    };
                    res.push(self.push(kind, s, e)?);
                }
                (k @ (IrKind::Empty | IrKind::Assert(_) | IrKind::Set { .. }), _) => {
                    res.push(self.push(k, s, e)?);
                }
                (IrKind::Group { .. } | IrKind::Backref { .. }, _) => {
                    return Err(self.product_error())
                }
            }
        }
        // Verus (P3b): a match on the length, as `concat`.
        match res.len() {
            1 => Ok(res[0]),
            _ => Err(self.product_error()),
        }
    }

    /// Copies of the output nodes `seq`.
    // Verus (P3b): a loop, where it was `seq.iter().map(|&n|
    // self.copy(n)).collect()`: a closure that captures a mutable reference
    // is not supported. It stops at the first error, as collecting into a
    // `Result` does, and grows the vector from empty, as that does.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ids_ok(seq@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& ids_ok(v@, final(self).out.nodes@.len())
                &&& v@.len() == seq@.len()
                &&& final(self).work == old(self).work
                &&& final(self).forks == old(self).forks
                &&& final(self).ctxs == old(self).ctxs
            },
    ))]
    fn copy_seq(&mut self, seq: &[u32]) -> Result<Vec<u32>, Error> {
        let mut out = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == seq@.as_ref(),
                ids_ok(seq@, s0.out.nodes@.len()),
                self.wf(),
                self.after(&s0),
                self.work == s0.work,
                self.forks == s0.forks,
                self.ctxs == s0.ctxs,
                ids_ok(out@, self.out.nodes@.len()),
                out@.len() == it.index(),
        ))]
        for &n in seq.iter() {
            out.push(self.copy(n)?);
        }
        Ok(out)
    }

    /// `a` × `b`: every path of `a` followed by every path of `b`. A path
    /// of `a` is extended in place by the last path of `b` and copied only
    /// for the others, each copy charged its length: a single path (a
    /// fixed run, `a{3000}`) grows by what it adds, not by its length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            paths_ok(a@, old(self).out.nodes@.len()),
            paths_ok(b@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).charged(old(self))
                &&& final(self).work <= final(self).opts.max_backref_work || final(self).work
                    == old(self).work
                &&& paths_ok(v@, final(self).out.nodes@.len())
            },
    ))]
    fn cartesian(&mut self, a: Vec<Vec<Atom>>, b: &[Vec<Atom>]) -> Result<Vec<Vec<Atom>>, Error> {
        let Some((last, init)) = b.split_last() else {
            return Ok(Vec::new());
        };
        let mut out = Vec::with_capacity(a.len().saturating_mul(b.len()));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *self;
            let ghost n = self.out.nodes@.len();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(atoms_ok(last@, n)) by {
                assert(b@[b@.len() - 1] == *last);
            }
            assert(paths_ok(init@, n)) by {
                assert forall|i: int| 0 <= i < init@.len() implies atoms_ok((#[trigger] init@[i])@, n) by {
                    assert(init@[i] == b@[i]);
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                paths_ok(it.seq(), n),
                paths_ok(init@, n),
                atoms_ok(last@, n),
                n == s0.out.nodes@.len(),
                self.charged(&s0),
                self.work <= self.opts.max_backref_work || self.work == s0.work,
                paths_ok(out@, n),
        ))]
        for mut x in a {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::trusted::axiom_vec_len(&x);
                crate::trusted::axiom_vec_len(last);
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(jt =>
                invariant
                    jt.seq() == init@.as_ref(),
                    paths_ok(init@, n),
                    atoms_ok(x@, n),
                    x@.len() <= isize::MAX,
                    n == s0.out.nodes@.len(),
                    self.charged(&s0),
                    self.work <= self.opts.max_backref_work || self.work == s0.work,
                    paths_ok(out@, n),
            ))]
            for y in init {
                #[cfg(verus_keep_ghost)]
                proof! { crate::trusted::axiom_vec_len(y); }
                self.charge(1 + (x.len() + y.len()) as u64)?;
                let mut p = x.clone();
                p.extend_from_slice(y);
                #[cfg(verus_keep_ghost)]
                proof! { assert(atoms_ok(p@, n)); }
                out.push(p);
            }
            self.charge(1 + last.len() as u64)?;
            x.extend_from_slice(last);
            #[cfg(verus_keep_ghost)]
            proof! { assert(atoms_ok(x@, n)); }
            out.push(x);
        }
        Ok(out)
    }

    /// The paths through the output subtree at `root`: a zero-width part
    /// as one atom, empty sets dropped (with their paths).
    // Verus (P3b): the walk of `copy`, with its measure; it adds no node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            root < old(self).out.nodes@.len(),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).charged(old(self))
                &&& paths_ok(v@, final(self).out.nodes@.len())
            },
    ))]
    fn paths(&mut self, root: u32) -> Result<Vec<Vec<Atom>>, Error> {
        let mut stack = vec![(root, false)];
        let mut res: Vec<Vec<Vec<Atom>>> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *self;
            let ghost nn = self.out.nodes@.len();
            let ghost wb: nat = self.out.children@.len() + 3;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s0.wf(),
                self.wf(),
                self.charged(&s0),
                nn == s0.out.nodes@.len(),
                wb == s0.out.children@.len() + 3,
                forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).0 < nn,
                forall|k: int| 0 <= k < res@.len() ==> paths_ok((#[trigger] res@[k])@, nn),
            decreases walk_measure(stack@, wb),
        ))]
        while let Some((id, done)) = stack.pop() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost m = walk_measure(stack@, wb); }
            #[cfg(verus_keep_ghost)]
            proof! { lemma_walk_step(wb, id as nat, 0); }
            let n = *self
                .out
                .nodes
                .get(id as usize)
                .ok_or_else(|| self.product_error())?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ir_kind_below(s0.out.nodes@[id as int].kind, id as int, s0.out.children@));
            }
            let f = self.out.flags.get(id as usize).copied().unwrap_or(0);
            if f & CONSUMES == 0 {
                self.charge(1)?;
                res.push(match (f & ALIVE != 0, n.kind) {
                    (false, _) => Vec::new(),
                    (true, IrKind::Empty) => vec![Vec::new()],
                    (true, _) => vec![vec![Atom::Zero(id)]],
                });
                continue;
            }
            match (n.kind, done) {
                (IrKind::Set { first, len }, _) => {
                    self.charge(1)?;
                    res.push(vec![vec![Atom::Set(first, len)]]);
                }
                (IrKind::Concat { first, len } | IrKind::Alt { first, len }, false) => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st0 = stack@; }
                    stack.push((id, true));
                    let kids = self.out_list(first, len).to_vec();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(st0, (id, true), wb);
                        lemma_walk_step(wb, id as nat, kids@.len());
                        assert forall|j: int| 0 <= j < kids@.len() implies #[trigger] kids@[j] < id by {
                            assert(self.out.children@[first + j] == s0.out.children@[first + j]);
                        }
                    }
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            it.seq().len() == kids@.len(),
                            forall|j: int| 0 <= j < it.seq().len() ==> *(#[trigger] it.seq()[j]) < id,
                            id < nn,
                            wb >= 3,
                            forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).0 < nn,
                            walk_measure(stack@, wb) + (kids@.len() - it.index()) * pow(wb as int, id as nat)
                                <= m + 1 + kids@.len() * pow(wb as int, id as nat),
                    ))]
                    for &c in kids.iter().rev() {
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost st1 = stack@; }
                        stack.push((c, false));
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_walk_push(st1, (c, false), wb);
                            lemma_walk_child(wb, c, id as nat, (kids@.len() - it.index() - 1) as nat);
                        }
                    }
                }
                (IrKind::Repeat { body, .. }, false) => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st0 = stack@; }
                    stack.push((id, true));
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st1 = stack@; }
                    stack.push((body, false));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(st0, (id, true), wb);
                        lemma_walk_push(st1, (body, false), wb);
                        lemma_walk_step(wb, id as nat, 1);
                        lemma_walk_child(wb, body, id as nat, 0);
                    }
                }
                (IrKind::Concat { len, .. }, true) => {
                    let base = res
                        .len()
                        .checked_sub(len as usize)
                        .ok_or_else(|| self.product_error())?;
                    let kids = res.split_off(base);
                    let mut acc = vec![Vec::new()];
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            it.seq() == kids@.as_ref(),
                            forall|k: int| 0 <= k < kids@.len() ==> paths_ok((#[trigger] kids@[k])@, nn),
                            s0.wf(),
                            self.wf(),
                            self.charged(&s0),
                            nn == s0.out.nodes@.len(),
                            paths_ok(acc@, nn),
                    ))]
                    for k in &kids {
                        acc = self.cartesian(acc, k)?;
                    }
                    res.push(acc);
                }
                (IrKind::Alt { len, .. }, true) => {
                    let base = res
                        .len()
                        .checked_sub(len as usize)
                        .ok_or_else(|| self.product_error())?;
                    let kids = res.split_off(base);
                    // Verus (P3b): a loop of `append`, where it was
                    // `kids.into_iter().flatten().collect()`, which this
                    // Verus's vstd does not specify.
                    let mut all = Vec::new();
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            forall|k: int| 0 <= k < it.seq().len() ==> paths_ok((#[trigger] it.seq()[k])@, nn),
                            paths_ok(all@, nn),
                    ))]
                    for mut k in kids {
                        all.append(&mut k);
                    }
                    res.push(all);
                }
                (IrKind::Repeat { min, max, .. }, true) => {
                    let b = res.pop().ok_or_else(|| self.product_error())?;
                    // A repetition that consumes has a finite maximum: the
                    // class check refused the group otherwise.
                    let Some(max) = max else {
                        return Err(self.product_error());
                    };
                    let mut total = Vec::new();
                    let mut pow = vec![Vec::new()];
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            s0.wf(),
                            self.wf(),
                            self.charged(&s0),
                            nn == s0.out.nodes@.len(),
                            paths_ok(b@, nn),
                            paths_ok(pow@, nn),
                            paths_ok(total@, nn),
                    ))]
                    for t in 0..=max {
                        if pow.is_empty() {
                            break;
                        }
                        if t == max {
                            // The last power is moved, not copied.
                            total.append(&mut pow);
                            break;
                        }
                        if t >= min {
                            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                                invariant
                                    it.seq() == pow@.as_ref(),
                                    s0.wf(),
                                    self.wf(),
                                    self.charged(&s0),
                            ))]
                            for p in &pow {
                                #[cfg(verus_keep_ghost)]
                                proof! { crate::trusted::axiom_vec_len(p); }
                                self.charge(1 + p.len() as u64)?;
                            }
                            // Verus (P3b): `extend_from_slice`, where it was
                            // `extend(pow.iter().cloned())`: the same clones,
                            // by a method this Verus's vstd specifies.
                            total.extend_from_slice(&pow);
                        }
                        pow = self.cartesian(pow, &b)?;
                    }
                    res.push(total);
                }
                _ => return Err(self.product_error()),
            }
        }
        res.pop().ok_or_else(|| self.product_error())
    }

    /// The output subtree at `root`, the body of carried group `g`, split
    /// by the string it matches: for each value, its id and the node that
    /// matches exactly it (the paths that spell it, each set narrowed).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            root < old(self).out.nodes@.len(),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& vals_ok(v@, final(self).out.nodes@.len())
            },
    ))]
    // (Clippy would have the counter be `enumerate()`, which is what the
    // verifier cannot take.)
    #[allow(clippy::explicit_counter_loop)]
    fn restrict(&mut self, root: u32, g: u32) -> Result<Vec<(u32, u32)>, Error> {
        // Keyed by case class where every backreference reading the group
        // is under `i`: each code point by its simple case folding.
        let canon = self.canonical.get(g as usize).copied().unwrap_or(false);
        let paths = self.paths(root)?;
        let mut by_value: BTreeMap<Vec<u32>, Vec<usize>> = BTreeMap::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *self;
            let ghost nn = self.out.nodes@.len();
        }
        // Verus (P3b): a counter beside the iterator, where it was
        // `enumerate()`, which this Verus's vstd does not specify.
        let mut i = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == paths@.as_ref(),
                i == it.index(),
                s1.wf(),
                self.wf(),
                self.charged(&s1),
        ))]
        for p in paths.iter() {
            // The code points of each set on the path.
            let mut sets: Vec<Vec<u32>> = Vec::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s1.wf(),
                    self.wf(),
                    self.charged(&s1),
            ))]
            for a in p {
                if let Atom::Set(first, len) = *a {
                    let r = self
                        .out
                        .ranges
                        .get(first as usize..(first as usize).saturating_add(len as usize))
                        .unwrap_or(&[])
                        .to_vec();
                    let mut cps = Vec::new();
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            s1.wf(),
                            self.wf(),
                            self.charged(&s1),
                    ))]
                    for (lo, hi) in r {
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                s1.wf(),
                                self.wf(),
                                self.charged(&s1),
                        ))]
                        for c in lo..=hi {
                            self.charge(1)?;
                            cps.push(c);
                        }
                    }
                    if canon {
                        // Verus (P3b): `iter_mut()`, which `&mut cps` calls:
                        // the one of the two this Verus's vstd specifies.
                        for c in cps.iter_mut() {
                            *c = unicode::simple_fold(*c);
                        }
                        self.charge(cps.len() as u64)?;
                        cps.sort_unstable();
                        cps.dedup();
                    }
                    sets.push(cps);
                }
            }
            // Every string, by an odometer over the sets.
            let mut digit = vec![0usize; sets.len()];
            // Verus (P3b): every string is charged, so the odometer stops
            // within `max_backref_work` of them; a digit is zero or within
            // its set, so that adding one to it cannot overflow.
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s1.wf(),
                    self.wf(),
                    self.charged(&s1),
                    digit@.len() == sets@.len(),
                    forall|j: int| 0 <= j < digit@.len() ==> (#[trigger] digit@[j]) == 0 || digit@[j]
                        < sets@[j]@.len(),
                decreases self.opts.max_backref_work - self.work,
            ))]
            loop {
                #[cfg(verus_keep_ghost)]
                proof! { crate::trusted::axiom_vec_len(&sets); }
                self.charge(1 + sets.len() as u64)?;
                // Verus (P3b): a loop, where it was `zip(&digit)
                // .filter_map(..).collect()`: `filter_map` is a provided
                // method of `Iterator`, which this Verus cannot specify.
                let mut s: Vec<u32> = Vec::new();
                for (set, &d) in sets.iter().zip(&digit) {
                    if let Some(&c) = set.get(d) {
                        s.push(c);
                    }
                }
                by_value.entry(s).or_default().push(i);
                let mut k = sets.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        digit@.len() == sets@.len(),
                        forall|j: int| 0 <= j < digit@.len() ==> (#[trigger] digit@[j]) == 0 || digit@[j]
                            < sets@[j]@.len(),
                    invariant_except_break
                        k <= sets@.len(),
                    decreases k,
                ))]
                loop {
                    if k == 0 {
                        break;
                    }
                    k -= 1;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost dg = digit@; }
                    if let (Some(d), Some(set)) = (digit.get_mut(k), sets.get(k)) {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(*d == dg[k as int]);
                            assert(set@.len() == set.len());
                        }
                        *d += 1;
                        if *d < set.len() {
                            k = usize::MAX;
                            break;
                        }
                        *d = 0;
                    }
                }
                if k != usize::MAX {
                    break;
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(paths@.len() == paths.len()); }
            i += 1;
        }
        // A zero-width atom's node is used where it first lands, and copied
        // for every other path or value that holds it.
        let mut placed: BTreeSet<u32> = BTreeSet::new();
        let mut out = Vec::with_capacity(by_value.len());
        let at = self.out.nodes.get(root as usize).copied();
        let (s, e) = at.map_or((0, 0), |n| (n.start, n.end));
        // Verus (P3b): the map's owning iterator by `into_entries` and
        // `next_entry`, where it was `for (v, ps) in by_value`: the same
        // two calls, which the proof takes by their contracts.
        let mut entries = into_entries(by_value);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s1.wf(),
                self.wf(),
                self.after(&s1),
                nn == s1.out.nodes@.len(),
                paths_ok(paths@, nn),
                vals_ok(out@, self.out.nodes@.len()),
            decreases entries_left(entries),
        ))]
        while let Some((v, ps)) = next_entry(&mut entries) {
            let mut alts = Vec::with_capacity(ps.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s1.wf(),
                    self.wf(),
                    self.after(&s1),
                    nn == s1.out.nodes@.len(),
                    paths_ok(paths@, nn),
                    ids_ok(alts@, self.out.nodes@.len()),
                    vals_ok(out@, self.out.nodes@.len()),
            ))]
            for pi in ps {
                let Some(p) = paths.get(pi) else {
                    return Err(self.product_error());
                };
                let mut kids = Vec::with_capacity(p.len());
                let mut k = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(qt =>
                    invariant
                        qt.seq() == p@.as_ref(),
                        atoms_ok(p@, nn),
                        k <= qt.index(),
                        s1.wf(),
                        self.wf(),
                        self.after(&s1),
                        nn == s1.out.nodes@.len(),
                        ids_ok(kids@, self.out.nodes@.len()),
                        ids_ok(alts@, self.out.nodes@.len()),
                        vals_ok(out@, self.out.nodes@.len()),
                ))]
                for a in p {
                    match *a {
                        Atom::Set(first, len) => {
                            let c = v.get(k).copied().ok_or_else(|| self.product_error())?;
                            #[cfg(verus_keep_ghost)]
                            proof! { assert(p@.len() == p.len()); }
                            k += 1;
                            let (first, len) = if canon {
                                // The set narrowed to the class of `c`.
                                let (cf, cl) = self.single(c, true)?;
                                let class = self.slot_ranges(cf, cl);
                                let set = self.slot_ranges(first, len);
                                #[cfg(verus_keep_ghost)]
                                proof! {
                                    crate::trusted::axiom_vec_len(&class);
                                    crate::trusted::axiom_vec_len(&set);
                                }
                                self.charge(1 + (class.len() + set.len()) as u64)?;
                                let both = CodePointSet::from_ranges(&set)
                                    .intersection(&CodePointSet::from_ranges(&class));
                                self.new_slot(both.ranges())?
                            } else {
                                self.single(c, false)?
                            };
                            kids.push(self.push(IrKind::Set { first, len }, s, e)?);
                        }
                        Atom::Zero(z) => {
                            let z = if placed.insert(z) { z } else { self.copy(z)? };
                            kids.push(z);
                        }
                    }
                }
                alts.push(self.concat(kids, s, e)?);
            }
            let node = self.alt(alts, s, e)?;
            let vals = self.values.entry(g).or_default();
            let id = if let Some(&id) = vals.ids.get(&v) {
                id
            } else {
                let id = u32::try_from(vals.list.len()).unwrap_or(u32::MAX);
                vals.ids.insert(v.clone(), id);
                vals.list.push(v);
                id
            };
            out.push((id, node));
        }
        Ok(out)
    }

    /// A new shared prefix: the nodes `seq` after prefix `parent`.
    // Verus (P3b): a prefix's depth is at most one more than its index, and
    // every prefix was charged after an earlier charge (`work >= 1`: the
    // spine is evaluated only after a reader was), so that there are fewer
    // prefixes than `max_backref_work` and the depth cannot overflow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).work >= 1,
            ids_ok(seq@, old(self).out.nodes@.len()),
        ensures
            r is Ok ==> final(self).wf() && final(self).kept(old(self)) && final(self).work > old(
                self,
            ).work,
    ))]
    fn fork(&mut self, parent: Option<u32>, seq: Vec<u32>) -> Result<u32, Error> {
        let depth = match parent {
            // Verus (P3b): a match, where it was `.map(|f| f.depth + 1)
            // .ok_or_else(..)?`: a closure's body is verified for every
            // argument, and cannot be given the fact that keeps this sum
            // from overflowing.
            Some(p) => match self.forks.get(p as usize) {
                Some(f) => f.depth + 1,
                None => return Err(self.product_error()),
            },
            None => 1,
        };
        let id = u32::try_from(self.forks.len()).map_err(|_| self.product_error())?;
        self.charge(1)?;
        self.forks.push(Fork {
            parent,
            depth,
            seq,
            used: false,
        });
        Ok(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn fork_depth(&self, f: Option<u32>) -> u32 {
        f.and_then(|f| self.forks.get(f as usize))
            .map_or(0, |f| f.depth)
    }

    /// Prefix `f`'s own nodes: themselves where they first land, copies
    /// after that.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& ids_ok(v@, final(self).out.nodes@.len())
                &&& final(self).work > old(self).work
            },
    ))]
    fn take_fork(&mut self, f: u32) -> Result<Vec<u32>, Error> {
        let err = self.product_error();
        let fork = self.forks.get_mut(f as usize).ok_or(err)?;
        let used = core::mem::replace(&mut fork.used, true);
        let seq = fork.seq.clone();
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_vec_len(&seq);
            assert(self.forks@.len() == old(self).forks@.len());
            assert forall|i: int| 0 <= i < self.forks@.len() implies fork_ok(
                #[trigger] self.forks@[i],
                i,
                self.out.nodes@.len(),
            ) by {
                assert(fork_ok(old(self).forks@[i], i, old(self).out.nodes@.len()));
            }
            assert(ids_ok(seq@, self.out.nodes@.len())) by {
                assert(fork_ok(old(self).forks@[f as int], f as int, old(self).out.nodes@.len()));
            }
        }
        self.charge(1 + seq.len() as u64)?;
        if used {
            self.copy_seq(&seq)
        } else {
            Ok(seq)
        }
    }

    /// Entry `e` with its prefix lifted one level: the prefix's nodes
    /// joined to its own, below the prefix's parent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ids_ok(e.seq@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(x) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& ids_ok(x.seq@, final(self).out.nodes@.len())
                &&& e.fork is Some ==> final(self).work > old(self).work
            },
    ))]
    fn lift(&mut self, e: Entry) -> Result<Entry, Error> {
        let Some(f) = e.fork else {
            return Ok(e);
        };
        let parent = self
            .forks
            .get(f as usize)
            .map(|x| x.parent)
            .ok_or_else(|| self.product_error())?;
        let mut seq = self.take_fork(f)?;
        // Verus (P3b): `extend_from_slice`, where it was `extend(e.seq)`,
        // which this Verus's vstd does not specify: the same copy.
        seq.extend_from_slice(&e.seq);
        Ok(Entry {
            fork: parent,
            seq,
            ctx: e.ctx,
        })
    }

    /// The prefixes on `f`'s chain, `f` first.
    // Verus (P3b): a prefix's parent comes before it (`Build::wf`), so the
    // chain ends.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.wf(),
    ))]
    fn chain(&self, mut f: Option<u32>) -> Vec<u32> {
        let mut out = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
            decreases (match f { Some(x) => x as int + 1, None => 0 }),
        ))]
        while let Some(x) = f {
            out.push(x);
            #[cfg(verus_keep_ghost)]
            proof! {
                if x < self.forks@.len() {
                    assert(fork_ok(self.forks@[x as int], x as int, self.out.nodes@.len()));
                }
            }
            // Verus (P3b): a match, where it was `.and_then(|p| p.parent)`:
            // the walk's end rests on the parent read, which a closure's
            // result does not carry here.
            f = match self.forks.get(x as usize) {
                Some(p) => p.parent,
                None => None,
            };
        }
        out
    }

    /// The entries of one context merged: those under one prefix joined in
    /// an alternation, and the deepest prefixes lifted, level by level,
    /// until one entry remains. With `users` (the entries under each prefix
    /// in the whole concatenation), a prefix is lifted only if every entry
    /// under it is one of these, since lifting builds its nodes here and a
    /// later use would copy them; at the concatenation's end (`users`
    /// `None`) every prefix is lifted, and one entry remains.
    // Verus (P3b): a round that does not return charges each of its two or
    // more entries, so the rounds end within `max_backref_work`. A count in
    // `here` is at most the work, each of its increments having been
    // charged first, so that it cannot overflow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            entries_ok(es@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& entries_ok(v@, final(self).out.nodes@.len())
            },
    ))]
    fn merge_one(
        &mut self,
        mut es: Vec<Entry>,
        start: u32,
        end: u32,
        users: Option<&BTreeMap<u32, usize>>,
    ) -> Result<Vec<Entry>, Error> {
        let mut here: BTreeMap<u32, usize> = BTreeMap::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = *self; }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_key_orders(); }
        if users.is_some() {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    self.charged(&s0),
                    vstd::laws_cmp::obeys_cmp::<u32>(),
                    forall|k: u32| #[trigger] here@.contains_key(k) ==> here@[k] <= self.work,
            ))]
            for e in &es {
                let chain = self.chain(e.fork);
                #[cfg(verus_keep_ghost)]
                proof! { crate::trusted::axiom_vec_len(&chain); }
                self.charge(1 + chain.len() as u64)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost cl = chain@.len(); }
                #[cfg_attr(verus_keep_ghost, verus_spec(jt =>
                    invariant
                        jt.seq().len() == cl,
                        self.wf(),
                        self.charged(&s0),
                        vstd::laws_cmp::obeys_cmp::<u32>(),
                        forall|k: u32| #[trigger] here@.contains_key(k) ==> here@[k] + cl + 1 <= self.work
                            + jt.index(),
                        cl + 1 <= self.work,
                ))]
                for f in chain {
                    *here.entry(f).or_default() += 1;
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s0 == *old(self),
                self.wf(),
                self.after(&s0),
                entries_ok(es@, self.out.nodes@.len()),
                vstd::laws_cmp::obeys_cmp::<Option<u32>>(),
                vstd::std_specs::btree::key_obeys_cmp_spec::<Option<u32>>(),
            decreases self.opts.max_backref_work - self.work,
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost w0 = self.work;
                let ghost n1 = self.out.nodes@.len();
            }
            // Join the entries under one prefix.
            let mut by: BTreeMap<Option<u32>, Vec<Vec<u32>>> = BTreeMap::new();
            let ctx = es.first().map_or(0, |e| e.ctx);
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    forall|i: int| 0 <= i < it.seq().len() ==> ids_ok((#[trigger] it.seq()[i]).seq@, n1),
                    vstd::laws_cmp::obeys_cmp::<Option<u32>>(),
                    seqs_map_ok(by@, n1),
            ))]
            for e in es {
                by.entry(e.fork).or_default().push(e.seq);
            }
            let mut joined = Vec::with_capacity(by.len());
            // Verus (P3b): the map's owning iterator by `into_entries` and
            // `next_entry`, where it was `for (fork, mut seqs) in by`.
            let mut groups = into_entries(by);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    self.after(&s0),
                    n1 <= self.out.nodes@.len(),
                    self.work == w0,
                    vstd::std_specs::btree::key_obeys_cmp_spec::<Option<u32>>(),
                    seqs_map_ok(entries_of(groups), n1),
                    entries_ok(joined@, self.out.nodes@.len()),
                decreases entries_left(groups),
            ))]
            while let Some((fork, mut seqs)) = next_entry(&mut groups) {
                let seq = if seqs.len() == 1 {
                    seqs.pop().unwrap_or_default()
                } else {
                    let mut alts = Vec::with_capacity(seqs.len());
                    #[cfg_attr(verus_keep_ghost, verus_spec(st =>
                        invariant
                            forall|i: int| 0 <= i < st.seq().len() ==> ids_ok((#[trigger] st.seq()[i])@, n1),
                            self.wf(),
                            self.after(&s0),
                            n1 <= self.out.nodes@.len(),
                            self.work == w0,
                            ids_ok(alts@, self.out.nodes@.len()),
                            entries_ok(joined@, self.out.nodes@.len()),
                    ))]
                    for s in seqs {
                        alts.push(self.concat(s, start, end)?);
                    }
                    vec![self.alt(alts, start, end)?]
                };
                joined.push(Entry { fork, seq, ctx });
            }
            if joined.len() <= 1 {
                return Ok(joined);
            }
            // Lift the deepest prefixes one level, where allowed.
            // Verus (P3b): a loop, where it was `.iter().map(|e|
            // self.fork_depth(e.fork)).max().unwrap_or(0)`: `max` is a
            // provided method of `Iterator`, which this Verus cannot
            // specify.
            let mut deepest = 0;
            for e in joined.iter() {
                deepest = deepest.max(self.fork_depth(e.fork));
            }
            let mut lifted = false;
            es = Vec::with_capacity(joined.len());
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost jl = joined@.len();
                let ghost n2 = self.out.nodes@.len();
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(jt =>
                invariant
                    jt.seq().len() == jl,
                    forall|i: int| 0 <= i < jt.seq().len() ==> ids_ok((#[trigger] jt.seq()[i]).seq@, n2),
                    self.wf(),
                    self.after(&s0),
                    n2 <= self.out.nodes@.len(),
                    entries_ok(es@, self.out.nodes@.len()),
                    self.work >= w0 + jt.index(),
            ))]
            for e in joined {
                self.charge(1)?;
                let free = match (users, e.fork) {
                    (_, None) => false,
                    (None, Some(_)) => true,
                    (Some(u), Some(f)) => u.get(&f) == here.get(&f),
                };
                if free && self.fork_depth(e.fork) == deepest {
                    lifted = true;
                    es.push(self.lift(e)?);
                } else {
                    es.push(e);
                }
            }
            if !lifted {
                return Ok(es);
            }
        }
    }

    /// Merges the entries that end in the same context; `last` at the end
    /// of a concatenation, where each context keeps one entry.
    // Verus (P3b): before the end of a concatenation every entry is
    // charged, and no entries give none: what `eval`'s termination needs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            entries_ok(entries@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& entries_ok(v@, final(self).out.nodes@.len())
                &&& entries@.len() == 0 ==> v@.len() == 0
                &&& !last && entries@.len() > 0 ==> final(self).work > old(self).work
            },
    ))]
    fn merge(
        &mut self,
        entries: Vec<Entry>,
        start: u32,
        end: u32,
        last: bool,
    ) -> Result<Vec<Entry>, Error> {
        let mut users: BTreeMap<u32, usize> = BTreeMap::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *self;
            let ghost ne = entries@.len();
        }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_key_orders(); }
        if !last {
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    it.seq().len() == ne,
                    self.wf(),
                    self.charged(&s0),
                    vstd::laws_cmp::obeys_cmp::<u32>(),
                    forall|k: u32| #[trigger] users@.contains_key(k) ==> users@[k] <= self.work,
                    it.index() > 0 ==> self.work > s0.work,
            ))]
            for e in &entries {
                let chain = self.chain(e.fork);
                #[cfg(verus_keep_ghost)]
                proof! { crate::trusted::axiom_vec_len(&chain); }
                self.charge(1 + chain.len() as u64)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost cl = chain@.len(); }
                #[cfg_attr(verus_keep_ghost, verus_spec(jt =>
                    invariant
                        jt.seq().len() == cl,
                        self.wf(),
                        self.charged(&s0),
                        self.work > s0.work,
                        vstd::laws_cmp::obeys_cmp::<u32>(),
                        forall|k: u32| #[trigger] users@.contains_key(k) ==> users@[k] + cl + 1 <= self.work
                            + jt.index(),
                        cl + 1 <= self.work,
                ))]
                for f in chain {
                    *users.entry(f).or_default() += 1;
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *self;
            let ghost n1 = self.out.nodes@.len();
        }
        let mut by: BTreeMap<u32, Vec<Entry>> = BTreeMap::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == ne,
                forall|i: int| 0 <= i < it.seq().len() ==> ids_ok((#[trigger] it.seq()[i]).seq@, n1),
                vstd::laws_cmp::obeys_cmp::<u32>(),
                entries_map_ok(by@, n1),
                ne == 0 ==> by@ =~= Map::<u32, Vec<Entry>>::empty(),
        ))]
        for e in entries {
            by.entry(e.ctx).or_default().push(e);
        }
        let mut out = Vec::with_capacity(by.len());
        // Verus (P3b): the map's owning iterator by `into_entries` and
        // `next_entry`, where it was `for (_, es) in by`.
        let mut groups = into_entries(by);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.after(&s1),
                n1 <= self.out.nodes@.len(),
                vstd::std_specs::btree::key_obeys_cmp_spec::<u32>(),
                entries_map_ok(entries_of(groups), n1),
                entries_ok(out@, self.out.nodes@.len()),
                ne == 0 ==> entries_of(groups) =~= Map::<u32, Vec<Entry>>::empty() && out@.len() == 0,
            decreases entries_left(groups),
        ))]
        while let Some((_, es)) = next_entry(&mut groups) {
            let u = (!last).then_some(&users);
            // Verus (P3b): `append`, where it was `extend(..)` of the
            // vector, which this Verus's vstd does not specify: the same
            // move of its elements.
            let mut merged = self.merge_one(es, start, end, u)?;
            out.append(&mut merged);
        }
        Ok(out)
    }

    /// An entry's whole sequence as one node: its prefixes and its own.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            ids_ok(e.seq@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(x) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& x.0 < final(self).out.nodes@.len()
            },
    ))]
    fn finish_entry(&mut self, mut e: Entry, start: u32, end: u32) -> Result<(u32, u32), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.after(&s0),
                ids_ok(e.seq@, self.out.nodes@.len()),
            decreases self.opts.max_backref_work - self.work,
        ))]
        while e.fork.is_some() {
            self.charge(1)?;
            e = self.lift(e)?;
        }
        Ok((self.concat(e.seq, start, end)?, e.ctx))
    }

    /// Outputs merged by context, each one node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            outs_ok(outs@, old(self).out.nodes@.len()),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& outs_ok(v@, final(self).out.nodes@.len())
            },
    ))]
    fn merge_outputs(
        &mut self,
        outs: Vec<(u32, u32)>,
        start: u32,
        end: u32,
    ) -> Result<Vec<(u32, u32)>, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *self;
            let ghost n0 = self.out.nodes@.len();
        }
        // Verus (P3b): a loop, where it was `outs.into_iter().map(|(o,
        // ctx)| Entry { .. }).collect()`: the proof needs each entry's
        // node, which a closure's result does not carry here.
        let mut entries = Vec::with_capacity(outs.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                forall|i: int| 0 <= i < it.seq().len() ==> (#[trigger] it.seq()[i]).0 < n0,
                entries_ok(entries@, n0),
        ))]
        for (o, ctx) in outs {
            entries.push(Entry {
                fork: None,
                seq: vec![o],
                ctx,
            });
        }
        let merged = self.merge(entries, start, end, true)?;
        let mut out = Vec::with_capacity(merged.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost n1 = self.out.nodes@.len(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                forall|i: int| 0 <= i < it.seq().len() ==> ids_ok((#[trigger] it.seq()[i]).seq@, n1),
                self.wf(),
                self.after(&s0),
                n1 <= self.out.nodes@.len(),
                outs_ok(out@, self.out.nodes@.len()),
        ))]
        for e in merged {
            out.push(self.finish_entry(e, start, end)?);
        }
        Ok(out)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r ==> node < self.spine@.len() && self.spine@[node as int],
    ))]
    fn is_spine(&self, node: u32) -> bool {
        self.spine.get(node as usize).copied().unwrap_or(false)
    }

    /// The outputs (node, context) of input node `root` under the empty
    /// context: the spine evaluated, by an explicit stack of frames.
    // Verus (P3b): termination. A step either charges work, or takes
    // weight off the frames: a frame to evaluate weighs b^(node + 1), as in
    // the walks of the arena, and the frames it becomes weigh less, since
    // a node's children come before it (`Ir::wf`) and are fewer than b. So
    // the measure is the work left, then the frames' weight. A
    // concatenation's next child starts from the merged entries, any
    // number of them, which is why `merge` says that it charged them.
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(400))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r matches Ok(v) ==> {
                &&& final(self).wf()
                &&& final(self).after(old(self))
                &&& outs_ok(v@, final(self).out.nodes@.len())
            },
    ))]
    fn eval(&mut self, root: u32) -> Result<Vec<(u32, u32)>, Error> {
        let mut frames = vec![Frame::Eval { node: root, ctx: 0 }];
        let mut results: Vec<Vec<(u32, u32)>> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *self;
            let ghost b: nat = 2 * self.ir.children@.len() + 4;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.after(&s0),
                b == 2 * self.ir.children@.len() + 4,
                frames_ok(frames@, self.out.nodes@.len(), self.work),
                results_ok(results@, self.out.nodes@.len()),
            decreases self.opts.max_backref_work - self.work, frames_weight(frames@, b, self.ir.nodes@),
        ))]
        while let Some(f) = frames.pop() {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost fr0 = frames@;
                let ghost rs0 = results@;
                let ghost n0 = self.out.nodes@.len();
                let ghost w0 = self.work;
                let ghost m0 = frames_weight(frames@, b, self.ir.nodes@);
                let ghost nodes = self.ir.nodes@;
            }
            match f {
                Frame::Eval { node, ctx } => {
                    if !self.is_spine(node) {
                        let n = self.subst(node, ctx)?;
                        let p = self.project(ctx, node)?;
                        results.push(vec![(n, p)]);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                            lemma_results_grow(rs0, n0, self.out.nodes@.len());
                        }
                        continue;
                    }
                    let kind = self.node(node)?.kind;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(ir_kind_below(nodes[node as int].kind, node as int, self.ir.children@));
                        lemma_w_pos(b, node, 0, 0);
                    }
                    match kind {
                        IrKind::Concat { .. } => {
                            frames.push(Frame::Concat {
                                node,
                                idx: 0,
                                todo: vec![Entry {
                                    fork: None,
                                    seq: Vec::new(),
                                    ctx,
                                }],
                                done: Vec::new(),
                                waiting: None,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_push(fr0, frames@.last(), b, nodes);
                                lemma_w_eval_concat(b, node, kids_of(nodes, node));
                            }
                        }
                        IrKind::Alt { .. } => {
                            frames.push(Frame::Alt {
                                node,
                                idx: 0,
                                ctx,
                                acc: Vec::new(),
                                waiting: false,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_push(fr0, frames@.last(), b, nodes);
                                lemma_w_eval_alt(b, node, kids_of(nodes, node));
                            }
                        }
                        IrKind::Group { index, body } => {
                            let carried =
                                self.last_reader.get(index as usize).is_some_and(|&x| x > 0);
                            frames.push(Frame::Group {
                                node,
                                index,
                                carried,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof_decl! { let ghost fr1 = frames@; }
                            frames.push(Frame::Eval { node: body, ctx });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_push(fr0, fr1.last(), b, nodes);
                                lemma_frames_push(fr1, frames@.last(), b, nodes);
                                lemma_w_eval_body(b, body, node);
                            }
                        }
                        // `(x){0}` sets no group: the empty string.
                        IrKind::Repeat { max: Some(0), .. } => {
                            let n = self.node(node)?;
                            let e = self.push(IrKind::Empty, n.start, n.end)?;
                            let p = self.project(ctx, node)?;
                            results.push(vec![(e, p)]);
                        }
                        IrKind::Repeat {
                            min,
                            max: Some(1),
                            body,
                            ..
                        } => {
                            frames.push(Frame::Once {
                                node,
                                ctx,
                                optional: min == 0,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof_decl! { let ghost fr1 = frames@; }
                            frames.push(Frame::Eval { node: body, ctx });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_push(fr0, fr1.last(), b, nodes);
                                lemma_frames_push(fr1, frames@.last(), b, nodes);
                                lemma_w_eval_body(b, body, node);
                            }
                        }
                        // The spine holds only these: a carried group is in
                        // no lookaround and no quantifier but those above.
                        _ => return Err(self.product_error()),
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                        lemma_results_grow(rs0, n0, self.out.nodes@.len());
                    }
                }
                Frame::Concat {
                    node,
                    idx,
                    mut todo,
                    mut done,
                    waiting,
                } => {
                    let n = self.node(node)?;
                    let IrKind::Concat { first, len } = n.kind else {
                        return Err(self.product_error());
                    };
                    let child = self
                        .ir
                        .list(first, len)
                        .get(idx as usize)
                        .copied()
                        .ok_or_else(|| self.product_error())?;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost t0 = todo@.len();
                        let ghost left = left_of(nodes, node, idx);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(ir_kind_below(nodes[node as int].kind, node as int, self.ir.children@));
                        assert(child == self.ir.children@[first + idx]);
                        assert(child < node && idx < len);
                        lemma_w_pos(b, node, left, t0);
                    }
                    if let Some(e) = waiting {
                        let mut outs = results.pop().ok_or_else(|| self.product_error())?;
                        if outs.len() == 1 {
                            // One context on: the entry goes on as it is.
                            if let Some((o, cy)) = outs.pop() {
                                let mut seq = e.seq;
                                seq.push(o);
                                done.push(Entry {
                                    fork: e.fork,
                                    seq,
                                    ctx: cy,
                                });
                            }
                        } else if !outs.is_empty() {
                            // Several: what the entry holds becomes a prefix
                            // they share, built once.
                            let f = self.fork(e.fork, e.seq)?;
                            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                                invariant
                                    forall|i: int| 0 <= i < it.seq().len() ==> (#[trigger] it.seq()[i]).0 < n0,
                                    entries_ok(done@, n0),
                            ))]
                            for (o, cy) in outs {
                                done.push(Entry {
                                    fork: Some(f),
                                    seq: vec![o],
                                    ctx: cy,
                                });
                            }
                        }
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost rs1 = results@; }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(self.out.nodes@.len() == n0);
                        assert(results_ok(rs1, n0));
                    }
                    if let Some(e) = todo.pop() {
                        if self.is_spine(child) {
                            let cx = e.ctx;
                            frames.push(Frame::Concat {
                                node,
                                idx,
                                todo,
                                done,
                                waiting: Some(e),
                            });
                            #[cfg(verus_keep_ghost)]
                            proof_decl! { let ghost fr1 = frames@; }
                            frames.push(Frame::Eval {
                                node: child,
                                ctx: cx,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_push(fr0, fr1.last(), b, nodes);
                                lemma_frames_push(fr1, frames@.last(), b, nodes);
                                lemma_w_concat_step(b, node, child, left, t0);
                                lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                            }
                        } else {
                            let o = self.subst(child, e.ctx)?;
                            let cy = self.project(e.ctx, child)?;
                            let mut seq = e.seq;
                            seq.push(o);
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_entries_grow(done@, n0, self.out.nodes@.len());
                                lemma_entries_grow(todo@, n0, self.out.nodes@.len());
                            }
                            done.push(Entry {
                                fork: e.fork,
                                seq,
                                ctx: cy,
                            });
                            frames.push(Frame::Concat {
                                node,
                                idx,
                                todo,
                                done,
                                waiting: None,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                                lemma_results_grow(rs1, n0, self.out.nodes@.len());
                            }
                        }
                        continue;
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost dl = done@.len(); }
                    let merged = self.merge(done, n.start, n.end, idx + 1 == len)?;
                    if idx + 1 < len {
                        frames.push(Frame::Concat {
                            node,
                            idx: idx + 1,
                            todo: merged,
                            done: Vec::new(),
                            waiting: None,
                        });
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_frames_push(fr0, frames@.last(), b, nodes);
                            lemma_w_concat_next(b, node, left);
                            assert(dl == 0 ==> merged@.len() == 0);
                            assert(dl > 0 ==> self.work > w0);
                        }
                    } else {
                        let mut outs = Vec::with_capacity(merged.len());
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost n1 = self.out.nodes@.len(); }
                        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                            invariant
                                forall|i: int| 0 <= i < it.seq().len() ==> ids_ok((#[trigger] it.seq()[i]).seq@, n1),
                                self.wf(),
                                self.after(&s0),
                                w0 <= self.work,
                                n1 <= self.out.nodes@.len(),
                                outs_ok(outs@, self.out.nodes@.len()),
                        ))]
                        for e in merged {
                            let (o, c) = self.finish_entry(e, n.start, n.end)?;
                            outs.push((o, self.project(c, node)?));
                        }
                        results.push(self.merge_outputs(outs, n.start, n.end)?);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                        lemma_results_grow(rs1, n0, self.out.nodes@.len());
                    }
                }
                Frame::Alt {
                    node,
                    idx,
                    ctx,
                    mut acc,
                    waiting,
                } => {
                    let n = self.node(node)?;
                    let IrKind::Alt { first, len } = n.kind else {
                        return Err(self.product_error());
                    };
                    if waiting {
                        // Verus (P3b): `append`, where it was `extend(..)`
                        // of the vector popped: the same move.
                        let mut outs = results.pop().ok_or_else(|| self.product_error())?;
                        acc.append(&mut outs);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost rs1 = results@;
                        let ghost left = left_of(nodes, node, idx);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(results_ok(rs1, n0));
                        assert(outs_ok(acc@, n0));
                        lemma_w_pos(b, node, left, 0);
                    }
                    if idx < len {
                        let child = self
                            .ir
                            .list(first, len)
                            .get(idx as usize)
                            .copied()
                            .ok_or_else(|| self.product_error())?;
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(ir_kind_below(nodes[node as int].kind, node as int, self.ir.children@));
                            assert(child == self.ir.children@[first + idx]);
                        }
                        if self.is_spine(child) {
                            frames.push(Frame::Alt {
                                node,
                                idx: idx + 1,
                                ctx,
                                acc,
                                waiting: true,
                            });
                            #[cfg(verus_keep_ghost)]
                            proof_decl! { let ghost fr1 = frames@; }
                            frames.push(Frame::Eval { node: child, ctx });
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_frames_push(fr0, fr1.last(), b, nodes);
                                lemma_frames_push(fr1, frames@.last(), b, nodes);
                                lemma_w_alt_step(b, node, child, left);
                            }
                        } else {
                            let o = self.subst(child, ctx)?;
                            #[cfg(verus_keep_ghost)]
                            proof! { lemma_outs_grow(acc@, n0, self.out.nodes@.len()); }
                            acc.push((o, self.project(ctx, child)?));
                            frames.push(Frame::Alt {
                                node,
                                idx: idx + 1,
                                ctx,
                                acc,
                                waiting: false,
                            });
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                            lemma_results_grow(rs1, n0, self.out.nodes@.len());
                        }
                        continue;
                    }
                    let mut outs = Vec::with_capacity(acc.len());
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            forall|i: int| 0 <= i < it.seq().len() ==> (#[trigger] it.seq()[i]).0 < n0,
                            self.wf(),
                            self.kept(&s0) || self.after(&s0),
                            self.after(&s0),
                            w0 <= self.work,
                            self.out.nodes@.len() == n0,
                            outs_ok(outs@, n0),
                    ))]
                    for (o, c) in acc {
                        outs.push((o, self.project(c, node)?));
                    }
                    results.push(self.merge_outputs(outs, n.start, n.end)?);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                        lemma_results_grow(rs1, n0, self.out.nodes@.len());
                    }
                }
                Frame::Once {
                    node,
                    ctx,
                    optional,
                } => {
                    let n = self.node(node)?;
                    let outs = results.pop().ok_or_else(|| self.product_error())?;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost rs1 = results@; }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        crate::trusted::axiom_vec_len(&outs);
                        assert(results_ok(rs1, n0));
                    }
                    let mut all = Vec::with_capacity(outs.len() + 1);
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            forall|i: int| 0 <= i < it.seq().len() ==> (#[trigger] it.seq()[i]).0 < n0,
                            self.wf(),
                            self.after(&s0),
                            w0 <= self.work,
                            self.out.nodes@.len() == n0,
                            outs_ok(all@, n0),
                    ))]
                    for (o, c) in outs {
                        all.push((o, self.project(c, node)?));
                    }
                    if optional {
                        let e = self.push(IrKind::Empty, n.start, n.end)?;
                        all.push((e, self.project(ctx, node)?));
                    }
                    results.push(self.merge_outputs(all, n.start, n.end)?);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                        lemma_results_grow(rs1, n0, self.out.nodes@.len());
                    }
                }
                Frame::Group {
                    node,
                    index,
                    carried,
                } => {
                    let n = self.node(node)?;
                    let outs = results.pop().ok_or_else(|| self.product_error())?;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost rs1 = results@; }
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(results_ok(rs1, n0)); }
                    let mut entries = Vec::new();
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            forall|i: int| 0 <= i < it.seq().len() ==> (#[trigger] it.seq()[i]).0 < n0,
                            self.wf(),
                            self.after(&s0),
                            w0 <= self.work,
                            n0 <= self.out.nodes@.len(),
                            outs_ok(entries@, self.out.nodes@.len()),
                    ))]
                    for (o, cy) in outs {
                        // Verus (P3b): an `else`, where it was a `continue`: this
                        // Verus's `for` loops support none.
                        if !carried {
                            entries.push((o, self.project(cy, node)?));
                        } else {
                            #[cfg_attr(verus_keep_ghost, verus_spec(jt =>
                                invariant
                                    forall|i: int| 0 <= i < jt.seq().len() ==> (#[trigger] jt.seq()[i]).1
                                        < self.out.nodes@.len(),
                                    self.wf(),
                                    self.after(&s0),
                                    w0 <= self.work,
                                    n0 <= self.out.nodes@.len(),
                                    outs_ok(entries@, self.out.nodes@.len()),
                            ))]
                            for (v, nv) in self.restrict(o, index)? {
                                let c = self.with(cy, index, v)?;
                                entries.push((nv, self.project(c, node)?));
                            }
                        }
                    }
                    results.push(self.merge_outputs(entries, n.start, n.end)?);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_frames_grow(fr0, n0, w0, self.out.nodes@.len(), self.work);
                        lemma_results_grow(rs1, n0, self.out.nodes@.len());
                    }
                }
            }
        }
        let outs = results.pop().ok_or_else(|| self.product_error())?;
        if !results.is_empty() {
            return Err(self.product_error());
        }
        Ok(outs)
    }

    /// The IR of the output reachable from `root`, in post-order with the
    /// root last, its sets and lookaround indices renumbered densely, its
    /// expanded size checked against the limit.
    // Verus (P3b): `self` by value with the count of nodes in a local, where
    // it was `mut self` and `self.built`: this Verus does not support a
    // `mut self` parameter, and nothing reads the field after. The walk
    // ends as `copy`'s does, by the arena's order; the output is `Ir::wf`
    // because each node is emitted after its children, whose new ids are
    // what the stack of results holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Ok(ir) ==> {
                &&& ir.wf()
                &&& ir.expanded_size <= self.opts.max_backref_product
                &&& ir.expanded_size <= self.opts.max_expanded_size
                &&& ir.nodes@.len() <= 2 * self.opts.max_backref_product
            },
    ))]
    #[allow(clippy::explicit_counter_loop)]
    fn finish(self, root: u32) -> Result<Ir, Error> {
        // The reachable nodes, children before parents: a node reached
        // twice (none should be) is emitted twice, so the result is a
        // tree whatever the arena holds.
        let mut order: Vec<u32> = Vec::new();
        let mut stack = vec![(root, false)];
        let mut looks: BTreeSet<u32> = BTreeSet::new();
        let mut built = self.built;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b: nat = self.out.children@.len() + 3;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                b == self.out.children@.len() + 3,
                built <= 2 * self.opts.max_backref_product,
                order@.len() <= built,
                ids_ok(order@, self.out.nodes@.len()),
            decreases walk_measure(stack@, b),
        ))]
        while let Some((id, done)) = stack.pop() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost m = walk_measure(stack@, b); }
            #[cfg(verus_keep_ghost)]
            proof! { lemma_walk_step(b, id as nat, 0); }
            let n = *self
                .out
                .nodes
                .get(id as usize)
                .ok_or_else(|| self.product_error())?;
            if done {
                order.push(id);
                built += 1;
                if built > 2 * u64::from(self.opts.max_backref_product) {
                    return Err(self.product_error());
                }
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost st0 = stack@; }
            stack.push((id, true));
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_walk_push(st0, (id, true), b);
                assert(ir_kind_below(self.out.nodes@[id as int].kind, id as int, self.out.children@));
            }
            match n.kind {
                IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost kl = len as nat; }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_step(b, id as nat, kl);
                        assert forall|j: int| 0 <= j < kl implies #[trigger] self.out.children@.subrange(
                            first as int,
                            first + len,
                        )[j] < id by {
                            assert(self.out.children@[first + j] < id);
                        }
                    }
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            it.seq().len() == kl,
                            forall|j: int| 0 <= j < it.seq().len() ==> *(#[trigger] it.seq()[j]) < id,
                            b >= 3,
                            walk_measure(stack@, b) + (kl - it.index()) * pow(b as int, id as nat) <= m + 1
                                + kl * pow(b as int, id as nat),
                    ))]
                    for &c in self.out_list(first, len).iter().rev() {
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost st1 = stack@; }
                        stack.push((c, false));
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_walk_push(st1, (c, false), b);
                            lemma_walk_child(b, c, id as nat, (kl - it.index() - 1) as nat);
                        }
                    }
                }
                IrKind::Repeat { body, .. } => {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st1 = stack@; }
                    stack.push((body, false));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(st1, (body, false), b);
                        lemma_walk_step(b, id as nat, 1);
                        lemma_walk_child(b, body, id as nat, 0);
                    }
                }
                IrKind::Look { index, body, .. } => {
                    looks.insert(index);
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost st1 = stack@; }
                    stack.push((body, false));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(st1, (body, false), b);
                        lemma_walk_step(b, id as nat, 1);
                        lemma_walk_child(b, body, id as nat, 0);
                    }
                }
                _ => {}
            }
        }
        // Verus (P3b): a loop of `insert`, where it was `looks.iter()
        // .enumerate().map(..).collect()`: `enumerate` is not specified by
        // this Verus's vstd.
        let mut look_index: BTreeMap<u32, u32> = BTreeMap::new();
        let mut i = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                i == it.index(),
        ))]
        for &x in looks.iter() {
            look_index.insert(x, u32::try_from(i).unwrap_or(u32::MAX));
            #[cfg(verus_keep_ghost)]
            proof! { assert(it.seq().len() <= usize::MAX) by { assert(looks@.len() == looks.len()); } }
            i += 1;
        }
        let mut ir = Ir {
            nodes: Vec::with_capacity(order.len()),
            children: Vec::new(),
            ranges: Vec::new(),
            ref_groups: Vec::new(),
            root: 0,
            group_count: 0,
            names: Vec::new(),
            expanded_size: 0,
            lookarounds: u32::try_from(looks.len()).map_err(|_| self.product_error())?,
            set_work: self.ir.set_work,
            class: PatternClass::Regular,
        };
        let mut slots: BTreeMap<(u32, u32), (u32, u32)> = BTreeMap::new();
        let mut sizes: Vec<u64> = Vec::with_capacity(order.len());
        // The new ids of the nodes emitted, as a stack of results.
        let mut res: Vec<u32> = Vec::new();
        // E' is capped by the smaller of the two limits on an expanded size:
        // the product's own and the one every pattern's E keeps to, each
        // reported as itself.
        let max = u64::from(
            self.opts
                .max_backref_product
                .min(self.opts.max_expanded_size),
        );
        let too_large = |b: &Self| {
            if b.opts.max_expanded_size < b.opts.max_backref_product {
                Error::new(
                    ErrorKind::ExpandedSizeTooLarge {
                        max: b.opts.max_expanded_size,
                    },
                    b.span.0 as usize..b.span.1 as usize,
                )
            } else {
                b.product_error()
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost ol = order@.len(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == ol,
                call_requires(too_large, (&self,)),
                forall|j: int| 0 <= j < it.seq().len() ==> (#[trigger] it.seq()[j]) < self.out.nodes@.len(),
                self.wf(),
                max <= self.opts.max_backref_product,
                max <= self.opts.max_expanded_size,
                ir_children_before(ir.nodes@, ir.children@),
                ids_ok(res@, ir.nodes@.len()),
                ir.nodes@.len() == it.index(),
                sizes@.len() == ir.nodes@.len(),
                forall|j: int| 0 <= j < sizes@.len() ==> (#[trigger] sizes@[j]) <= max,
        ))]
        for id in order {
            let n = self.out.nodes[id as usize];
            let of = |sizes: &[u64], c: u32| sizes.get(c as usize).copied().unwrap_or(0);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost nodes0 = ir.nodes@;
                let ghost kids0 = ir.children@;
            }
            let (kind, size) = match n.kind {
                IrKind::Concat { len, .. } | IrKind::Alt { len, .. } => {
                    let base = res
                        .len()
                        .checked_sub(len as usize)
                        .ok_or_else(|| self.product_error())?;
                    let kids = res.split_off(base);
                    let size = kids
                        .iter()
                        .fold(1u64, |t, &c| t.saturating_add(of(&sizes, c)));
                    let first =
                        u32::try_from(ir.children.len()).map_err(|_| self.product_error())?;
                    ir.children.extend_from_slice(&kids);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_children_grow(nodes0, kids0, ir.children@);
                        assert(crate::ast::list_below(first, len, nodes0.len() as int, ir.children@)) by {
                            assert forall|j: int| first <= j < first + len implies #[trigger] ir.children@[j]
                                < nodes0.len() by {
                                assert(ir.children@[j] == kids@[j - first]);
                            }
                        }
                    }
                    let kind = if matches!(n.kind, IrKind::Concat { .. }) {
                        IrKind::Concat { first, len }
                    } else {
                        IrKind::Alt { first, len }
                    };
                    (kind, size)
                }
                IrKind::Repeat {
                    min, max, greedy, ..
                } => {
                    let body = res.pop().ok_or_else(|| self.product_error())?;
                    let mult = match max {
                        Some(m) => m.max(1),
                        None => min.max(1),
                    };
                    let size = u64::from(mult)
                        .saturating_mul(of(&sizes, body))
                        .saturating_add(1);
                    (
                        IrKind::Repeat {
                            min,
                            max,
                            greedy,
                            body,
                        },
                        size,
                    )
                }
                IrKind::Look {
                    behind,
                    negative,
                    index,
                    ..
                } => {
                    let body = res.pop().ok_or_else(|| self.product_error())?;
                    let index = look_index
                        .get(&index)
                        .copied()
                        .ok_or_else(|| self.product_error())?;
                    (
                        IrKind::Look {
                            behind,
                            negative,
                            index,
                            body,
                        },
                        of(&sizes, body).saturating_add(1),
                    )
                }
                IrKind::Set { first, len } => {
                    let slot = if let Some(&s) = slots.get(&(first, len)) {
                        s
                    } else {
                        let r = self
                            .out
                            .ranges
                            .get(first as usize..(first as usize).saturating_add(len as usize))
                            .unwrap_or(&[]);
                        let f = u32::try_from(ir.ranges.len()).map_err(|_| self.product_error())?;
                        ir.ranges.extend_from_slice(r);
                        let s = (f, len);
                        slots.insert((first, len), s);
                        s
                    };
                    (
                        IrKind::Set {
                            first: slot.0,
                            len: slot.1,
                        },
                        1,
                    )
                }
                k @ (IrKind::Empty | IrKind::Assert(_)) => (k, 1),
                IrKind::Group { .. } | IrKind::Backref { .. } => return Err(self.product_error()),
            };
            if size > max {
                return Err(too_large(&self));
            }
            let new = u32::try_from(ir.nodes.len()).map_err(|_| self.product_error())?;
            ir.nodes.push(IrNode {
                kind,
                start: n.start,
                end: n.end,
            });
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_push_node(nodes0, ir.nodes@, ir.children@);
            }
            sizes.push(size);
            res.push(new);
        }
        // Verus (P3b): a match on the length, as `concat`.
        let root = match res.len() {
            1 => res[0],
            _ => return Err(self.product_error()),
        };
        ir.root = root;
        // Verus (P3b): a match, where it was `.and_then(|&e|
        // u32::try_from(e).ok()).ok_or_else(..)?`: the bound on E' rests
        // on the size read, which a closure's result does not carry here.
        ir.expanded_size = match sizes.get(root as usize) {
            Some(&e) => u32::try_from(e).map_err(|_| self.product_error())?,
            None => return Err(self.product_error()),
        };
        ir.class = if ir.lookarounds > 0 {
            PatternClass::Lookaround
        } else {
            PatternClass::Regular
        };
        ir.nodes.shrink_to_fit();
        ir.children.shrink_to_fit();
        ir.ranges.shrink_to_fit();
        Ok(ir)
    }
}

/// A map's owning iterator: `BTreeMap::into_iter`, named so that the proof
/// can take it by a contract.
// Verus (P3b): TRUSTED: the iterator is of the map's entries. This Verus
// accepts a specification of `<BTreeMap as IntoIterator>::into_iter` but
// its postconditions do not reach a call, so the loops over a map by value
// call these two instead of a `for` loop's own two calls.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body), verus_spec(it => ensures entries_of(it) == m@))]
#[inline]
fn into_entries<K, V>(m: BTreeMap<K, V>) -> btree_map::IntoIter<K, V> {
    m.into_iter()
}

/// The iterator's next entry: `Iterator::next`.
// Verus (P3b): TRUSTED: an entry is a key of the map with its value (said,
// as vstd's `BTreeMap::iter`, of a key type whose order obeys the laws),
// and the iterator of a map, which is finite, ends: `entries_left` counts
// what it has yet to yield.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body), verus_spec(r =>
    ensures
        entries_of(*final(it)) == entries_of(*old(it)),
        r is Some ==> entries_left(*final(it)) < entries_left(*old(it)),
        vstd::std_specs::btree::key_obeys_cmp_spec::<K>() ==> (r matches Some((k, v)) ==> entries_of(*old(it)).contains_key(k)
            && entries_of(*old(it))[k] == v),
))]
#[inline]
fn next_entry<K, V>(it: &mut btree_map::IntoIter<K, V>) -> Option<(K, V)> {
    it.next()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn work_error(opts: &Options, span: (u32, u32)) -> Error {
    Error::new(
        ErrorKind::BackrefWorkTooLarge {
            max: opts.max_backref_work,
        },
        span.0 as usize..span.1 as usize,
    )
}

/// An upper bound on the case classes (by simple case folding) a set's code
/// points fall into: its size, less each member whose folding is another
/// member (it shares that member's class). Exact for a set closed under
/// case folding, as every set under `i` is. Adds the folding entries
/// visited to `work`.
// Verus (P3b): the fold tables' accessors are taken by their contracts
// (they return); the charge of one more than a slice's length rests on
// `axiom_slice_len`. (P3b, the class check: the work only grows.)
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ranges_ordered(r@),
    ensures
        *final(work) >= *old(work),
))]
fn canonical_size(r: &[(u32, u32)], work: &mut u64) -> u64 {
    let (fold, deltas) = unicode::fold_tables();
    let holds = |c: u32| {
        let i = r.partition_point(|&(_, hi)| hi < c);
        r.get(i).is_some_and(|&(lo, _)| lo <= c)
    };
    let mut size = set_size(r);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            forall|c: u32| call_requires(holds, (c,)),
            *work >= *old(work),
    ))]
    for &(lo, hi) in r {
        let es = codec::entries(fold, lo, hi);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_slice_len(es);
            assert(es@.len() == es.len());
        }
        *work = work.saturating_add(1 + es.len() as u64);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                forall|c: u32| call_requires(holds, (c,)),
                *work >= *old(work),
        ))]
        for &e in es {
            if let Some(t) = codec::other(e, deltas, false) {
                if t != codec::key(e) && holds(t) {
                    size = size.saturating_sub(1);
                }
            }
        }
    }
    size
}

/// Marks node `c` of `v`, if it is one, when `mark` holds.
// Verus (P3b, classify): a function, where it was a closure of `languages`
// that took the vector as a parameter by `&mut`, which this Verus does not
// take; it takes the vector as a slice.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(v)@.len() == old(v)@.len(),
))]
fn mark_kid(c: u32, mark: bool, v: &mut [bool]) {
    if let Some(x) = v.get_mut(c as usize) {
        *x |= mark;
    }
}

/// The languages of every node of `ir`, bottom-up. A backreference reads
/// the groups `readable` lists for it, whose languages are known by then
/// (each is before it, once the class has refused a backreference in a
/// lookbehind that reads a group written after it), and is the empty
/// string if it lists none. A group of `canonical` (every backreference
/// that can read it is under `i`) is counted by the case classes of its
/// strings ([`Lang::count_c`]), which needs each of its sets' classes:
/// that work is charged to `work`, refused past `max_work`.
// Verus (P3b, classify): proven to return, without a panic or an overflow,
// a language for every node; the work only grows, and stays within
// `max_work` if it was. Every list, node and group it looks up is guarded
// or within the IR's shape (`Ir::wf`); a set's size and a repetition's
// count take what `Ir::ordered` states.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
        ir.ordered(),
    ensures
        r matches Some(v) ==> v@.len() == ir.nodes@.len(),
        *final(work) >= *old(work),
        *old(work) <= max_work && r is Some ==> *final(work) <= max_work,
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn languages(
    ir: &Ir,
    group_node: &[u32],
    readable: &BTreeMap<u32, Vec<u32>>,
    canonical: &[bool],
    work: &mut u64,
    max_work: u64,
) -> Option<Vec<Lang>> {
    let n = ir.nodes.len();
    // The nodes inside a canonical group, top-down (parents come after).
    let mut in_canon = vec![false; n];
    // Verus (P3b, classify): a loop counting down, where it was a `for`
    // over `(0..n).rev()`, which this Verus does not specify.
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            in_canon@.len() == n,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let (body, mark) = match ir.nodes[i].kind {
            IrKind::Group { index, body } => (
                Some(body),
                in_canon[i] || canonical.get(index as usize).copied().unwrap_or(false),
            ),
            _ => (None, in_canon[i]),
        };
        match ir.nodes[i].kind {
            IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        in_canon@.len() == n,
                ))]
                for &c in ir.list(first, len) {
                    mark_kid(c, mark, &mut in_canon);
                }
            }
            // A lookaround's body and a `{0}`'s add no strings: their sets
            // need no classes.
            IrKind::Repeat { max: Some(0), .. } | IrKind::Look { .. } => {}
            IrKind::Repeat { body, .. } => {
                mark_kid(body, mark, &mut in_canon);
            }
            _ => {}
        }
        if let Some(b) = body {
            mark_kid(b, mark, &mut in_canon);
        }
    }
    let mut classes: BTreeMap<(u32, u32), u64> = BTreeMap::new();
    let mut lang: Vec<Lang> = Vec::with_capacity(n);
    let zero = Lang {
        alive: true,
        consumes: false,
        infinite: false,
        count: 1,
        count_i: 1,
        count_c: 1,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost w0 = *work; }
    // Verus (P3b, classify): a loop over indices, where it was over
    // `ir.nodes.iter().enumerate()`, which this Verus does not specify.
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            lang@.len() == it.index(),
            in_canon@.len() == n,
            *work >= w0,
            w0 <= max_work ==> *work <= max_work,
    ))]
    #[allow(clippy::needless_range_loop)]
    for i in 0..n {
        let node = &ir.nodes[i];
        let get = |c: u32| lang.get(c as usize).copied().unwrap_or_default();
        let l = match node.kind {
            IrKind::Empty | IrKind::Assert(_) | IrKind::Look { .. } => zero,
            IrKind::Set { first, len } => {
                let r = ir.set(first, len);
                let size = set_size(r);
                let count_c = if in_canon[i] {
                    if let Some(&c) = classes.get(&(first, len)) {
                        c
                    } else {
                        let c = canonical_size(r, work);
                        if *work > max_work {
                            return None;
                        }
                        classes.insert((first, len), c);
                        c
                    }
                } else {
                    size
                };
                Lang {
                    alive: size > 0,
                    consumes: size > 0,
                    infinite: false,
                    count: size,
                    count_i: size.saturating_mul(MAX_FOLD_CLASS),
                    count_c,
                }
            }
            IrKind::Group { body, .. } => get(body),
            IrKind::Concat { first, len } => {
                let kids = ir.list(first, len);
                let alive = kids.iter().all(|&c| get(c).alive);
                let consumes = alive && kids.iter().any(|&c| get(c).consumes);
                let (count, count_i, count_c) = if consumes {
                    kids.iter().fold((1u64, 1u64, 1u64), |(a, b, d), &c| {
                        let k = get(c);
                        (
                            a.saturating_mul(k.count),
                            b.saturating_mul(k.count_i),
                            d.saturating_mul(k.count_c),
                        )
                    })
                } else {
                    (u64::from(alive), u64::from(alive), u64::from(alive))
                };
                Lang {
                    alive,
                    consumes,
                    infinite: alive && kids.iter().any(|&c| get(c).infinite),
                    count,
                    count_i,
                    count_c,
                }
            }
            IrKind::Alt { first, len } => {
                let mut l = Lang::default();
                // Verus (P3b, classify): the rest under `if`, where it
                // followed `continue`, which this Verus does not take in a
                // `for` loop (here and in `classify`).
                for &c in ir.list(first, len) {
                    let k = get(c);
                    if k.alive {
                        l.alive = true;
                        l.consumes |= k.consumes;
                        l.infinite |= k.infinite;
                        l.count = l.count.saturating_add(k.count);
                        l.count_i = l.count_i.saturating_add(k.count_i);
                        l.count_c = l.count_c.saturating_add(k.count_c);
                    }
                }
                if !l.consumes {
                    l.count = u64::from(l.alive);
                    l.count_i = l.count;
                    l.count_c = l.count;
                }
                l
            }
            IrKind::Repeat { min, max, body, .. } => {
                let b = get(body);
                let alive = min == 0 || b.alive;
                let consumes = b.alive && b.consumes && max != Some(0);
                let infinite =
                    b.alive && max != Some(0) && (b.infinite || (max.is_none() && b.consumes));
                #[cfg(verus_keep_ghost)]
                proof! { assert(crate::ir::ir_repeat_ordered(ir.nodes@[i as int].kind)); }
                let (count, count_i, count_c) = match (consumes, max) {
                    (false, _) => (u64::from(alive), u64::from(alive), u64::from(alive)),
                    (true, None) => (u64::MAX, u64::MAX, u64::MAX),
                    (true, Some(m)) => (
                        powers(b.count, min, m),
                        powers(b.count_i, min, m),
                        powers(b.count_c, min, m),
                    ),
                };
                Lang {
                    alive,
                    consumes,
                    infinite,
                    count,
                    count_i,
                    count_c,
                }
            }
            IrKind::Backref { ignore_case, .. } => {
                let mut l = zero;
                let i = u32::try_from(i).unwrap_or(NONE);
                let reads = readable.get(&i).map_or(&[][..], Vec::as_slice);
                for &g in reads {
                    if let Some(&gn) = group_node.get(g as usize).filter(|&&gn| gn < i) {
                        let k = get(gn);
                        let canon = canonical.get(g as usize).copied().unwrap_or(false);
                        l.consumes |= k.consumes;
                        l.infinite |= k.infinite;
                        l.count =
                            l.count
                                .saturating_add(if ignore_case { k.count_i } else { k.count });
                        l.count_i = l.count_i.saturating_add(k.count_i);
                        // One case class of what it matches per value of the
                        // group, as the group is keyed.
                        l.count_c =
                            l.count_c
                                .saturating_add(if canon { k.count_c } else { k.count });
                    }
                }
                l
            }
        };
        lang.push(l);
    }
    Some(lang)
}

/// What the class check hands the construction: the backreferences, the
/// groups each can read, the carried groups' last readers, the spine, the
/// groups counted by case classes, and the work charged so far.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Checked {
    first_span: (u32, u32),
    readers: Vec<u32>,
    readable: BTreeMap<u32, Vec<u32>>,
    last_reader: Vec<u32>,
    unset: u32,
    spine: Vec<bool>,
    canonical: Vec<bool>,
    work: u64,
}

/// Adds `w` to `work`, refused past `max_backref_work` with the work error
/// at `span`.
// Verus (P3b, classify): a function, where it was a closure of `classify`
// that captured `work` by `&mut`, which this Verus does not take.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        *final(work) >= *old(work),
        *final(work) >= w,
        r is Ok ==> *final(work) <= opts.max_backref_work,
))]
fn charge_work(work: &mut u64, w: u64, opts: &Options, span: (u32, u32)) -> Result<(), Error> {
    *work = work.saturating_add(w);
    if *work > u64::from(opts.max_backref_work) {
        return Err(work_error(opts, span));
    }
    Ok(())
}

/// The class check of `product`, whose comment gives its order: the
/// relation of each backreference to each group it names, then the three
/// passes over the backreferences that can read a group.
// Verus (P3b, classify): proven to return, without a panic or an overflow,
// on every IR with the shape `Ir::wf` states and the facts `Ir::ordered`
// does. Its postcondition is what the construction after it needs: the
// work is within `max_backref_work` (`charge_work` and `languages` are its
// only writers, and each refuses past the limit), and the spine is empty
// unless something was charged (a spine node comes from a group with a
// reader, and a backreference is charged before it is given a group to
// read). Every index is a node's, a group's or a list's, within its table
// by the invariants below: a parent is `NONE` or after its child
// (`parents_ok`), so the walks up the tree end; a node of depth above 0
// has a parent; a group's node is `NONE` or a node; and the groups a
// backreference can read each have a node (`reads_ok`). (Upkeep: the
// loops that call no closure are isolated, each a query of its own whose
// invariant states what its body reads from before it, where the whole
// function was one query; the loops nested in them, and the three that
// call `refuse` or `span_of`, stay in their enclosing query.)
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
        ir.ordered(),
    ensures
        r matches Ok(c) ==> {
            &&& c.work <= opts.max_backref_work
            &&& c.work >= 1 || forall|i: int| 0 <= i < c.spine@.len() ==> !c.spine@[i]
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn classify(ir: &Ir, opts: &Options, readers_mode: Readers) -> Result<Checked, Error> {
    #[cfg(verus_keep_ghost)]
    proof! { lemma_key_orders(); }
    let n = ir.nodes.len();
    // Parents, and depths (a parent's number is larger than its
    // children's, so one pass down from the root sets both).
    let mut parent = vec![NONE; n];
    // Verus (P3b, classify): a loop over indices, where it was over
    // `ir.nodes.iter().enumerate()`, which this Verus does not specify (here
    // and below).
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            parent@.len() == n,
            parents_ok(parent@),
            n == ir.nodes@.len(),
            ir.wf(),
    ))]
    for i in 0..n {
        let node = &ir.nodes[i];
        #[cfg(verus_keep_ghost)]
        proof! { assert(ir_kind_below(ir.nodes@[i as int].kind, i as int, ir.children@)); }
        let i = u32::try_from(i).unwrap_or(NONE);
        match node.kind {
            IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
                #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                    invariant
                        parent@.len() == n,
                        parents_ok(parent@),
                        forall|k: int| 0 <= k < it.seq().len() ==> parent_ok(*(#[trigger] it.seq()[k]) as int, i, n as int),
                ))]
                for &c in ir.list(first, len) {
                    if let Some(p) = parent.get_mut(c as usize) {
                        *p = i;
                    }
                }
            }
            IrKind::Repeat { body, .. }
            | IrKind::Look { body, .. }
            | IrKind::Group { body, .. } => {
                if let Some(p) = parent.get_mut(body as usize) {
                    *p = i;
                }
            }
            _ => {}
        }
    }
    // Depths; whether a node is inside a lookaround, or inside a quantifier
    // other than `?`, `{0,1}`, `{0}` and `{1}` (one iteration at most:
    // `(x)?` is `(?:(x)|)` for is-match, since an empty iteration ECMA-262
    // rejects leaves the group unset, read as the empty string as an empty
    // capture is, at the same position; `(x){1}` is `(x)`; `(x){0}` never
    // sets the group); and whether it is matched backwards, inside a
    // lookbehind whose nearest lookaround is one (§22.2.2: a lookbehind's
    // body is compiled with direction backward, a lookahead's forward).
    let mut depth = vec![0u32; n];
    let mut inside = vec![0u8; n];
    let mut backward = vec![false; n];
    // Verus (P3b, classify): a loop counting down, where it was a `for`
    // over `(0..n).rev()`, which this Verus does not specify.
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            depth@.len() == n,
            inside@.len() == n,
            backward@.len() == n,
            roots_ok(parent@, depth@),
            n == ir.nodes@.len(),
            parent@.len() == n,
            parents_ok(parent@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let p = parent[i];
        if p == NONE {
            continue;
        }
        let pk = ir.nodes[p as usize].kind;
        depth[i] = depth[p as usize].saturating_add(1);
        inside[i] = inside[p as usize]
            | match pk {
                IrKind::Repeat { max: Some(m), .. } if m <= 1 => 0,
                IrKind::Repeat { .. } => IN_REPEAT,
                IrKind::Look { .. } => IN_LOOK,
                _ => 0,
            };
        backward[i] = match pk {
            IrKind::Look { behind, .. } => behind,
            _ => backward[p as usize],
        };
    }
    // Each group's node, by index.
    let mut group_node = vec![NONE; ir.group_count as usize + 1];
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            group_node@.len() == ir.group_count + 1,
            group_nodes_ok(group_node@, n as int),
            n == ir.nodes@.len(),
    ))]
    for i in 0..n {
        if let IrKind::Group { index, .. } = ir.nodes[i].kind {
            if let Some(g) = group_node.get_mut(index as usize) {
                *g = u32::try_from(i).unwrap_or(NONE);
            }
        }
    }
    // The backreferences, in the pattern's order.
    // Verus (P3b, classify): a loop, where it was `(0..n).filter(..)
    // .filter_map(..).collect()`, which this Verus does not specify.
    let mut readers: Vec<u32> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ids_ok(readers@, n as nat),
            n == ir.nodes@.len(),
    ))]
    for i in 0..n {
        if matches!(ir.nodes[i].kind, IrKind::Backref { .. }) {
            if let Ok(x) = u32::try_from(i) {
                readers.push(x);
            }
        }
    }
    // Verus (P3b, classify): the key function's parameter and result types
    // written out, where it took `|&x|`, for its precondition: it is given
    // the slice's elements, each a node.
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost readers_before_sort = readers@; }
    readers.sort_by_key(
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                (*x as int) < ir.nodes@.len(),
        ))]
        |x: &u32| -> (u32, u32) { (ir.nodes[*x as usize].start, *x) },
    );
    #[cfg(verus_keep_ghost)]
    proof! { lemma_permuted_ids(readers_before_sort, readers@, n as nat); }
    // Verus (P3b, classify): the closures' parameter and result types
    // written out, for their preconditions: each is given a node.
    let span_of = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                (x as int) < ir.nodes@.len(),
        ))]
        |x: u32| -> (u32, u32) {
            let node = ir.nodes[x as usize];
            (node.start, node.end)
        }
    };
    let first_span = readers.first().map_or(
        (0, 0),
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                call_requires(span_of, (*x,)),
        ))]
        |x: &u32| -> (u32, u32) { span_of(*x) },
    );
    let refuse = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                call_requires(span_of, (x,)),
        ))]
        |x: u32, why: Backreference| -> Error {
            let (s, e) = span_of(x);
            Error::new(ErrorKind::Backreference(why), s as usize..e as usize)
        }
    };
    let mut work: u64 = 0;
    // Which groups each backreference can read a value of: those whose
    // lowest common node with it is a concatenation in which the group's
    // child is matched first (written first, or after if the
    // concatenation is matched backwards). Any other group is undefined
    // wherever the backreference is reached, on every path: it comes
    // later, it is still open (the backreference inside it), or it lies in
    // another alternative; a quantifier around both resets it at each
    // iteration (RepeatMatcher), so no earlier iteration's value is seen.
    let mut readable: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().unref() == readers@,
            reads_ok(readable@, group_node@, n as int),
            n == ir.nodes@.len(),
            ids_ok(readers@, n as nat),
            parent@.len() == n,
            depth@.len() == n,
            backward@.len() == n,
            parents_ok(parent@),
            roots_ok(parent@, depth@),
            group_node@.len() == ir.group_count + 1,
            group_nodes_ok(group_node@, n as int),
            readable@.dom().len() <= it.index(),
            readable@.dom().len() == 0 || work >= 1,
            work <= opts.max_backref_work,
    ))]
    for &x in &readers {
        let mut can = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof! { lemma_key_orders(); }
        // Verus (P3b, classify): the rest under `if let`, where it followed
        // a `let ... else { continue }` (here and below).
        if let IrKind::Backref {
            named, first, len, ..
        } = ir.nodes[x as usize].kind
        {
            charge_work(&mut work, 1, opts, first_span)?;
            // Verus (P3b, classify): the two lists by index, where it was a
            // `for` over the iterator `Ir::groups` returned.
            let (numbered, by_name) = ir.groups(named, first, len);
            #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    work >= 1,
                    work <= opts.max_backref_work,
                    forall|j: int| 0 <= j < can@.len() ==> readable_group(group_node@, n as int, #[trigger] can@[j]),
            ))]
            for k in 0..numbered.len() + by_name.len() {
                let g = if k < numbered.len() {
                    numbered[k]
                } else {
                    by_name[k - numbered.len()].1
                };
                charge_work(&mut work, 1, opts, first_span)?;
                // Verus (P3b, classify): the predicate's parameter and result
                // types written out, where it took `|&&gn|`, for its
                // postcondition: the node it lets through is not `NONE`.
                if let Some(&gn) = group_node.get(g as usize).filter(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                        ensures
                            r == (**gn != NONE),
                    ))]
                    |gn: &&u32| -> bool { **gn != NONE },
                ) {
                    charge_work(
                        &mut work,
                        1 + u64::from(depth[gn as usize]) + u64::from(depth[x as usize]),
                        opts,
                        first_span,
                    )?;
                    let (mut a, mut b) = (gn, x);
                    let (mut pa, mut pb) = (NONE, NONE);
                    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            (a as int) < n,
                        decreases u32::MAX - a,
                    ))]
                    while depth[a as usize] > depth[b as usize] {
                        pa = a;
                        a = parent[a as usize];
                    }
                    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            (b as int) < n,
                        decreases u32::MAX - b,
                    ))]
                    while depth[b as usize] > depth[a as usize] {
                        pb = b;
                        b = parent[b as usize];
                    }
                    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            a == NONE || (a as int) < n,
                            b == NONE || (b as int) < n,
                        decreases u32::MAX - a,
                    ))]
                    while a != b && a != NONE && b != NONE {
                        pa = a;
                        pb = b;
                        a = parent[a as usize];
                        b = parent[b as usize];
                    }
                    // `a` is the lowest common node; `pa` and `pb` its
                    // children on the group's side and the backreference's
                    // (none on the group's side if the backreference is
                    // inside the group).
                    let lca_concat = a != NONE
                        && a == b
                        && pa != NONE
                        && pb != NONE
                        && matches!(ir.nodes[a as usize].kind, IrKind::Concat { .. });
                    // In a concatenation the children are numbered in order.
                    // Only asked of a concatenation (`lca_concat`), which
                    // also keeps the index in range: `a` is `NONE` if the
                    // two have no common node.
                    let first_matched = lca_concat
                        && if backward[a as usize] {
                            pa > pb
                        } else {
                            pa < pb
                        };
                    // A negative lookaround between the group and that node
                    // leaves no capture behind (§22.2.2.4: the continuation
                    // runs with the captures from before the lookaround),
                    // and `{0}` never sets the group: either way it is never
                    // set where the backreference is. The group's own node
                    // and `pa` included.
                    let mut sealed = false;
                    if lca_concat && first_matched {
                        let mut up = gn;
                        #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                (up as int) < n,
                                work >= 1,
                                work <= opts.max_backref_work,
                            decreases u32::MAX - up,
                        ))]
                        loop {
                            charge_work(&mut work, 1, opts, first_span)?;
                            sealed |= matches!(
                                ir.nodes[up as usize].kind,
                                IrKind::Look { negative: true, .. }
                                    | IrKind::Repeat { max: Some(0), .. }
                            );
                            if up == pa {
                                break;
                            }
                            up = parent[up as usize];
                            if up == NONE {
                                break;
                            }
                        }
                    }
                    if lca_concat && first_matched && !sealed {
                        can.push(g);
                    }
                }
            }
            if !can.is_empty() {
                readable.insert(x, can);
            }
        }
    }
    // The class, on the pairs that can read, by its structure.
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().unref() == readers@,
    ))]
    for &x in &readers {
        if let Some(gs) = readable.get(&x) {
            if inside[x as usize] & IN_LOOK != 0 {
                return Err(refuse(x, Backreference::InLookaround));
            }
            for &g in gs {
                let gn = group_node[g as usize];
                if inside[gn as usize] & IN_LOOK != 0 {
                    return Err(refuse(x, Backreference::GroupInLookaround));
                }
                if inside[gn as usize] & IN_REPEAT != 0 {
                    return Err(refuse(x, Backreference::GroupInQuantifier));
                }
            }
        }
    }
    // The languages with each backreference reading what it can read:
    // finite (the class), then small (a limit).
    // The groups every backreference that can read them reads under `i`:
    // their values are their case classes, keyed and counted so, since
    // such a backreference compares Canonicalize of both sides
    // (§22.2.2.7.2): `^([a-z]{2})\1$` under `i` carries 676 values, not
    // the 2,916 strings of its closed sets.
    let mut under_i: Vec<Option<bool>> = vec![None; ir.group_count as usize + 1];
    // Verus (P3b, classify): `readable.iter()`, where it was `&readable`, the
    // same iterator: this Verus specifies `iter` (here and below).
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            forall|k: int| 0 <= k < it.seq().len() ==> readable@.contains_key(*(#[trigger] it.seq()[k]).0),
            under_i@.len() == ir.group_count + 1,
            n == ir.nodes@.len(),
            reads_ok(readable@, group_node@, n as int),
    ))]
    for (&x, gs) in readable.iter() {
        let ic = matches!(
            ir.nodes[x as usize].kind,
            IrKind::Backref {
                ignore_case: true,
                ..
            }
        );
        #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                under_i@.len() == ir.group_count + 1,
        ))]
        for &g in gs {
            if let Some(u) = under_i.get_mut(g as usize) {
                *u = Some(u.unwrap_or(true) && ic);
            }
        }
    }
    // Verus (P3b, classify): a loop, where it was `under_i.iter().map(..)
    // .collect()`, which this Verus does not specify.
    let mut canonical: Vec<bool> = Vec::with_capacity(under_i.len());
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            canonical@.len() == it.index(),
            it.seq().len() == under_i@.len(),
    ))]
    for &u in &under_i {
        canonical.push(u == Some(true));
    }
    // Finiteness first, from the languages counted by strings (no case
    // classes, so no work), so that the class's refusal does not wait on
    // the classes' count; then, only if some group is read only under
    // `i` (and every group is finite by then), the languages again with
    // those groups counted by case classes.
    let no_classes = vec![false; canonical.len()];
    let lang = languages(
        ir,
        &group_node,
        &readable,
        &no_classes,
        &mut work,
        u64::from(opts.max_backref_work),
    )
    .ok_or_else(|| work_error(opts, first_span))?;
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().unref() == readers@,
    ))]
    for &x in &readers {
        if let Some(gs) = readable.get(&x) {
            // Verus (P3b, classify): the closure's parameter and result
            // types written out, where it took `|&g|`, for its
            // precondition: each group it is given has a node (here and
            // below).
            if gs.iter().any(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    requires
                        readable_group(group_node@, n as int, *g),
                        lang@.len() == n,
                ))]
                |g: &u32| -> bool { lang[group_node[*g as usize] as usize].infinite },
            ) {
                return Err(refuse(x, Backreference::GroupNotFinite));
            }
        }
    }
    let lang = if canonical.iter().any(|&c| c) {
        languages(
            ir,
            &group_node,
            &readable,
            &canonical,
            &mut work,
            u64::from(opts.max_backref_work),
        )
        .ok_or_else(|| work_error(opts, first_span))?
    } else {
        lang
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().unref() == readers@,
    ))]
    for &x in &readers {
        if let Some(gs) = readable.get(&x) {
            let max = u64::from(opts.max_backref_values);
            if gs.iter().any(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    requires
                        readable_group(group_node@, n as int, *g),
                        lang@.len() == n,
                        canonical@.len() == group_node@.len(),
                ))]
                |g: &u32| -> bool {
                    let l = lang[group_node[*g as usize] as usize];
                    let c = if canonical[*g as usize] {
                        l.count_c
                    } else {
                        l.count
                    };
                    c > max
                },
            ) {
                let (s, e) = span_of(x);
                return Err(Error::new(
                    ErrorKind::TooManyBackrefValues {
                        max: opts.max_backref_values,
                    },
                    s as usize..e as usize,
                ));
            }
        }
    }
    drop(lang);
    if readers_mode != Readers::Read {
        readable.clear();
    }
    let mut last_reader = vec![0u32; ir.group_count as usize + 1];
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            last_reader@.len() == ir.group_count + 1,
            work >= 1 || it.seq().len() == 0,
            work >= 1 || forall|j: int| 0 <= j < last_reader@.len() ==> last_reader@[j] == 0,
    ))]
    for (&x, gs) in readable.iter() {
        #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                last_reader@.len() == ir.group_count + 1,
        ))]
        for &g in gs {
            if let Some(l) = last_reader.get_mut(g as usize) {
                *l = (*l).max(x);
            }
        }
    }
    let unset = u32::try_from(readers.len() - readable.len()).unwrap_or(u32::MAX);
    // The spine: the carried groups and every node above one.
    let mut spine = vec![false; n];
    // Verus (P3b, classify): by index, where it was over
    // `last_reader.iter().enumerate()`.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spine@.len() == n,
            work >= 1 || forall|j: int| 0 <= j < spine@.len() ==> !spine@[j],
            work >= 1 || forall|j: int| 0 <= j < last_reader@.len() ==> last_reader@[j] == 0,
    ))]
    #[allow(clippy::needless_range_loop)]
    for g in 0..last_reader.len() {
        let l = last_reader[g];
        if l > 0 {
            if let Some(&gn) = group_node.get(g) {
                if let Some(s) = spine.get_mut(gn as usize) {
                    *s = true;
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spine@.len() == n,
            work >= 1 || forall|j: int| 0 <= j < spine@.len() ==> !spine@[j],
            parent@.len() == n,
            parents_ok(parent@),
    ))]
    for i in 0..n {
        if spine[i] && parent[i] != NONE {
            spine[parent[i] as usize] = true;
        }
    }
    Ok(Checked {
        first_span,
        readers,
        readable,
        last_reader,
        unset,
        spine,
        canonical,
        work,
    })
}

/// The class check and the product of `ir`, a pattern with
/// backreferences: refused with the condition of the class it fails or the
/// limit it passes, or rewritten into a regular IR (with lookarounds if it
/// has some) that the matchers run.
///
/// **The order.** First the relation of each backreference to each group
/// it names (charged as work): which it can read. The class's conditions
/// apply to those pairs only (the maintainer, 2026-11-08): a backreference
/// that can read no group always matches the empty string, wherever it is
/// and whatever its groups are; a group behind a negative lookaround or a
/// `{0}`, seen from the backreference, is never set where it is read.
/// Then three passes over every backreference that can read a group, in
/// the pattern's order, each finished before the next begins: the
/// structure (the backreference inside a lookaround; a group it can read
/// inside a lookaround or inside a quantifier other than `?`, `{0,1}`,
/// `{0}` and `{1}`), then finiteness (with each backreference reading only
/// what it can read), then the values' limit (a group every reader reads
/// under `i` counted by case classes); then the product. So a class
/// refusal depends on no limit but the work of the relation, which comes
/// first, and a structural refusal comes before any finiteness one,
/// whatever their places in the pattern.
// Verus (P3b): proven to return, without a panic or an overflow, on every
// IR lowering gives (`Ir::wf`, `Ir::ordered`): the class check is
// `classify`, proven (P3b, the class check), and the construction after it
// rests on its postcondition; the output is `Ir::wf`, its expanded size
// within `max_backref_product` and `max_expanded_size`, and its nodes at
// most twice `max_backref_product`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ir.wf(),
        ir.ordered(),
    ensures
        r matches Ok(p) ==> {
            &&& p.ir.wf()
            &&& p.ir.expanded_size <= opts.max_backref_product
            &&& p.ir.expanded_size <= opts.max_expanded_size
            &&& p.ir.nodes@.len() <= 2 * opts.max_backref_product
        },
))]
pub(crate) fn product(ir: &Ir, opts: &Options, readers_mode: Readers) -> Result<Product, Error> {
    let Checked {
        first_span,
        readers,
        readable,
        last_reader,
        unset,
        spine,
        canonical,
        work,
    } = classify(ir, opts, readers_mode)?;
    let mut b = Build {
        ir,
        opts,
        span: first_span,
        readable,
        last_reader,
        spine,
        // Verus (P3b): the fields written out, where it was `Out::default()`:
        // the derived `default` carries no postcondition to this Verus.
        out: Out {
            nodes: Vec::new(),
            children: Vec::new(),
            ranges: Vec::new(),
            flags: Vec::new(),
            slots: BTreeMap::new(),
            singles: BTreeMap::new(),
        },
        values: BTreeMap::new(),
        ctxs: Ctxs::new(),
        forks: Vec::new(),
        work,
        built: 0,
        set_cost: ir.set_work,
        canonical,
    };
    let outs = b.eval(ir.root)?;
    let root_node = ir.nodes.get(ir.root as usize).copied();
    let (s, e) = root_node.map_or((0, 0), |r| (r.start, r.end));
    // Verus (P3b): a loop, where it was `outs.into_iter().map(|(o, _)|
    // o).collect()`: the proof needs each node, which a closure's result
    // does not carry here.
    let mut kids: Vec<u32> = Vec::with_capacity(outs.len());
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost n1 = b.out.nodes@.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            forall|i: int| 0 <= i < it.seq().len() ==> (#[trigger] it.seq()[i]).0 < n1,
            ids_ok(kids@, n1),
    ))]
    for (o, _) in outs {
        kids.push(o);
    }
    let root = b.alt(kids, s, e)?;
    let groups = u32::try_from(b.values.len()).unwrap_or(u32::MAX);
    // Verus (P3b): a loop, where it was `b.values.values().fold(0u32,
    // ..)`: `fold` is a provided method of this iterator, which this
    // Verus cannot specify.
    let mut values = 0u32;
    for v in b.values.values() {
        values = values.saturating_add(u32::try_from(v.list.len()).unwrap_or(u32::MAX));
    }
    let readers_count = u32::try_from(readers.len()).unwrap_or(u32::MAX);
    let product = b.finish(root)?;
    Ok(Product {
        ir: product,
        summary: Summary {
            readers: readers_count,
            unset,
            groups,
            values,
            expanded_size: ir.expanded_size,
        },
    })
}

// Verus only (P3b): the product's invariants and measures; erased by plain
// rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// Every id of `s` is below `n`: a node of an arena of `n` nodes.
spec fn ids_ok(s: Seq<u32>, n: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < n
}

/// Every node's parent is `NONE` or a node after it (the class check's
/// parents: children come before their parents).
spec fn parents_ok(parent: Seq<u32>) -> bool {
    forall|j: int| 0 <= j < parent.len() ==> parent_ok(j, #[trigger] parent[j], parent.len() as int)
}

spec fn parent_ok(j: int, p: u32, n: int) -> bool {
    p == NONE || (j < p && p < n)
}

/// A node with no parent has depth 0: one of depth above 0 has a parent.
spec fn roots_ok(parent: Seq<u32>, depth: Seq<u32>) -> bool {
    forall|j: int| 0 <= j < depth.len() && #[trigger] depth[j] != 0 ==> parent[j] != NONE
}

/// Every group's node is `NONE` or a node.
spec fn group_nodes_ok(gn: Seq<u32>, n: int) -> bool {
    forall|g: int| 0 <= g < gn.len() ==> (#[trigger] gn[g] == NONE || gn[g] < n)
}

/// A group a backreference can read: it has a node.
spec fn readable_group(gn: Seq<u32>, n: int, g: u32) -> bool {
    &&& (g as int) < gn.len()
    &&& (gn[g as int] as int) < n
}

/// Every backreference that can read a group is a node, and every group it
/// can read has one.
spec fn reads_ok(m: Map<u32, Vec<u32>>, gn: Seq<u32>, n: int) -> bool {
    forall|x: u32| #[trigger] m.contains_key(x) ==> {
        &&& (x as int) < n
        &&& forall|j: int| 0 <= j < m[x]@.len() ==> readable_group(gn, n, #[trigger] m[x]@[j])
    }
}

/// The same ids in another order are each below `n` still (the class
/// check's backreferences, sorted).
proof fn lemma_permuted_ids(a: Seq<u32>, b: Seq<u32>, n: nat)
    requires
        a.to_multiset() == b.to_multiset(),
        ids_ok(a, n),
    ensures
        ids_ok(b, n),
{
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] b[k] < n by {
        a.to_multiset_ensures();
        b.to_multiset_ensures();
        assert(b.contains(b[k]));
        assert(b.to_multiset().count(b[k]) > 0);
        assert(a.to_multiset().count(b[k]) > 0);
        assert(a.contains(b[k]));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == b[k];
        assert(a[j] < n);
    }
}

/// `a` is the beginning of `b`.
spec fn begins<T>(a: Seq<T>, b: Seq<T>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

/// Prefix `f`, the `i`th of an arena of `n` nodes: its parent comes before
/// it, its depth is at most its number plus one, and its nodes exist.
spec fn fork_ok(f: Fork, i: int, n: nat) -> bool {
    &&& f.parent matches Some(p) ==> p < i
    &&& f.depth <= i + 1
    &&& ids_ok(f.seq@, n)
}

impl Build<'_> {
    /// What the product keeps between any two steps: the input IR's shape;
    /// every output node's children before it; the nodes built within
    /// `max_backref_product` and the work within `max_backref_work`; every
    /// context charged its length when it was interned; every prefix
    /// charged, below its parent, and holding nodes that exist; and some
    /// work charged before the first prefix, if the spine holds a node.
    spec fn wf(&self) -> bool {
        &&& self.ir.wf()
        &&& ir_children_before(self.out.nodes@, self.out.children@)
        &&& self.out.nodes@.len() <= self.built <= self.opts.max_backref_product
        &&& self.work <= self.opts.max_backref_work
        &&& forall|i: int|
            0 <= i < self.ctxs.list@.len() ==> (#[trigger] self.ctxs.list@[i])@.len() <= u32::MAX
        &&& self.forks@.len() == 0 || self.forks@.len() < self.work
        &&& forall|i: int|
            0 <= i < self.forks@.len() ==> fork_ok(
                #[trigger] self.forks@[i],
                i,
                self.out.nodes@.len(),
            )
        &&& self.work >= 1 || forall|i: int| 0 <= i < self.spine@.len() ==> !self.spine@[i]
    }

    /// What every step keeps of the state `o` before it: the input and the
    /// limits, the output arena as it was with nodes added at its end, and
    /// the work no less.
    spec fn after(&self, o: &Self) -> bool {
        &&& self.ir == o.ir
        &&& self.opts == o.opts
        &&& self.spine == o.spine
        &&& begins(o.out.nodes@, self.out.nodes@)
        &&& begins(o.out.children@, self.out.children@)
        &&& o.work <= self.work
    }

    /// [`Build::after`] with the output arena's nodes as they were.
    spec fn kept(&self, o: &Self) -> bool {
        &&& self.after(o)
        &&& self.out.nodes@ == o.out.nodes@
        &&& self.out.children@ == o.out.children@
    }

    /// As `o` but for the work, which grew: what a charge does.
    spec fn charged(&self, o: &Self) -> bool {
        &&& *self == (Build { work: self.work, ..*o })
        &&& o.work <= self.work
    }
}

/// `ir_children_before` holds of a list of children that grew.
proof fn lemma_children_grow(nodes: Seq<IrNode>, c0: Seq<u32>, c1: Seq<u32>)
    requires
        ir_children_before(nodes, c0),
        begins(c0, c1),
    ensures
        ir_children_before(nodes, c1),
{
    assert forall|i: int| 0 <= i < nodes.len() implies ir_kind_below(
        #[trigger] nodes[i].kind,
        i,
        c1,
    ) by {
        assert(ir_kind_below(nodes[i].kind, i, c0));
    }
}

/// `ir_children_before` holds with a node added at the end whose children
/// come before it.
proof fn lemma_push_node(n0: Seq<IrNode>, n1: Seq<IrNode>, children: Seq<u32>)
    requires
        ir_children_before(n0, children),
        n1.len() == n0.len() + 1,
        begins(n0, n1),
        ir_kind_below(n1[n0.len() as int].kind, n0.len() as int, children),
    ensures
        ir_children_before(n1, children),
{
    assert forall|i: int| 0 <= i < n1.len() implies ir_kind_below(
        #[trigger] n1[i].kind,
        i,
        children,
    ) by {
        if i < n0.len() {
            assert(ir_kind_below(n0[i].kind, i, children));
        }
    }
}

/// What interning a context of `n` entries is charged, for `bits`
/// comparisons a lookup: within a `u64`, and at least `n`.
proof fn lemma_intern_charge(n: nat, bits: nat)
    requires
        n <= 0x1_0000_0000,
        bits <= 64,
    ensures
        n * bits <= 0x40_0000_0000,
        (2 * n) * bits <= 0x80_0000_0000,
        bits >= 1 ==> n <= (2 * n) * bits,
{
    assert(n * bits <= 0x40_0000_0000 && (2 * n) * bits <= 0x80_0000_0000) by (nonlinear_arith)
        requires
            n <= 0x1_0000_0000,
            bits <= 64,
    ;
    assert(bits >= 1 ==> n <= (2 * n) * bits) by (nonlinear_arith);
}

/// The map an owning iterator was made of, and how many entries it has yet
/// to yield (`into_entries`, `next_entry`).
uninterp spec fn entries_of<K, V>(it: btree_map::IntoIter<K, V>) -> Map<K, V>;

uninterp spec fn entries_left<K, V>(it: btree_map::IntoIter<K, V>) -> nat;

/// A group's values (an id and a node) whose nodes are below `n`.
spec fn vals_ok(v: Seq<(u32, u32)>, n: nat) -> bool {
    forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).1 < n
}

/// Outputs (a node and a context) whose nodes are below `n`.
spec fn outs_ok(v: Seq<(u32, u32)>, n: nat) -> bool {
    forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 < n
}

/// Entries whose own nodes are below `n`.
spec fn entries_ok(v: Seq<Entry>, n: nat) -> bool {
    forall|i: int| 0 <= i < v.len() ==> ids_ok((#[trigger] v[i]).seq@, n)
}

spec fn seqs_ok(v: Seq<Vec<u32>>, n: nat) -> bool {
    forall|i: int| 0 <= i < v.len() ==> ids_ok((#[trigger] v[i])@, n)
}

spec fn seqs_map_ok(m: Map<Option<u32>, Vec<Vec<u32>>>, n: nat) -> bool {
    forall|k: Option<u32>| #[trigger] m.contains_key(k) ==> seqs_ok(m[k]@, n)
}

spec fn entries_map_ok(m: Map<u32, Vec<Entry>>, n: nat) -> bool {
    forall|k: u32| #[trigger] m.contains_key(k) ==> entries_ok(m[k]@, n)
}

/// A frame's entries and outputs name nodes below `n`; an entry that waits
/// for a child's outputs was set aside after a charge.
spec fn frame_ok(f: Frame, n: nat, work: u64) -> bool {
    match f {
        Frame::Concat { todo, done, waiting, .. } => {
            &&& entries_ok(todo@, n)
            &&& entries_ok(done@, n)
            &&& waiting matches Some(e) ==> ids_ok(e.seq@, n) && work >= 1
        },
        Frame::Alt { acc, .. } => outs_ok(acc@, n),
        _ => true,
    }
}

spec fn frames_ok(s: Seq<Frame>, n: nat, work: u64) -> bool {
    forall|i: int| 0 <= i < s.len() ==> frame_ok(#[trigger] s[i], n, work)
}

spec fn results_ok(s: Seq<Vec<(u32, u32)>>, n: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> outs_ok((#[trigger] s[i])@, n)
}

proof fn lemma_outs_grow(v: Seq<(u32, u32)>, n: nat, n2: nat)
    requires
        outs_ok(v, n),
        n <= n2,
    ensures
        outs_ok(v, n2),
{
}

proof fn lemma_entries_grow(v: Seq<Entry>, n: nat, n2: nat)
    requires
        entries_ok(v, n),
        n <= n2,
    ensures
        entries_ok(v, n2),
{
    assert forall|i: int| 0 <= i < v.len() implies ids_ok((#[trigger] v[i]).seq@, n2) by {
        assert(ids_ok(v[i].seq@, n));
    }
}

proof fn lemma_frames_grow(s: Seq<Frame>, n: nat, w: u64, n2: nat, w2: u64)
    requires
        frames_ok(s, n, w),
        n <= n2,
        w <= w2,
    ensures
        frames_ok(s, n2, w2),
{
    assert forall|i: int| 0 <= i < s.len() implies frame_ok(#[trigger] s[i], n2, w2) by {
        assert(frame_ok(s[i], n, w));
        match s[i] {
            Frame::Concat { todo, done, waiting, .. } => {
                lemma_entries_grow(todo@, n, n2);
                lemma_entries_grow(done@, n, n2);
            },
            Frame::Alt { acc, .. } => {
                lemma_outs_grow(acc@, n, n2);
            },
            _ => {},
        }
    }
}

proof fn lemma_results_grow(s: Seq<Vec<(u32, u32)>>, n: nat, n2: nat)
    requires
        results_ok(s, n),
        n <= n2,
    ensures
        results_ok(s, n2),
{
    assert forall|i: int| 0 <= i < s.len() implies outs_ok((#[trigger] s[i])@, n2) by {
        lemma_outs_grow(s[i]@, n, n2);
    }
}

/// The number of children of input node `node`, a concatenation or an
/// alternation.
spec fn kids_of(nodes: Seq<IrNode>, node: u32) -> nat {
    if node < nodes.len() {
        match nodes[node as int].kind {
            IrKind::Concat { len, .. } => len as nat,
            IrKind::Alt { len, .. } => len as nat,
            _ => 0,
        }
    } else {
        0
    }
}

/// `eval`'s frames: one to evaluate weighs b^(node + 1); a concatenation's
/// its children left and b^node + 1 for each entry still to extend; an
/// alternation's b^node + 1 for each child left.
spec fn w_eval(b: nat, node: u32) -> nat {
    pow(b as int, (node + 1) as nat) as nat
}

spec fn w_concat(b: nat, node: u32, left: nat, t: nat) -> nat {
    (1 + left + t * (pow(b as int, node as nat) + 1)) as nat
}

spec fn w_alt(b: nat, node: u32, left: nat) -> nat {
    (1 + left * (pow(b as int, node as nat) + 1)) as nat
}

/// The children of `node` from `idx` on.
spec fn left_of(nodes: Seq<IrNode>, node: u32, idx: u32) -> nat {
    let len = kids_of(nodes, node);
    if idx <= len {
        (len - idx) as nat
    } else {
        0
    }
}

spec fn frame_weight(f: Frame, b: nat, nodes: Seq<IrNode>) -> nat {
    match f {
        Frame::Eval { node, .. } => w_eval(b, node),
        Frame::Concat { node, idx, todo, .. } => w_concat(b, node, left_of(nodes, node, idx), todo@.len()),
        Frame::Alt { node, idx, .. } => w_alt(b, node, left_of(nodes, node, idx)),
        _ => 1,
    }
}

spec fn frames_weight(s: Seq<Frame>, b: nat, nodes: Seq<IrNode>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        frames_weight(s.drop_last(), b, nodes) + frame_weight(s.last(), b, nodes)
    }
}

proof fn lemma_frames_push(s: Seq<Frame>, f: Frame, b: nat, nodes: Seq<IrNode>)
    ensures
        frames_weight(s.push(f), b, nodes) == frames_weight(s, b, nodes) + frame_weight(f, b, nodes),
{
    assert(s.push(f).drop_last() =~= s);
}

/// The weights as sums, each at least one.
proof fn lemma_w_pos(b: nat, node: u32, left: nat, t: nat)
    requires
        b >= 1,
    ensures
        pow(b as int, node as nat) >= 1,
        w_eval(b, node) == b * pow(b as int, node as nat),
        w_eval(b, node) >= 1,
        w_concat(b, node, left, t) == 1 + left + t * (pow(b as int, node as nat) + 1),
        w_concat(b, node, left, t) >= 1 + left,
        w_alt(b, node, left) == 1 + left * (pow(b as int, node as nat) + 1),
        w_alt(b, node, left) >= 1,
{
    let p = pow(b as int, node as nat);
    lemma_pow_positive(b as int, node as nat);
    reveal(pow);
    assert(pow(b as int, (node + 1) as nat) == b * p);
    assert(b * p >= 1) by (nonlinear_arith)
        requires
            b >= 1,
            p >= 1,
    ;
    assert(t * (p + 1) >= 0) by (nonlinear_arith)
        requires
            p >= 1,
    ;
    assert(left * (p + 1) >= 0) by (nonlinear_arith)
        requires
            p >= 1,
    ;
}

/// A concatenation's first frame, of one entry, weighs less than its node.
proof fn lemma_w_eval_concat(b: nat, node: u32, len: nat)
    requires
        len + 4 <= b,
    ensures
        w_concat(b, node, len, 1) < w_eval(b, node),
{
    let p = pow(b as int, node as nat);
    lemma_w_pos(b, node, len, 1);
    assert(1 + len + 1 * (p + 1) < b * p) by (nonlinear_arith)
        requires
            len + 4 <= b,
            p >= 1,
    ;
}

/// An alternation's first frame weighs less than its node.
proof fn lemma_w_eval_alt(b: nat, node: u32, len: nat)
    requires
        2 * len + 4 <= b,
    ensures
        w_alt(b, node, len) < w_eval(b, node),
{
    let p = pow(b as int, node as nat);
    lemma_w_pos(b, node, len, 0);
    assert(1 + len * (p + 1) < b * p) by (nonlinear_arith)
        requires
            2 * len + 4 <= b,
            p >= 1,
    ;
}

/// A child's frame weighs at most b^node, and with a marker less than the
/// node's.
proof fn lemma_w_eval_body(b: nat, body: u32, node: u32)
    requires
        b >= 3,
        body < node,
    ensures
        w_eval(b, body) <= pow(b as int, node as nat),
        1 + w_eval(b, body) < w_eval(b, node),
{
    let p = pow(b as int, node as nat);
    lemma_pow_increases(b, (body + 1) as nat, node as nat);
    lemma_pow_positive(b as int, (body + 1) as nat);
    lemma_w_pos(b, node, 0, 0);
    assert(1 + p < b * p) by (nonlinear_arith)
        requires
            b >= 3,
            p >= 1,
    ;
}

/// One entry fewer to extend, and its child's frame.
proof fn lemma_w_concat_step(b: nat, node: u32, child: u32, left: nat, t: nat)
    requires
        b >= 3,
        child < node,
        t >= 1,
    ensures
        w_concat(b, node, left, (t - 1) as nat) + w_eval(b, child) < w_concat(b, node, left, t),
{
    let p = pow(b as int, node as nat);
    lemma_w_eval_body(b, child, node);
    lemma_w_pos(b, node, left, t);
    lemma_w_pos(b, node, left, (t - 1) as nat);
    assert((t - 1) * (p + 1) + p < t * (p + 1)) by (nonlinear_arith)
        requires
            t >= 1,
    ;
}

/// A concatenation's next child, with no entry.
proof fn lemma_w_concat_next(b: nat, node: u32, left: nat)
    requires
        b >= 1,
        left >= 1,
    ensures
        w_concat(b, node, (left - 1) as nat, 0) < w_concat(b, node, left, 0),
{
    lemma_w_pos(b, node, left, 0);
    lemma_w_pos(b, node, (left - 1) as nat, 0);
}

/// One child fewer, and its frame.
proof fn lemma_w_alt_step(b: nat, node: u32, child: u32, left: nat)
    requires
        b >= 3,
        child < node,
        left >= 1,
    ensures
        w_alt(b, node, (left - 1) as nat) + w_eval(b, child) < w_alt(b, node, left),
{
    let p = pow(b as int, node as nat);
    lemma_w_eval_body(b, child, node);
    lemma_w_pos(b, node, left, 0);
    lemma_w_pos(b, node, (left - 1) as nat, 0);
    assert((left - 1) * (p + 1) + p < left * (p + 1)) by (nonlinear_arith)
        requires
            left >= 1,
    ;
}

/// The orders of the maps' keys obey the laws vstd's model of a map asks.
proof fn lemma_key_orders()
    ensures
        vstd::laws_cmp::obeys_cmp::<u32>(),
        vstd::laws_cmp::obeys_cmp::<Option<u32>>(),
        vstd::std_specs::btree::key_obeys_cmp_spec::<u32>(),
        vstd::std_specs::btree::key_obeys_cmp_spec::<Option<u32>>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    broadcast use vstd::std_specs::btree::group_btree_axioms;

}

/// A path's zero-width atoms name output nodes below `n`.
spec fn atoms_ok(p: Seq<Atom>, n: nat) -> bool {
    forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i] matches Atom::Zero(z) ==> z < n)
}

spec fn paths_ok(ps: Seq<Vec<Atom>>, n: nat) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> atoms_ok((#[trigger] ps[i])@, n)
}

impl crate::trusted::AtLeastOneByte for Atom {

}

/// A walk over an arena whose nodes come after their children: a node to
/// visit weighs b^(id + 1), a finished subtree's marker 1.
spec fn walk_weight(e: (u32, bool), b: nat) -> nat {
    if e.1 {
        1
    } else {
        pow(b as int, (e.0 + 1) as nat) as nat
    }
}

/// The walk's measure: the weights of its stack.
spec fn walk_measure(s: Seq<(u32, bool)>, b: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        walk_measure(s.drop_last(), b) + walk_weight(s.last(), b)
    }
}

/// Pushing adds the weight pushed.
proof fn lemma_walk_push(s: Seq<(u32, bool)>, e: (u32, bool), b: nat)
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
            k + 2 <= b,
    ;
}

/// A child, below `id`, weighs at most b^id; and the children loop's sum.
proof fn lemma_walk_child(b: nat, c: u32, id: nat, i: nat)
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

} // verus!

#[cfg(test)]
mod tests;
