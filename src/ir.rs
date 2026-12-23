//! The IR: what the matchers are built from (`ARCHITECTURE.md`, "IR").
//!
//! An arena like the AST's, in post-order (children before parents, the
//! root last), with what matching needs and nothing else:
//! - **character sets** as intervals of Unicode scalar values (a literal is
//!   a set of one; a lone surrogate escape, or a class range inside the
//!   surrogate block, is the empty set, which matches nothing), `.`, `\d`,
//!   `\s`, `\w` and classes resolved, negations applied within the scalar
//!   values. Each set is stored once: a counted repetition is one `Repeat`
//!   node over its body, never copies of it, so `(?:[a-z]){1000}` holds
//!   one set of one interval, and set nodes that are equal share one slot
//!   (below);
//! - concatenation, alternation, repetition with `min..=max`;
//! - assertions with the `m` flag resolved (`^` is the input start or a
//!   line start);
//! - lookarounds with their direction and polarity, numbered innermost
//!   first, in the order their passes run;
//! - capture groups with their indices, kept for the reference matcher and
//!   for backreferences, and backreferences resolved to the groups they read
//!   (a name may map to several groups, in different alternatives).
//!
//! Non-capturing and modifier groups do not survive: the modifiers are
//! applied while lowering. Under `i` (the flag or a modifier) every set is
//! closed under simple case folding (`unicode/mod.rs`), a negated class
//! complemented after its closure, since CharacterSetMatcher (§22.2.2.7.1)
//! compares Canonicalize of both sides; `\w`, `\W`, `\b` and `\B` read
//! WordCharacters, which under `i` holds U+017F and U+212A as well
//! (§22.2.2.9.3). So no matcher of sets or assertions needs to know about
//! `i`. A backreference does: BackreferenceMatcher (§22.2.2.7.2) compares
//! the captured text with Canonicalize under the flags in force at the
//! reference, not at the group, so `^(a)(?i:\1)$` matches `aA` and
//! `^(a)\1$` does not; the node carries that flag.
//!
//! **Sets are built once per pattern.** A set node is keyed by what the
//! source writes (the literal, escape or class items) and the flags that
//! bear on it, and by its intervals before closure: a repeat, or another
//! spelling of the same set, shares the first one's slot in
//! [`Ir::ranges`] and is neither rebuilt nor closed again; each
//! `\p{...}` value is decoded once. The work that remains (the intervals
//! decoded from the Unicode tables or copied from a property's set, and
//! the case-folding entries visited, [`Ir::set_work`]) is counted with the
//! sets' intervals against [`Options::max_set_ranges`], each set's
//! intervals counted at every node that holds it, shared or not, since the
//! later stages read a set once per node.
//!
//! Lowering computes the **expanded size E** (every node counted, empty
//! ones included, a repetition's body counted as many times as its largest
//! finite bound, or its minimum if unbounded, and at least once, through
//! every level of nesting), the number k of lookaround nodes and the number
//! of set intervals, and refuses a pattern over any of their limits. E is
//! checked as the nodes are made, by a running lower bound (the sizes of
//! the subtrees lowered so far whose parents are not built yet, each of
//! which the root's E includes at least once), so that a flat list over the
//! limit is refused before its parent is built. Counting every node
//! matters: CVE-2022-24713 was a size cap that let repetitions of empty
//! sub-expressions through. A set counts 1 towards E however many intervals
//! it has, which is why the intervals have a limit of their own
//! ([`Options::max_set_ranges`]). Like the parser, lowering is a loop over
//! an explicit stack.

// E2's matchers read the IR; until they exist, only the tests do.
#![cfg_attr(not(test), allow(dead_code))]

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use crate::ast::{self, Ast, ClassItem, NodeId, NodeKind, Perl, FLAG_I, FLAG_M, FLAG_S};
use crate::error::{Error, ErrorKind};
use crate::options::Options;
use crate::set::{self, CodePointSet};
use crate::unicode;

// Verus only (P1, P3b): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::ast::{kind_below, list_below, repeat_ordered};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A lowered pattern.
#[derive(Clone, Debug)]
// Verus (P3b): its derived `Clone` is not verified (this Verus does not
// support the `Clone` of its fields).
#[cfg_attr(verus_keep_ghost, verus_verify, verifier::external_derive(Clone))]
pub(crate) struct Ir {
    /// Every node, children before parents, the root last.
    pub(crate) nodes: Vec<IrNode>,
    /// The child lists of [`IrKind::Concat`] and [`IrKind::Alt`].
    pub(crate) children: Vec<u32>,
    /// The intervals of every [`IrKind::Set`]; set nodes built from the
    /// same source, or from the same intervals before closure, share a
    /// slot.
    pub(crate) ranges: Vec<(u32, u32)>,
    /// The groups of every numbered [`IrKind::Backref`], one entry each.
    pub(crate) ref_groups: Vec<u32>,
    /// The root node.
    pub(crate) root: u32,
    /// The number of capturing groups, numbered from 1.
    pub(crate) group_count: u32,
    /// The named groups: (name, group index), sorted by name, then index;
    /// a named [`IrKind::Backref`] reads its name's run of it.
    pub(crate) names: Vec<(String, u32)>,
    /// The expanded size E.
    pub(crate) expanded_size: u32,
    /// The number of lookaround nodes, k.
    pub(crate) lookarounds: u32,
    /// The work of building the sets, counted against
    /// [`Options::max_set_ranges`] with the intervals of every set node:
    /// the intervals decoded from the Unicode tables or copied from a
    /// `\p{...}` set into a class or node, and, under `i`, the intervals
    /// searched and the folding entries visited by each closure.
    pub(crate) set_work: u64,
    /// What the pattern needs of a matcher.
    pub(crate) class: PatternClass,
}

/// What a pattern needs of a matcher (`ARCHITECTURE.md`, "Analysis and the
/// plan": the classification).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum PatternClass {
    /// Sets, concatenation, alternation, repetition, assertions: a regular
    /// language, matched by an automaton.
    Regular,
    /// Lookarounds too, but no backreference: one pass per lookaround.
    Lookaround,
    /// At least one backreference: ECMA-262's path semantics decide the
    /// answer (`ARCHITECTURE.md`, "Backreferences"): checked against the
    /// bounded class and rewritten into its finite-memory product, a
    /// regular IR (`backref.rs`), before any matcher is built.
    Backreference,
}

/// A node of the IR with the span of the source it came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct IrNode {
    pub(crate) kind: IrKind,
    pub(crate) start: u32,
    pub(crate) end: u32,
}

/// What an IR node is. Lists are `(first, len)` into the [`Ir`]'s side
/// vectors; child references are indices of [`Ir::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum IrKind {
    /// Matches the empty string.
    Empty,
    /// One code point of the set `ranges[first..first + len]` (sorted,
    /// disjoint, merged, no surrogates). An empty set matches nothing.
    Set { first: u32, len: u32 },
    /// The children in sequence (two or more).
    Concat { first: u32, len: u32 },
    /// Any one of the children (two or more), in priority order.
    Alt { first: u32, len: u32 },
    /// `body` from `min` to `max` times (`None`: unbounded); `greedy` is
    /// the source's, which only the reference matcher and backreferences
    /// can tell apart.
    Repeat {
        min: u32,
        max: Option<u32>,
        greedy: bool,
        body: u32,
    },
    /// A zero-width assertion.
    Assert(Assertion),
    /// A lookaround: `behind` for `(?<=` and `(?<!`, `negative` for `(?!`
    /// and `(?<!`; `index` numbers the lookarounds from 0, innermost first.
    Look {
        behind: bool,
        negative: bool,
        index: u32,
        body: u32,
    },
    /// Capture group `index` (from 1) around `body`.
    Group { index: u32, body: u32 },
    /// A backreference: for `\n` (`named` false), the one group
    /// `ref_groups[first]` (`len` is 1); for `\k<name>` (`named` true),
    /// every group of the name, `names[first..first + len]` (at most one of
    /// which can have participated), the run every reference to the name
    /// shares. [`Ir::groups`] reads either. `ignore_case` is whether `i` is
    /// in force at the reference (the flag, or a modifier around it): it
    /// decides whether BackreferenceMatcher compares Canonicalize of the
    /// characters (§22.2.2.7.2), whatever the flags at the group.
    Backref {
        named: bool,
        first: u32,
        len: u32,
        ignore_case: bool,
    },
}

/// A zero-width assertion other than a lookaround, with the `m` flag
/// resolved (§22.2.2.4, CompileAssertion).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Assertion {
    /// `^` without `m`: the start of the input.
    InputStart,
    /// `$` without `m`: the end of the input.
    InputEnd,
    /// `^` with `m`: the start of the input or just after a LineTerminator.
    LineStart,
    /// `$` with `m`: the end of the input or just before a LineTerminator.
    LineEnd,
    /// `\b`: IsWordChar differs on the two sides.
    WordBoundary,
    /// `\B`: IsWordChar is the same on both sides.
    NotWordBoundary,
    /// `\b` under `i`: as [`Assertion::WordBoundary`] with WordCharacters
    /// under `i` ([`set::WORD_IGNORE_CASE`]: U+017F and U+212A too).
    WordBoundaryIgnoreCase,
    /// `\B` under `i`.
    NotWordBoundaryIgnoreCase,
}

impl Ir {
    /// The intervals of a `Set` node.
    // Verus (P3b, classify): what the class check reads of a set: its
    // slot's intervals where the slot lies within `ranges`, else none; so
    // each written low end first if every interval of `ranges` is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            first + len <= self.ranges@.len() ==> r@
                == self.ranges@.subrange(first as int, first + len),
            ranges_ordered(self.ranges@) ==> ranges_ordered(r@),
    ))]
    pub(crate) fn set(&self, first: u32, len: u32) -> &[(u32, u32)] {
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.ranges@.len() == self.ranges.len()); }
        let first = first as usize;
        self.ranges
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    /// The children of a `Concat` or `Alt` node.
    // Verus (P3b): what the analysis's and the backreference product's
    // walks read of a list: the node's children, where the list lies within
    // `children` (and so their walks end).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() <= len,
            first + len <= self.children@.len() ==> r@
                == self.children@.subrange(first as int, first + len),
    ))]
    pub(crate) fn list(&self, first: u32, len: u32) -> &[u32] {
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.children@.len() == self.children.len()); }
        let first = first as usize;
        self.children
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    /// The bytes the IR holds on the heap (the tests' measure of a
    /// compiled pattern's size).
    #[cfg(test)]
    pub(crate) fn heap_bytes(&self) -> usize {
        use core::mem::size_of;
        self.nodes.capacity() * size_of::<IrNode>()
            + self.children.capacity() * size_of::<u32>()
            + self.ranges.capacity() * size_of::<(u32, u32)>()
            + self.ref_groups.capacity() * size_of::<u32>()
            + self.names.capacity() * size_of::<(String, u32)>()
            + self.names.iter().map(|(s, _)| s.capacity()).sum::<usize>()
    }

    /// The expanded size of every node's subtree, by node, counted as
    /// lowering counts E (the root's is [`Ir::expanded_size`]): one pass
    /// over the post-order. Every subtree's is at most the root's, so the
    /// arithmetic saturates only on an IR lowering would have refused.
    // Verus (P3b): proven to return, without a panic or an overflow, on any
    // IR, a size for every node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() == self.nodes@.len(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn sizes(&self) -> Vec<u64> {
        let mut size: Vec<u64> = Vec::with_capacity(self.nodes.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                size@.len() == it.index(),
                it.seq().len() == self.nodes@.len(),
        ))]
        for node in &self.nodes {
            let of = |c: u32| size.get(c as usize).copied().unwrap_or(0);
            let s = match node.kind {
                IrKind::Empty | IrKind::Assert(_) | IrKind::Set { .. } | IrKind::Backref { .. } => {
                    1
                }
                // Verus (P3b): a loop, where it was
                // `.iter().fold(1u64, |t, &c| t.saturating_add(of(c)))`:
                // this Verus's vstd does not specify `fold`.
                IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                    let mut t = 1u64;
                    for &c in self.list(first, len) {
                        t = t.saturating_add(of(c));
                    }
                    t
                }
                IrKind::Group { body, .. } | IrKind::Look { body, .. } => {
                    of(body).saturating_add(1)
                }
                IrKind::Repeat { min, max, body, .. } => {
                    let mult = match max {
                        Some(m) => m.max(1),
                        None => min.max(1),
                    };
                    u64::from(mult).saturating_mul(of(body)).saturating_add(1)
                }
            };
            size.push(s);
        }
        size
    }

    /// The groups a `Backref` node reads, in increasing order: its numbered
    /// groups, or the groups of its name (the second of each pair); the
    /// other list is empty.
    // Verus (P3b, classify): the two lists, where it returned them as one
    // iterator, `numbered.iter().copied().chain(by_name.iter().map(..))`:
    // this Verus specifies neither `chain` nor `map`. The class check reads
    // them by index, the tests through `group_list`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            named ==> r.0@.len() == 0,
            !named ==> r.1@.len() == 0,
    ))]
    pub(crate) fn groups(&self, named: bool, first: u32, len: u32) -> (&[u32], &[(String, u32)]) {
        let range = first as usize..(first as usize).saturating_add(len as usize);
        let numbered = if named {
            &[][..]
        } else {
            self.ref_groups.get(range.clone()).unwrap_or(&[])
        };
        let by_name = if named {
            self.names.get(range).unwrap_or(&[])
        } else {
            &[][..]
        };
        (numbered, by_name)
    }

    /// The groups a `Backref` node reads, in increasing order, as one list.
    #[cfg(test)]
    pub(crate) fn group_list(&self, named: bool, first: u32, len: u32) -> Vec<u32> {
        let (numbered, by_name) = self.groups(named, first, len);
        numbered
            .iter()
            .copied()
            .chain(by_name.iter().map(|&(_, g)| g))
            .collect()
    }

    /// Checks every invariant the IR promises, panicking on the first that
    /// fails: post-order with the root last, child and list indices in
    /// range, spans within a pattern of `pattern_len` bytes, sets sorted,
    /// disjoint, merged and within the scalar values, E and k as recomputed
    /// from the nodes, lookarounds numbered innermost first, backreferences
    /// to existing groups.
    #[cfg(test)]
    pub(crate) fn check_invariants(&self, pattern_len: usize) {
        self.check(pattern_len, false);
    }

    /// [`Ir::check_invariants`] for a backreference product (`backref.rs`):
    /// no group and no backreference left, and a lookaround may appear
    /// more than once under one index, every copy equal to the first
    /// (k counts the distinct indices).
    #[cfg(test)]
    pub(crate) fn check_product_invariants(&self, pattern_len: usize) {
        self.check(pattern_len, true);
        assert!(
            self.nodes
                .iter()
                .all(|n| !matches!(n.kind, IrKind::Group { .. } | IrKind::Backref { .. })),
            "a group or backreference in a product"
        );
        assert_ne!(self.class, PatternClass::Backreference);
        let mut first: Vec<Option<u32>> = alloc::vec![None; self.lookarounds as usize];
        for (i, n) in self.nodes.iter().enumerate() {
            if let IrKind::Look { index, .. } = n.kind {
                match first[index as usize] {
                    None => first[index as usize] = Some(i as u32),
                    Some(f) => assert!(
                        self.same(f, i as u32),
                        "copies of lookaround {index} differ"
                    ),
                }
            }
        }
    }

    /// Whether the subtrees at `a` and `b` are equal, node for node.
    #[cfg(test)]
    fn same(&self, a: u32, b: u32) -> bool {
        let mut stack = alloc::vec![(a, b)];
        while let Some((x, y)) = stack.pop() {
            let (kx, ky) = (self.nodes[x as usize].kind, self.nodes[y as usize].kind);
            match (kx, ky) {
                (IrKind::Concat { first: f, len: l }, IrKind::Concat { first: g, len: m })
                | (IrKind::Alt { first: f, len: l }, IrKind::Alt { first: g, len: m }) => {
                    if l != m {
                        return false;
                    }
                    stack.extend(
                        self.list(f, l)
                            .iter()
                            .copied()
                            .zip(self.list(g, m).iter().copied()),
                    );
                }
                (IrKind::Set { first: f, len: l }, IrKind::Set { first: g, len: m }) => {
                    if self.set(f, l) != self.set(g, m) {
                        return false;
                    }
                }
                (
                    IrKind::Repeat {
                        min,
                        max,
                        greedy,
                        body,
                    },
                    IrKind::Repeat {
                        min: n,
                        max: m,
                        greedy: g,
                        body: c,
                    },
                ) => {
                    if (min, max, greedy) != (n, m, g) {
                        return false;
                    }
                    stack.push((body, c));
                }
                (
                    IrKind::Look {
                        behind,
                        negative,
                        index,
                        body,
                    },
                    IrKind::Look {
                        behind: b2,
                        negative: n2,
                        index: i2,
                        body: c,
                    },
                ) => {
                    if (behind, negative, index) != (b2, n2, i2) {
                        return false;
                    }
                    stack.push((body, c));
                }
                (IrKind::Empty, IrKind::Empty) => {}
                (IrKind::Assert(p), IrKind::Assert(q)) if p == q => {}
                _ => return false,
            }
        }
        true
    }

    #[cfg(test)]
    fn check(&self, pattern_len: usize, copies: bool) {
        use crate::set::{MAX, SURROGATE_FIRST, SURROGATE_LAST};
        let n = self.nodes.len();
        assert!(n > 0 && self.root as usize == n - 1, "root last: {self:?}");
        let mut size: Vec<u64> = Vec::with_capacity(n);
        let mut looks_below: Vec<Option<u32>> = Vec::with_capacity(n);
        let mut k = 0u32;
        let mut seen_index = alloc::vec![false; self.lookarounds as usize];
        let mut ranges_used = alloc::vec![false; self.ranges.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            assert!(node.start <= node.end && node.end as usize <= pattern_len);
            let child = |c: u32| -> usize {
                assert!((c as usize) < i, "node {i}: child {c} not before it");
                c as usize
            };
            // The largest lookaround index in the subtree, for the
            // innermost-first order.
            let mut below: Option<u32> = None;
            let s: u64 = match node.kind {
                IrKind::Empty | IrKind::Assert(_) => 1,
                IrKind::Set { first, len } => {
                    assert!((first as usize + len as usize) <= self.ranges.len());
                    for u in &mut ranges_used[first as usize..first as usize + len as usize] {
                        *u = true;
                    }
                    let r = self.set(first, len);
                    for w in r.windows(2) {
                        assert!(w[0].1.saturating_add(1) < w[1].0, "set {r:?}");
                    }
                    for &(lo, hi) in r {
                        assert!(lo <= hi && hi <= MAX, "set {r:?}");
                        assert!(hi < SURROGATE_FIRST || lo > SURROGATE_LAST, "set {r:?}");
                    }
                    1
                }
                IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                    assert!(len >= 2 && (first as usize + len as usize) <= self.children.len());
                    let mut s = 1u64;
                    for &c in self.list(first, len) {
                        let c = child(c);
                        s += size[c];
                        below = below.max(looks_below[c]);
                    }
                    s
                }
                IrKind::Group { index, body } => {
                    assert!((1..=self.group_count).contains(&index));
                    let b = child(body);
                    below = looks_below[b];
                    size[b] + 1
                }
                IrKind::Look { index, body, .. } => {
                    let b = child(body);
                    // Innermost first: every lookaround inside has a smaller
                    // index.
                    assert!(looks_below[b].is_none_or(|x| x < index), "node {i}");
                    assert!(
                        copies || !seen_index[index as usize],
                        "lookaround {index} twice"
                    );
                    if !seen_index[index as usize] {
                        k += 1;
                    }
                    seen_index[index as usize] = true;
                    below = Some(index);
                    size[b] + 1
                }
                IrKind::Repeat { min, max, body, .. } => {
                    assert!(max.is_none_or(|m| min <= m), "node {i}");
                    let b = child(body);
                    below = looks_below[b];
                    let mult = match max {
                        Some(m) => m.max(1),
                        None => min.max(1),
                    };
                    u64::from(mult) * size[b] + 1
                }
                IrKind::Backref {
                    named, first, len, ..
                } => {
                    assert!(len >= 1);
                    let groups = self.group_list(named, first, len);
                    assert_eq!(groups.len(), len as usize, "node {i}");
                    if !named {
                        assert_eq!(len, 1);
                    }
                    for w in groups.windows(2) {
                        assert!(w[0] < w[1]);
                    }
                    for g in groups {
                        assert!((1..=self.group_count).contains(&g));
                    }
                    1
                }
            };
            size.push(s);
            looks_below.push(below);
        }
        // A tree: every node but the root is the child of exactly one node.
        let mut parents = alloc::vec![0u32; n];
        for node in &self.nodes {
            let kids: &[u32] = match &node.kind {
                IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                    self.list(*first, *len)
                }
                IrKind::Group { body, .. }
                | IrKind::Look { body, .. }
                | IrKind::Repeat { body, .. } => core::slice::from_ref(body),
                _ => &[],
            };
            for &c in kids {
                parents[c as usize] += 1;
            }
        }
        for (i, &p) in parents.iter().enumerate() {
            assert_eq!(p, u32::from(i != n - 1), "node {i}: {p} parents");
        }
        assert_eq!(u64::from(self.expanded_size), size[n - 1], "E");
        assert_eq!(k, self.lookarounds, "k");
        assert!(
            ranges_used.iter().all(|&u| u),
            "every interval belongs to a set"
        );
        for w in self.names.windows(2) {
            assert!(w[0] < w[1], "names sorted");
        }
    }
}

/// One step of the lowering walk.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Task {
    /// Lower this node under these flags (`FLAG_I`, `FLAG_M`, `FLAG_S`).
    Enter(NodeId, u8),
    /// Its children are lowered: build it from their results.
    Exit(NodeId),
}

/// What the source writes for a set node: with the flags that bear on it,
/// what decides the set, so that a node equal to an earlier one shares its
/// slot without building anything.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum SetKey {
    Char(u32),
    Dot,
    Perl(Perl),
    Property(ast::Property),
    Class {
        negated: bool,
        items: Vec<ClassItem>,
    },
}

/// A set's place in [`Ir::ranges`]: `(first, len)`.
type Slot = (u32, u32);

/// A set before closure, as [`Lower`] memoises it: (under `i`, negated
/// after the closure, its intervals).
type RangesKey = (bool, bool, Vec<(u32, u32)>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Lower<'a> {
    ast: &'a Ast,
    opts: &'a Options,
    ir: Ir,
    /// The expanded size of each IR node's subtree.
    sizes: Vec<u64>,
    /// The sum of the sizes of the pending results: a lower bound on E.
    pending: u64,
    has_backref: bool,
    /// The sets of the `\p{...}` and `\P{...}` values met so far, by
    /// (negated, value): each is decoded once per pattern, and a `\P` is
    /// the complement of its `\p`.
    properties: BTreeMap<(bool, unicode::Property), CodePointSet>,
    /// The slots of the set nodes built so far, by the flags that bear on
    /// them (`FLAG_I`, `FLAG_S`) and what the source writes. A key costs
    /// what its source does to compare, so a repeat costs no more than its
    /// text.
    by_source: BTreeMap<(u8, SetKey), Slot>,
    /// The slots by (under `i`, negated after the closure, the intervals
    /// before closure): another spelling of a set already built (`[\s\S]`
    /// after `[\S\s]`) is not closed again. A key costs what building the
    /// set before closure did, which is counted.
    by_ranges: BTreeMap<RangesKey, Slot>,
    /// What is counted against `max_set_ranges`: the intervals of every
    /// set node, a shared slot counted at each node, plus `ir.set_work`.
    set_cost: u64,
}

/// Lowers a parsed pattern into the IR, or refuses it (a limit).
// Verus (P3b): proven to return, on every tree whose children come before
// their parents (`Ast::wf`, which `parse` ensures) and every `Options`,
// without a panic or an overflow; the IR it returns has every child before
// its parent (`Ir::wf`) and meets the limits of `opts` that it checks
// (`Ir::within`). The walk ends by a measure weighing a node to enter
// b^(id + 1), as P3's walk over the tree; that every `Exit` finds its
// children's results is the walk's invariant (`walk_ok`). (P3b, the class
// check: and what `Ir::ordered` states, from what `Ast::ordered` does, the
// intervals from every set's invariant.)
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ast.wf(),
        ast.ordered(),
    ensures
        r matches Ok(ir) ==> ir.wf(),
        r matches Ok(ir) ==> ir.within(opts),
        r matches Ok(ir) ==> ir.refs_within(),
        r matches Ok(ir) ==> ir.ordered(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn lower(ast: &Ast, opts: &Options) -> Result<Ir, Error> {
    let mut flags = 0;
    if opts.ignore_case {
        flags |= FLAG_I;
    }
    if opts.multiline {
        flags |= FLAG_M;
    }
    if opts.dot_all {
        flags |= FLAG_S;
    }
    let mut l = Lower {
        ast,
        opts,
        ir: Ir {
            nodes: Vec::new(),
            children: Vec::new(),
            ranges: Vec::new(),
            ref_groups: Vec::new(),
            root: 0,
            group_count: ast.group_count,
            names: ast.names.clone(),
            expanded_size: 0,
            lookarounds: 0,
            set_work: 0,
            class: PatternClass::Regular,
        },
        sizes: Vec::new(),
        pending: 0,
        has_backref: false,
        properties: BTreeMap::new(),
        by_source: BTreeMap::new(),
        by_ranges: BTreeMap::new(),
        set_cost: 0,
    };
    let mut stack = alloc::vec![Task::Enter(ast.root, flags)];
    // The IR nodes lowered so far whose parent is not built yet, in order.
    let mut results: Vec<u32> = Vec::new();
    // Verus (P3b): the base of the walk's weights, above any node's number
    // of children; `gs`, the stack as the iteration began.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b: nat = ast.children@.len() + 3;
        let ghost mut gs: Seq<Task> = stack@;
        lemma_sum_empty(l.sizes@);
        assert(set_lens(l.ir.nodes@) == 0);
        assert(stack@ =~= Seq::<Task>::empty().push(Task::Enter(ast.root, flags)));
        lemma_net_push(ast, Seq::<Task>::empty(), Task::Enter(ast.root, flags));
        assert(stack@.take(0) =~= Seq::<Task>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            l.ast == ast,
            l.opts == opts,
            l.wf(results@),
            l.counted(),
            walk_ok(ast, stack@, results@.len() as int),
            gs == stack@,
        decreases walk_measure(stack@, b),
    ))]
    while let Some(task) = stack.pop() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(gs =~= stack@.push(task));
            lemma_walk_push(stack@, task, b);
            if let Task::Exit(id) = task {
                lemma_walk_exit(ast, stack@, id, results@.len() as int);
            }
        }
        match task {
            Task::Enter(id, flags) => l.enter(id, flags, &mut stack, &mut results)?,
            Task::Exit(id) => l.exit(id, &mut results)?,
        }
        #[cfg(verus_keep_ghost)]
        proof! { gs = stack@; }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(results@.drop_last() =~= Seq::<u32>::empty());
        lemma_sum_empty(l.sizes@);
    }
    let mut ir = l.ir;
    ir.root = results.pop().unwrap_or(0);
    // Verus (P3b): the closure's parameter and return types written out,
    // where it took `|&e|`, for its specification.
    ir.expanded_size = l
        .sizes
        .get(ir.root as usize)
        .and_then(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    *e <= u32::MAX ==> r == Some(*e as u32),
            ))]
            |e: &u64| -> Option<u32> { u32::try_from(*e).ok() },
        )
        .unwrap_or(0);
    ir.class = if l.has_backref {
        PatternClass::Backreference
    } else if ir.lookarounds > 0 {
        PatternClass::Lookaround
    } else {
        PatternClass::Regular
    };
    // The compiled pattern keeps the IR: no room left over from growing
    // it (the intervals alone can take megabytes).
    ir.nodes.shrink_to_fit();
    ir.children.shrink_to_fit();
    ir.ranges.shrink_to_fit();
    Ok(ir)
}

impl Lower<'_> {
    // Verus (P3b): the node at `id`, or an empty one past the end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == ast_node_at(self.ast, id),
    ))]
    fn ast_node(&self, id: NodeId) -> ast::Node {
        // Ids come from the AST's own construction; a missing one would be a
        // bug, lowered as an empty node rather than a panic.
        self.ast
            .nodes
            .get(id as usize)
            .copied()
            .unwrap_or(ast::Node {
                kind: NodeKind::Empty,
                start: 0,
                end: 0,
                parent: ast::NO_PARENT,
            })
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn too_large(&self, n: &ast::Node) -> Error {
        Error::new(
            ErrorKind::ExpandedSizeTooLarge {
                max: self.opts.max_expanded_size,
            },
            n.start as usize..n.end as usize,
        )
    }

    /// Adds an IR node whose subtree has expanded size `size` and makes it
    /// the latest result. The size is checked against the limit, and so is
    /// the running lower bound on the root's E: the sum of the sizes of the
    /// results whose parents are not built yet, disjoint subtrees each of
    /// which the root counts at least once.
    // Verus (P3b): on success, the node is added at the end, its size
    // (within the limit) after the others' and its id after the results,
    // and the running bound grows by its size; nothing else moves. (P3b,
    // the class check: a repetition's bounds in order.)
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(results)@),
            ir_kind_below(kind, old(self).ir.nodes@.len() as int, old(self).ir.children@),
            ir_repeat_ordered(kind),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf(final(results)@)
                &&& size is Some
                &&& id == old(self).ir.nodes@.len()
                &&& final(results)@ == old(results)@.push(id)
                &&& final(self).ir.nodes@ == old(self).ir.nodes@.push(IrNode { kind, start: n.start, end: n.end })
                &&& final(self).ir == (Ir { nodes: final(self).ir.nodes, ..old(self).ir })
                &&& final(self).sizes@ == old(self).sizes@.push(size->Some_0)
                &&& final(self).pending == old(self).pending + size->Some_0
                &&& *final(self) == (Self {
                    ir: final(self).ir,
                    sizes: final(self).sizes,
                    pending: final(self).pending,
                    ..*old(self)
                })
            },
            r is Ok && old(self).ready(kind, size->Some_0 as int) ==> final(self).counted(),
    ))]
    fn push(
        &mut self,
        kind: IrKind,
        n: &ast::Node,
        size: Option<u64>,
        results: &mut Vec<u32>,
    ) -> Result<u32, Error> {
        let max = u64::from(self.opts.max_expanded_size);
        // Verus (P3b): the closure's parameter and return types written
        // out, where it took `|&s|`, for its specification.
        let size = size
            .filter(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    ensures
                        r == (*s <= max),
                ))]
                |s: &u64| -> bool { *s <= max },
            )
            .ok_or_else(|| self.too_large(n))?;
        // Both terms are at most `max <= u32::MAX`, so this cannot overflow.
        let pending = self.pending + size;
        if pending > max {
            return Err(self.too_large(n));
        }
        self.pending = pending;
        // Every IR node counts at least 1 towards E <= u32::MAX, so the
        // node count fits a u32.
        let id = u32::try_from(self.ir.nodes.len()).map_err(|_| self.too_large(n))?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n0 = self.ir.nodes@;
            let ghost z0 = self.sizes@;
            let ghost r0 = results@;
        }
        self.ir.nodes.push(IrNode {
            kind,
            start: n.start,
            end: n.end,
        });
        self.sizes.push(size);
        results.push(id);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ir_push_node(n0, self.ir.nodes@, self.ir.children@);
            lemma_ir_push_ordered(n0, self.ir.nodes@);
            lemma_sum_grow(z0, size, r0, id);
            assert(results@.drop_last() =~= r0);
            lemma_nodes_push(n0, IrNode { kind, start: n.start, end: n.end }, self.ir.lookarounds, self.ir.ref_groups@.len() as int);
        }
        Ok(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == size_at(self.sizes@, id),
    ))]
    fn size_of(&self, id: u32) -> u64 {
        self.sizes.get(id as usize).copied().unwrap_or(0)
    }

    /// Takes the latest result, to be made a child: its size leaves the
    /// running bound, into its parent's.
    // Verus (P3b): the latest result taken off, the running bound less its
    // size, exactly.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(results)@),
            old(results)@.len() >= 1,
        ensures
            final(self).wf(final(results)@),
            r == old(results)@.last(),
            r < old(self).ir.nodes@.len(),
            final(results)@ == old(results)@.drop_last(),
            final(self).pending == old(self).pending - size_at(old(self).sizes@, r),
            *final(self) == (Self { pending: final(self).pending, ..*old(self) }),
    ))]
    fn pop_result(&mut self, results: &mut Vec<u32>) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! { lemma_sum_nonneg(self.sizes@, results@.drop_last()); }
        let id = results.pop().unwrap_or(0);
        self.pending = self.pending.saturating_sub(self.size_of(id));
        id
    }

    /// Adds `cost` to what is counted against `max_set_ranges`, refusing
    /// the pattern as soon as it passes.
    // Verus (P3b): on success, the count grew by `cost`, within the limit.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok ==> final(self).set_cost == old(self).set_cost + cost,
            r is Ok ==> final(self).set_cost <= final(self).opts.max_set_ranges,
            *final(self) == (Self { set_cost: final(self).set_cost, ..*old(self) }),
    ))]
    fn charge(&mut self, cost: u64, n: &ast::Node) -> Result<(), Error> {
        self.set_cost = self.set_cost.saturating_add(cost);
        let max = self.opts.max_set_ranges;
        if self.set_cost > u64::from(max) {
            return Err(Error::new(
                ErrorKind::TooManySetRanges { max },
                n.start as usize..n.end as usize,
            ));
        }
        Ok(())
    }

    /// Charges `work` done building a set (see [`Ir::set_work`]).
    // Verus (P3b): on success, the count grew by at least what `set_work`
    // did, within the limit.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok ==> final(self).set_cost - final(self).ir.set_work
                >= old(self).set_cost - old(self).ir.set_work,
            r is Ok ==> final(self).set_cost <= final(self).opts.max_set_ranges,
            *final(self) == (Self {
                set_cost: final(self).set_cost,
                ir: Ir { set_work: final(self).ir.set_work, ..old(self).ir },
                ..*old(self)
            }),
    ))]
    fn work(&mut self, work: u64, n: &ast::Node) -> Result<(), Error> {
        self.ir.set_work = self.ir.set_work.saturating_add(work);
        self.charge(work, n)
    }

    /// Makes sure the set of `p` is in `properties`: decoded once, its
    /// intervals charged; a `\P` from its `\p`, its complement charged.
    // Verus (P3b): on success, only the set-building state moved, and no
    // interval was stored.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).set_cost <= old(self).opts.max_set_ranges,
        ensures
            r is Ok ==> final(self).sets_moved(old(self)),
            r is Ok ==> final(self).ir.ranges == old(self).ir.ranges,
    ))]
    fn property(&mut self, p: ast::Property, n: &ast::Node) -> Result<(), Error> {
        if self.properties.contains_key(&(p.negated, p.value)) {
            return Ok(());
        }
        if !self.properties.contains_key(&(false, p.value)) {
            let mut work = 0;
            let s = unicode::property_set(p.value, &mut work);
            self.work(work, n)?;
            self.properties.insert((false, p.value), s);
        }
        if p.negated {
            // CharacterComplement (§22.2.2.9), before any closure.
            let c = self
                .properties
                .get(&(false, p.value))
                .map(CodePointSet::complement)
                .unwrap_or_default();
            self.work(c.ranges().len() as u64, n)?;
            self.properties.insert((true, p.value), c);
        }
        Ok(())
    }

    /// Adds a set node: the slot of an equal one built before, or a new
    /// one. Its intervals are charged at every node, shared or not.
    // Verus (P3b): on success, a set node is added as `push` adds one,
    // its intervals charged.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(results)@),
            old(self).counted(),
        ensures
            r matches Ok(id) ==> {
                &&& final(self).wf(final(results)@)
                &&& final(self).counted()
                &&& final(results)@ == old(results)@.push(id)
                &&& final(self).ast == old(self).ast
                &&& final(self).opts == old(self).opts
            },
    ))]
    fn set_node(
        &mut self,
        key: SetKey,
        flags: u8,
        n: &ast::Node,
        results: &mut Vec<u32>,
    ) -> Result<u32, Error> {
        let key = (flags & (FLAG_I | FLAG_S), key);
        let slot = match self.by_source.get(&key) {
            Some(&slot) => slot,
            None => {
                let slot = self.build_set(&key.1, flags, n)?;
                self.by_source.insert(key, slot);
                slot
            }
        };
        self.charge(u64::from(slot.1), n)?;
        let (first, len) = slot;
        self.push(IrKind::Set { first, len }, n, Some(1), results)
    }

    /// Builds the set the source writes under `flags`: its intervals
    /// before closure, and then, unless a set with the same ones was built
    /// before, its closure under `i` and the class's complement, stored in
    /// a new slot.
    // Verus (P3b): on success, only the set-building state moved, and the
    // intervals stored grew by at most the slot's. (P3b, the class check:
    // by a set's, each written low end first.)
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).set_cost <= old(self).opts.max_set_ranges,
        ensures
            r matches Ok(slot) ==> {
                &&& final(self).sets_moved(old(self))
                &&& final(self).ir.ranges@.len() <= old(self).ir.ranges@.len() + slot.1
                &&& ranges_ordered(old(self).ir.ranges@) ==> ranges_ordered(final(self).ir.ranges@)
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn build_set(&mut self, key: &SetKey, flags: u8, n: &ast::Node) -> Result<Slot, Error> {
        let (before, negated) = match key {
            &SetKey::Char(c) => (CodePointSet::from_ranges(&[(c, c)]), false),
            // §22.2.2.7, Atom :: `.`: every character, or every character
            // but the line terminators unless DotAll.
            SetKey::Dot if flags & FLAG_S != 0 => (CodePointSet::all(), false),
            SetKey::Dot => (
                CodePointSet::from_ranges(set::LINE_TERMINATOR).complement(),
                false,
            ),
            &SetKey::Perl(p) => (perl_set(p, flags), false),
            &SetKey::Property(p) => {
                self.property(p, n)?;
                let s = self
                    .properties
                    .get(&(p.negated, p.value))
                    .cloned()
                    .unwrap_or_default();
                self.work(s.ranges().len() as u64, n)?;
                (s, false)
            }
            SetKey::Class { negated, items } => {
                let mut v: Vec<(u32, u32)> = Vec::new();
                // Each distinct escape once: a class can repeat `\p{L}` as
                // often as the pattern's length allows, and each copy would
                // add thousands of intervals, so without this the class's
                // work and memory would grow by that factor before any limit
                // could see the merged set. The copies of property sets are
                // charged; the rest is bounded by the class's source.
                let mut seen: BTreeSet<(bool, unicode::Property)> = BTreeSet::new();
                let mut perls: u8 = 0;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost l0 = *self; }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.sets_moved(&l0),
                        self.ir.ranges == l0.ir.ranges,
                ))]
                for item in items {
                    match *item {
                        ClassItem::Char(c) => v.push((c, c)),
                        ClassItem::Range(a, b) => v.push((a, b)),
                        ClassItem::Perl(p) => {
                            let bit = 1 << (p as u8);
                            if perls & bit == 0 {
                                perls |= bit;
                                v.extend_from_slice(perl_set(p, flags).ranges());
                            }
                        }
                        ClassItem::Property(p) => {
                            if seen.insert((p.negated, p.value)) {
                                self.property(p, n)?;
                                let r = self
                                    .properties
                                    .get(&(p.negated, p.value))
                                    .map_or(&[][..], CodePointSet::ranges);
                                v.extend_from_slice(r);
                                let copied = r.len() as u64;
                                self.work(copied, n)?;
                            }
                        }
                    }
                }
                (CodePointSet::from_ranges(&v), *negated)
            }
        };
        let ignore_case = flags & FLAG_I != 0;
        let rkey = (ignore_case, negated, before.ranges().to_vec());
        if let Some(&slot) = self.by_ranges.get(&rkey) {
            return Ok(slot);
        }
        // CharacterSetMatcher (§22.2.2.7.1) with `invert`: `[...]` accepts
        // what its closure holds, and `[^...]` what it does not, so the
        // complement comes after the closure.
        let mut s = if ignore_case {
            let mut work = 0;
            let s = unicode::case_closure(&before, &mut work);
            self.work(work, n)?;
            s
        } else {
            before
        };
        if negated {
            s = s.complement();
        }
        // Every slot is charged by the node it is built for, and the
        // charges are within `max_set_ranges <= u32::MAX`, so these fit.
        let first = u32::try_from(self.ir.ranges.len()).map_err(|_| self.too_many_ranges(n))?;
        let len = u32::try_from(s.ranges().len()).map_err(|_| self.too_many_ranges(n))?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost r0 = self.ir.ranges@;
            s.lemma_wf();
        }
        self.ir.ranges.extend_from_slice(s.ranges());
        #[cfg(verus_keep_ghost)]
        proof! {
            if ranges_ordered(r0) {
                assert forall|i: int| 0 <= i < self.ir.ranges@.len() implies (#[trigger] self.ir.ranges@[i]).0 <= self.ir.ranges@[i].1 by {
                    if i < r0.len() {
                        assert(self.ir.ranges@[i] == r0[i]);
                    } else {
                        let a = s@[i - r0.len()];
                        let c = self.ir.ranges@[i];
                        crate::trusted::axiom_pair_cloned(a, c);
                        assert(c == a);
                        assert(crate::set::interval_wf(a));
                    }
                }
            }
        }
        self.by_ranges.insert(rkey, (first, len));
        Ok((first, len))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn too_many_ranges(&self, n: &ast::Node) -> Error {
        Error::new(
            ErrorKind::TooManySetRanges {
                max: self.opts.max_set_ranges,
            },
            n.start as usize..n.end as usize,
        )
    }

    // Verus (P3b): the node entered leaves its result (a leaf), or is
    // replaced on the stack by its `Exit` and its children to enter, or by
    // its body: the walk's invariant holds after it as before, and its
    // measure decreases, each child weighing less than its parent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(results)@),
            old(self).counted(),
            walk_ok(old(self).ast, old(stack)@.push(Task::Enter(id, flags)), old(results)@.len() as int),
        ensures
            r is Ok ==> {
                &&& final(self).wf(final(results)@)
                &&& final(self).counted()
                &&& final(self).ast == old(self).ast
                &&& final(self).opts == old(self).opts
                &&& walk_ok(final(self).ast, final(stack)@, final(results)@.len() as int)
                &&& walk_measure(final(stack)@, (old(self).ast.children@.len() + 3) as nat)
                    < walk_measure(
                        old(stack)@.push(Task::Enter(id, flags)),
                        (old(self).ast.children@.len() + 3) as nat,
                    )
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn enter(
        &mut self,
        id: NodeId,
        flags: u8,
        stack: &mut Vec<Task>,
        results: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let n = self.ast_node(id);
        // Verus (P3b): the stack and the results as entered; a node's
        // children come before it.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b: nat = (self.ast.children@.len() + 3) as nat;
            let ghost s0 = stack@;
            let ghost r0 = results@.len() as int;
            lemma_walk_push(s0, Task::Enter(id, flags), b);
            lemma_pow_positive(b as int, (id + 1) as nat);
            if id < self.ast.nodes@.len() {
                assert(kind_below(self.ast.nodes@[id as int].kind, id as int, self.ast.children@));
            }
        }
        match n.kind {
            NodeKind::Empty => {
                self.push(IrKind::Empty, &n, Some(1), results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Char(c) => {
                self.set_node(SetKey::Char(c), flags, &n, results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Dot => {
                self.set_node(SetKey::Dot, flags, &n, results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Perl(p) => {
                self.set_node(SetKey::Perl(p), flags, &n, results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Property(p) => {
                self.set_node(SetKey::Property(p), flags, &n, results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Class {
                negated,
                first,
                len,
            } => {
                let items = self.ast.items(first, len).to_vec();
                self.set_node(SetKey::Class { negated, items }, flags, &n, results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Assert(a) => {
                let m = flags & FLAG_M != 0;
                let i = flags & FLAG_I != 0;
                let a = match a {
                    ast::Assertion::Start if m => Assertion::LineStart,
                    ast::Assertion::Start => Assertion::InputStart,
                    ast::Assertion::End if m => Assertion::LineEnd,
                    ast::Assertion::End => Assertion::InputEnd,
                    ast::Assertion::WordBoundary if i => Assertion::WordBoundaryIgnoreCase,
                    ast::Assertion::WordBoundary => Assertion::WordBoundary,
                    ast::Assertion::NotWordBoundary if i => Assertion::NotWordBoundaryIgnoreCase,
                    ast::Assertion::NotWordBoundary => Assertion::NotWordBoundary,
                };
                self.push(IrKind::Assert(a), &n, Some(1), results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            NodeKind::Concat { first, len } | NodeKind::Alt { first, len } => {
                stack.push(Task::Exit(id));
                // Verus (P3b): a loop from the last child, where it was
                // `for &c in self.ast.list(first, len).iter().rev()`: this
                // Verus's vstd does not specify `Rev` of a slice's iterator.
                // The order of the pushes is unchanged.
                let kids = self.ast.list(first, len);
                let mut i = kids.len();
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_walk_push(s0, Task::Exit(id), b);
                    lemma_net_push(self.ast, s0, Task::Exit(id));
                    lemma_walk_step(b, id as nat, kids@.len() as nat);
                    assert forall|j: int| 0 <= j < kids@.len() implies kids@[j] < id by {
                        assert(kids@[j] == self.ast.children@[first + j]);
                    }
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= kids@.len(),
                        forall|j: int| 0 <= j < kids@.len() ==> kids@[j] < id,
                        stack@.len() == s0.len() + 1 + (kids@.len() - i),
                        forall|j: int| 0 <= j < s0.len() ==> stack@[j] == s0[j],
                        stack@[s0.len() as int] == Task::Exit(id),
                        forall|j: int| s0.len() < j < stack@.len() ==> (#[trigger] stack@[j]) is Enter,
                        stack_net(self.ast, stack@) == stack_net(self.ast, s0) + 1 - i,
                        walk_measure(stack@, b) + i * pow(b as int, id as nat)
                            <= walk_measure(s0, b) + 1 + kids@.len() * pow(b as int, id as nat),
                    decreases i,
                ))]
                while i > 0 {
                    i -= 1;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost s1 = stack@; }
                    stack.push(Task::Enter(kids[i], flags));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_walk_push(s1, Task::Enter(kids@[i as int], flags), b);
                        lemma_walk_child(b, kids@[i as int], id as nat, i as nat);
                        lemma_net_push(self.ast, s1, Task::Enter(kids@[i as int], flags));
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_entered(self.ast, s0, stack@, id, flags, r0); }
            }
            // A non-capturing group is its body.
            NodeKind::Group {
                capture: None,
                body,
            } => {
                stack.push(Task::Enter(body, flags));
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_walk_through(self.ast, s0, id, flags, body, flags, r0);
                    lemma_walk_push(s0, Task::Enter(body, flags), b);
                    lemma_walk_step(b, id as nat, 1);
                    lemma_walk_child(b, body, id as nat, 0);
                }
            }
            NodeKind::Group { body, .. }
            | NodeKind::Look { body, .. }
            | NodeKind::Repeat { body, .. } => {
                stack.push(Task::Exit(id));
                stack.push(Task::Enter(body, flags));
                #[cfg(verus_keep_ghost)]
                proof! {
                    let s1 = s0.push(Task::Exit(id));
                    lemma_walk_push(s0, Task::Exit(id), b);
                    lemma_walk_push(s1, Task::Enter(body, flags), b);
                    lemma_walk_step(b, id as nat, 1);
                    lemma_walk_child(b, body, id as nat, 0);
                    lemma_net_push(self.ast, s0, Task::Exit(id));
                    lemma_net_push(self.ast, s1, Task::Enter(body, flags));
                    assert(stack@[s0.len() + 1int] is Enter);
                    lemma_walk_entered(self.ast, s0, stack@, id, flags, r0);
                }
            }
            // §22.2.2.7.4, UpdateModifiers: the body sees the flags with
            // `add` set and `remove` cleared; the group itself is its body.
            NodeKind::Modified { add, remove, body } => {
                stack.push(Task::Enter(body, (flags | add) & !remove));
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_walk_through(self.ast, s0, id, flags, body, (flags | add) & !remove, r0);
                    lemma_walk_push(s0, Task::Enter(body, (flags | add) & !remove), b);
                    lemma_walk_step(b, id as nat, 1);
                    lemma_walk_child(b, body, id as nat, 0);
                }
            }
            NodeKind::Backref(g) => {
                let first =
                    u32::try_from(self.ir.ref_groups.len()).map_err(|_| self.too_large(&n))?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost g0 = self.ir.ref_groups@.len(); }
                self.ir.ref_groups.push(g);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_refs_grow(
                        self.ir.nodes@,
                        self.ir.lookarounds,
                        g0 as int,
                        self.ir.lookarounds,
                        self.ir.ref_groups@.len() as int,
                    );
                }
                self.has_backref = true;
                // §22.2.2.7.2: Canonicalize under the flags at the reference.
                let kind = IrKind::Backref {
                    named: false,
                    first,
                    len: 1,
                    ignore_case: flags & FLAG_I != 0,
                };
                self.push(kind, &n, Some(1), results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
            // The run of `names` the AST's node points at, which the IR's
            // `names` holds unchanged: nothing is copied per reference.
            NodeKind::NamedBackref { first, len } => {
                self.has_backref = true;
                let kind = IrKind::Backref {
                    named: true,
                    first,
                    len,
                    ignore_case: flags & FLAG_I != 0,
                };
                self.push(kind, &n, Some(1), results)?;
                #[cfg(verus_keep_ghost)]
                proof! { lemma_walk_leaf(self.ast, s0, id, flags, r0); }
            }
        }
        Ok(())
    }

    // Verus (P3b): the node built takes its children's results, the
    // latest ones, which the walk's invariant guarantees are there, and
    // leaves its own: its size, at least one more than theirs together,
    // keeps the nodes within the running bound on E. (Upkeep: the loop is
    // isolated, Verus's default, where it was not, so that it is a query
    // of its own and the function's query sees it by its invariant; the
    // invariant states the one fact the body took from before the loop,
    // that the children's sizes are within the running bound.)
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(results)@),
            old(self).counted(),
            exits(old(self).ast, id),
            old(results)@.len() >= exit_arity(old(self).ast, id),
        ensures
            r is Ok ==> {
                &&& final(self).wf(final(results)@)
                &&& final(self).counted()
                &&& final(self).ast == old(self).ast
                &&& final(self).opts == old(self).opts
                &&& final(results)@.len() == old(results)@.len() + 1 - exit_arity(old(self).ast, id)
            },
    ))]
    fn exit(&mut self, id: NodeId, results: &mut Vec<u32>) -> Result<(), Error> {
        let n = self.ast_node(id);
        match n.kind {
            NodeKind::Concat { len, .. } | NodeKind::Alt { len, .. } => {
                let base = results.len().saturating_sub(len as usize);
                let first =
                    u32::try_from(self.ir.children.len()).map_err(|_| self.too_large(&n))?;
                // E = 1 + the sum of the children's.
                let mut size = Some(1u64);
                // Verus (P3b): the children's results are the last `len`,
                // `tail`; the running bound gives up their sizes, which it
                // holds, one by one (`k`, the position).
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost l0 = *self;
                    let ghost r0 = results@;
                    let ghost tail = r0.skip(base as int);
                    let ghost mut k: int = 0;
                    lemma_sum_split(self.sizes@, r0, base as int);
                    lemma_sum_nonneg(self.sizes@, r0.take(base as int));
                    assert(tail.take(0) =~= Seq::<u32>::empty());
                    assert(results@.subrange(base as int, results@.len() as int) =~= tail);
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                    invariant
                        it.seq() == tail.as_ref(),
                        k == it.index(),
                        0 <= k <= tail.len(),
                        *self == (Self { pending: self.pending, ..l0 }),
                        self.pending + sum_sizes(self.sizes@, tail.take(k)) == l0.pending,
                        sum_sizes(self.sizes@, tail) <= l0.pending,
                        size matches Some(v) ==> v == 1 + sum_sizes(self.sizes@, tail.take(k)),
                ))]
                for &c in &results[base..] {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(c == tail[k]);
                        lemma_sum_take(self.sizes@, tail, k);
                    }
                    let s = self.size_of(c);
                    // Verus (P3b): the closure's parameter and return types
                    // written out, for its specification.
                    size = size.and_then(
                        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                            ensures
                                r matches Some(v) ==> v == t + s,
                        ))]
                        |t: u64| -> Option<u64> { t.checked_add(s) },
                    );
                    self.pending = self.pending.saturating_sub(s);
                    #[cfg(verus_keep_ghost)]
                    proof! { k = k + 1; }
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    assert(tail.take(k) =~= tail);
                    lemma_sum_nonneg(self.sizes@, tail);
                    let ghost c0 = self.ir.children@;
                }
                self.ir.children.extend_from_slice(&results[base..]);
                results.truncate(base);
                let kind = if matches!(n.kind, NodeKind::Concat { .. }) {
                    IrKind::Concat { first, len }
                } else {
                    IrKind::Alt { first, len }
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(results@ =~= r0.take(base as int));
                    lemma_ir_children_grow(self.ir.nodes@, c0, self.ir.children@);
                    assert forall|j: int| first <= j < first + len implies #[trigger] self.ir.children@[j] < self.ir.nodes@.len() by {
                        assert(self.ir.children@[j] == tail[j - first]);
                    }
                }
                self.push(kind, &n, size, results)?;
            }
            NodeKind::Group {
                capture: Some(index),
                ..
            } => {
                let body = self.pop_result(results);
                let size = self.size_of(body).checked_add(1);
                self.push(IrKind::Group { index, body }, &n, size, results)?;
            }
            NodeKind::Look {
                behind, negative, ..
            } => {
                let body = self.pop_result(results);
                // k counts lookaround nodes before repetitions are expanded.
                let index = self.ir.lookarounds;
                if index >= self.opts.max_lookarounds {
                    return Err(Error::new(
                        ErrorKind::TooManyLookarounds {
                            max: self.opts.max_lookarounds,
                        },
                        n.start as usize..n.end as usize,
                    ));
                }
                self.ir.lookarounds = index + 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_refs_grow(
                        self.ir.nodes@,
                        index,
                        self.ir.ref_groups@.len() as int,
                        self.ir.lookarounds,
                        self.ir.ref_groups@.len() as int,
                    );
                }
                let size = self.size_of(body).checked_add(1);
                self.push(
                    IrKind::Look {
                        behind,
                        negative,
                        index,
                        body,
                    },
                    &n,
                    size,
                    results,
                )?;
            }
            NodeKind::Repeat {
                min,
                max,
                greedy,
                body: _,
            } => {
                let body = self.pop_result(results);
                // The body counts as many times as the largest finite bound,
                // or the minimum when unbounded (`a{3,}` is `aaa` with a loop
                // on the last), and at least once (`(?:){0}` still costs
                // its node).
                let mult = match max {
                    Some(m) => m.max(1),
                    None => min.max(1),
                };
                // Verus (P3b): the closure's parameter and return types
                // written out, for its specification.
                let size = mult.checked_mul(self.size_of(body)).and_then(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                        ensures
                            r matches Some(v) ==> v == s + 1,
                    ))]
                    |s: u64| -> Option<u64> { s.checked_add(1) },
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    let sb = size_at(self.sizes@, body);
                    assert(mult >= 1);
                    assert(mult * sb >= sb) by (nonlinear_arith)
                        requires
                            mult >= 1,
                            sb >= 0;
                }
                // A size within the limit (<= u32::MAX) bounds `mult`, and
                // `mult` bounds `min` and a finite `max`, so these fit.
                let checked = size.filter(|&s| s <= u64::from(self.opts.max_expanded_size));
                // Verus (P3b): `u32::try_from` in a closure, where it was
                // passed itself: this Verus cannot take an impl's function
                // as a value. Verus (P3b, classify): the closure's parameter
                // and return types written out, where it took `|m|`, for its
                // specification: the bound it converts is the one written,
                // which the class check needs in order.
                #[allow(clippy::redundant_closure)]
                let (Some(_), Ok(min), Ok(max)) = (
                    checked,
                    u32::try_from(min),
                    max.map(
                        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                            ensures
                                r matches Ok(v) ==> v as u64 == m,
                        ))]
                        |m: u64| -> Result<u32, core::num::TryFromIntError> { u32::try_from(m) },
                    )
                    .transpose(),
                ) else {
                    return Err(self.too_large(&n));
                };
                #[cfg(verus_keep_ghost)]
                proof! { assert(repeat_ordered(self.ast.nodes@[id as int].kind)); }
                self.push(
                    IrKind::Repeat {
                        min,
                        max,
                        greedy,
                        body,
                    },
                    &n,
                    size,
                    results,
                )?;
            }
            // Only the kinds above push an `Exit`.
            _ => {}
        }
        Ok(())
    }
}

/// The set of a CharacterClassEscape other than `\p` (§22.2.2.9) under
/// `flags`: `\w` is WordCharacters (§22.2.2.9.3), which under `i` holds
/// U+017F and U+212A, the two code points outside the ASCII word
/// characters that fold into them; `\W` is its complement
/// (CharacterComplement), taken before any closure.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn perl_set(p: Perl, flags: u8) -> CodePointSet {
    let word = if flags & FLAG_I != 0 {
        set::WORD_IGNORE_CASE
    } else {
        set::WORD
    };
    let (base, negate) = match p {
        Perl::Digit => (set::DIGIT, false),
        Perl::NotDigit => (set::DIGIT, true),
        Perl::Space => (set::SPACE, false),
        Perl::NotSpace => (set::SPACE, true),
        Perl::Word => (word, false),
        Perl::NotWord => (word, true),
    };
    let s = CodePointSet::from_ranges(base);
    if negate {
        s.complement()
    } else {
        s
    }
}

// Verus only (P3b): the IR's shape, which lowering and the backreference
// product establish and every later stage's walks rely on; erased by plain
// rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Ir {
    /// The root is a node, and every node's children come before it, each
    /// list within `children`: "children before parents", which lets a
    /// walk over the tree end.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.root < self.nodes@.len()
        &&& ir_children_before(self.nodes@, self.children@)
    }
}

/// Every node's children (a list within `children`, or a body) come before
/// it.
pub(crate) open spec fn ir_children_before(nodes: Seq<IrNode>, children: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==> ir_kind_below(#[trigger] nodes[i].kind, i, children)
}

/// The children of a node of kind `k` at index `i` come before it, and its
/// list lies within `children`.
pub(crate) open spec fn ir_kind_below(k: IrKind, i: int, children: Seq<u32>) -> bool {
    match k {
        IrKind::Concat { first, len } => ast::list_below(first, len, i, children),
        IrKind::Alt { first, len } => ast::list_below(first, len, i, children),
        IrKind::Repeat { body, .. } => body < i,
        IrKind::Look { body, .. } => body < i,
        IrKind::Group { body, .. } => body < i,
        _ => true,
    }
}
} // verus!

// Verus only (P3b): what lowering proves of the IR it returns, what it
// keeps between its steps, and the walk's invariant and measure; erased by
// plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Ir {
    /// The limits of `opts` that lowering checks, as the IR it returns
    /// meets them: at most `max_expanded_size` for E, which counts every
    /// node at least once, so it bounds the nodes too (and the child lists
    /// and the backreferences' groups, one entry a node at most); at most
    /// `max_lookarounds` lookarounds; and at most `max_set_ranges` for the
    /// intervals of the set nodes, a shared slot counted at each node, with
    /// the work of building them, which bounds the intervals stored.
    pub(crate) open spec fn within(&self, opts: &Options) -> bool {
        &&& self.nodes@.len() <= self.expanded_size <= opts.max_expanded_size
        &&& self.children@.len() < self.nodes@.len()
        &&& self.ref_groups@.len() <= self.nodes@.len()
        &&& self.lookarounds <= opts.max_lookarounds
        &&& self.ranges@.len() <= set_lens(self.nodes@)
        &&& set_lens(self.nodes@) + self.set_work <= opts.max_set_ranges
    }

    /// Every lookaround's index is below `lookarounds`, and every numbered
    /// backreference reads one entry of `ref_groups`.
    pub(crate) open spec fn refs_within(&self) -> bool {
        refs_ok(self.nodes@, self.lookarounds, self.ref_groups@.len() as int)
    }

    /// What the backreference class check reads of the IR beyond its shape
    /// (P3b, the class check): every interval of `ranges` written low end
    /// first (each is a set's, `CodePointSet::wf`); every repetition's
    /// minimum at most its maximum; and the group count at most
    /// `isize::MAX`, so that one more fits a `usize`.
    pub(crate) open spec fn ordered(&self) -> bool {
        &&& ranges_ordered(self.ranges@)
        &&& ir_repeats_ordered(self.nodes@)
        &&& self.group_count <= isize::MAX
    }
}

/// Every interval is written low end first.
pub(crate) open spec fn ranges_ordered(r: Seq<(u32, u32)>) -> bool {
    forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0 <= r[i].1
}

/// Every repetition's minimum is at most its maximum.
pub(crate) open spec fn ir_repeats_ordered(nodes: Seq<IrNode>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==> ir_repeat_ordered(#[trigger] nodes[i].kind)
}

/// A repetition's minimum is at most its maximum, if it has one.
pub(crate) open spec fn ir_repeat_ordered(k: IrKind) -> bool {
    match k {
        IrKind::Repeat { min, max, .. } => max matches Some(m) ==> min <= m,
        _ => true,
    }
}

/// The intervals that the `Set` nodes of `nodes` hold, a shared slot
/// counted at each node.
pub(crate) open spec fn set_lens(nodes: Seq<IrNode>) -> int
    decreases nodes.len(),
{
    if nodes.len() == 0 {
        0
    } else {
        set_lens(nodes.drop_last()) + set_len(nodes.last().kind)
    }
}

/// The intervals a node of kind `k` holds.
pub(crate) open spec fn set_len(k: IrKind) -> int {
    match k {
        IrKind::Set { len, .. } => len as int,
        _ => 0,
    }
}

/// `refs_within`, node by node.
pub(crate) open spec fn refs_ok(nodes: Seq<IrNode>, lookarounds: u32, ref_groups: int) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==> ref_ok(#[trigger] nodes[i].kind, lookarounds, ref_groups)
}

/// A lookaround's index below `lookarounds`; a numbered backreference's
/// one group within `ref_groups` entries.
pub(crate) open spec fn ref_ok(k: IrKind, lookarounds: u32, ref_groups: int) -> bool {
    match k {
        IrKind::Look { index, .. } => index < lookarounds,
        IrKind::Backref { named, first, len, .. } => !named ==> len == 1 && first < ref_groups,
        _ => true,
    }
}

impl Lower<'_> {
    /// What every step of the walk keeps: the tree's shape (`Ast::wf`);
    /// a size for every node; every node's children before it; the results
    /// held, ids of nodes, no more of them with the child lists' entries
    /// than the nodes made (each node is a child or a result at most
    /// once); the running bound on E, exactly the sum of the results'
    /// sizes, within its limit; the lookarounds and the set count within
    /// theirs; and what `Ir::ordered` states, from what `Ast::ordered`
    /// does (P3b, the class check).
    spec fn wf(&self, results: Seq<u32>) -> bool {
        &&& self.ast.wf()
        &&& self.sizes@.len() == self.ir.nodes@.len()
        &&& ir_children_before(self.ir.nodes@, self.ir.children@)
        &&& forall|i: int| 0 <= i < results.len() ==> #[trigger] results[i] < self.ir.nodes@.len()
        &&& self.ir.children@.len() + results.len() <= self.ir.nodes@.len()
        &&& self.pending == sum_sizes(self.sizes@, results)
        &&& self.pending <= self.opts.max_expanded_size
        &&& self.ir.lookarounds <= self.opts.max_lookarounds
        &&& self.set_cost <= self.opts.max_set_ranges
        &&& self.ast.ordered()
        &&& self.ir.group_count == self.ast.group_count
        &&& ranges_ordered(self.ir.ranges@)
        &&& ir_repeats_ordered(self.ir.nodes@)
    }

    /// What lowering counts, between two nodes: the nodes within the
    /// running bound on E (each node counts at least one); the set nodes'
    /// intervals and the work within the set count; the intervals stored
    /// within the set nodes' (each slot is charged by the node it is built
    /// for); at most one backreference entry a node; and the references
    /// within their tables.
    spec fn counted(&self) -> bool {
        &&& self.ir.nodes@.len() <= self.pending
        &&& set_lens(self.ir.nodes@) + self.ir.set_work <= self.set_cost
        &&& self.ir.ranges@.len() <= set_lens(self.ir.nodes@)
        &&& self.ir.ref_groups@.len() <= self.ir.nodes@.len()
        &&& self.ir.refs_within()
    }

    /// `counted`, once a node of kind `k` and size `s` is added.
    spec fn ready(&self, k: IrKind, s: int) -> bool {
        &&& self.ir.nodes@.len() + 1 <= self.pending + s
        &&& set_lens(self.ir.nodes@) + set_len(k) + self.ir.set_work <= self.set_cost
        &&& self.ir.ranges@.len() <= set_lens(self.ir.nodes@) + set_len(k)
        &&& self.ir.ref_groups@.len() <= self.ir.nodes@.len() + 1
        &&& self.ir.refs_within()
        &&& ref_ok(k, self.ir.lookarounds, self.ir.ref_groups@.len() as int)
    }

    /// `self` is `before` with only the set-building state moved: the
    /// intervals stored, the work, the memo tables, and the set count,
    /// which grew by at least the work and is within its limit.
    spec fn sets_moved(&self, before: &Self) -> bool {
        &&& self.ir == (Ir { ranges: self.ir.ranges, set_work: self.ir.set_work, ..before.ir })
        &&& self.ast == before.ast
        &&& self.opts == before.opts
        &&& self.sizes == before.sizes
        &&& self.pending == before.pending
        &&& self.has_backref == before.has_backref
        &&& self.set_cost - self.ir.set_work >= before.set_cost - before.ir.set_work
        &&& self.set_cost <= self.opts.max_set_ranges
    }
}

/// The node `Lower::ast_node` gives for `id`.
spec fn ast_node_at(ast: &Ast, id: NodeId) -> ast::Node {
    if id < ast.nodes@.len() {
        ast.nodes@[id as int]
    } else {
        ast::Node { kind: NodeKind::Empty, start: 0, end: 0, parent: ast::NO_PARENT }
    }
}

/// The size of node `id`, 0 past the end.
spec fn size_at(sizes: Seq<u64>, id: u32) -> int {
    if id < sizes.len() {
        sizes[id as int] as int
    } else {
        0
    }
}

/// The sum of the sizes of the results `r`.
spec fn sum_sizes(sizes: Seq<u64>, r: Seq<u32>) -> int
    decreases r.len(),
{
    if r.len() == 0 {
        0
    } else {
        sum_sizes(sizes, r.drop_last()) + size_at(sizes, r.last())
    }
}

/// The results an `Exit(id)` takes: a list's length, or its body.
spec fn exit_arity(ast: &Ast, id: NodeId) -> int {
    if id < ast.nodes@.len() {
        match ast.nodes@[id as int].kind {
            NodeKind::Concat { len, .. } => len as int,
            NodeKind::Alt { len, .. } => len as int,
            _ => 1,
        }
    } else {
        1
    }
}

/// `Exit(id)` builds a node: `exit` takes its children's results and
/// leaves its own.
spec fn exits(ast: &Ast, id: NodeId) -> bool {
    &&& id < ast.nodes@.len()
    &&& match ast.nodes@[id as int].kind {
        NodeKind::Concat { .. } => true,
        NodeKind::Alt { .. } => true,
        NodeKind::Group { capture, .. } => capture is Some,
        NodeKind::Look { .. } => true,
        NodeKind::Repeat { .. } => true,
        _ => false,
    }
}

/// The results a task leaves when it is done, net: an `Enter` its node's
/// one, an `Exit` its own less its children's.
spec fn task_net(ast: &Ast, t: Task) -> int {
    match t {
        Task::Enter(..) => 1,
        Task::Exit(id) => 1 - exit_arity(ast, id),
    }
}

/// The results the tasks of `s` leave, net.
spec fn stack_net(ast: &Ast, s: Seq<Task>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        stack_net(ast, s.drop_last()) + task_net(ast, s.last())
    }
}

/// The walk's invariant: the results held and those the tasks will leave
/// make one, the root's; and below every `Exit` on the stack, the tasks
/// leave none, net, so that when it is popped, its children's results are
/// the latest ones.
spec fn walk_ok(ast: &Ast, s: Seq<Task>, results: int) -> bool {
    &&& results + stack_net(ast, s) == 1
    &&& exits_below(ast, s, s.len() as int)
}

/// `walk_ok`'s condition on every task below position `n`.
spec fn exits_below(ast: &Ast, s: Seq<Task>, n: int) -> bool {
    forall|j: int| 0 <= j < n ==> exit_ok(ast, #[trigger] s[j], s.take(j))
}

/// An `Exit` builds a node, and the tasks `below` it leave no results,
/// net.
spec fn exit_ok(ast: &Ast, t: Task, below: Seq<Task>) -> bool {
    match t {
        Task::Exit(id) => exits(ast, id) && stack_net(ast, below) <= 0,
        Task::Enter(..) => true,
    }
}

/// The walk's measure: a node to enter weighs b^(id + 1), an exit 1.
spec fn task_weight(t: Task, b: nat) -> nat {
    match t {
        Task::Enter(id, _) => pow(b as int, (id + 1) as nat) as nat,
        Task::Exit(_) => 1,
    }
}

spec fn walk_measure(s: Seq<Task>, b: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        walk_measure(s.drop_last(), b) + task_weight(s.last(), b)
    }
}

/// Pushing adds the weight pushed.
proof fn lemma_walk_push(s: Seq<Task>, t: Task, b: nat)
    ensures
        walk_measure(s.push(t), b) == walk_measure(s, b) + task_weight(t, b),
{
    assert(s.push(t).drop_last() =~= s);
}

/// A node to enter, b^(id + 1), outweighs an exit and `k` nodes of at
/// most b^id each, for `k` at most b - 2.
proof fn lemma_walk_step(b: nat, id: nat, k: nat)
    requires
        k + 2 <= b,
    ensures
        pow(b as int, id) >= 1,
        pow(b as int, id + 1) >= 1,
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
        pow(b as int, (c + 1) as nat) <= pow(b as int, id),
        pow(b as int, (c + 1) as nat) >= 1,
        (i + 1) * pow(b as int, id) == i * pow(b as int, id) + pow(b as int, id),
{
    lemma_pow_increases(b, (c + 1) as nat, id);
    lemma_pow_positive(b as int, (c + 1) as nat);
    assert((i + 1) * pow(b as int, id) == i * pow(b as int, id) + pow(b as int, id))
        by (nonlinear_arith);
}

/// Pushing adds the task's net results.
proof fn lemma_net_push(ast: &Ast, s: Seq<Task>, t: Task)
    ensures
        stack_net(ast, s.push(t)) == stack_net(ast, s) + task_net(ast, t),
{
    assert(s.push(t).drop_last() =~= s);
}

/// `exits_below` holds of a stack that agrees with one below `n`.
proof fn lemma_exits_prefix(ast: &Ast, s: Seq<Task>, t: Seq<Task>, n: int)
    requires
        0 <= n <= s.len(),
        n <= t.len(),
        exits_below(ast, s, n),
        forall|j: int| 0 <= j < n ==> s[j] == t[j],
    ensures
        exits_below(ast, t, n),
{
    assert forall|j: int| 0 <= j < n implies exit_ok(ast, #[trigger] t[j], t.take(j)) by {
        assert(s[j] == t[j]);
        assert(t.take(j) =~= s.take(j));
    }
}

/// An `Exit` popped: its node builds one, its children's results are
/// held, and once it has left its own the walk's invariant holds again.
proof fn lemma_walk_exit(ast: &Ast, s: Seq<Task>, id: NodeId, results: int)
    requires
        walk_ok(ast, s.push(Task::Exit(id)), results),
    ensures
        exits(ast, id),
        results >= exit_arity(ast, id),
        walk_ok(ast, s, results + 1 - exit_arity(ast, id)),
{
    let t = s.push(Task::Exit(id));
    lemma_net_push(ast, s, Task::Exit(id));
    assert(t[s.len() as int] == Task::Exit(id));
    assert(t.take(s.len() as int) =~= s);
    lemma_exits_prefix(ast, t, s, s.len() as int);
}

/// A leaf entered: its result held, the walk's invariant holds.
proof fn lemma_walk_leaf(ast: &Ast, s: Seq<Task>, id: NodeId, flags: u8, results: int)
    requires
        walk_ok(ast, s.push(Task::Enter(id, flags)), results),
    ensures
        walk_ok(ast, s, results + 1),
{
    let t = s.push(Task::Enter(id, flags));
    lemma_net_push(ast, s, Task::Enter(id, flags));
    lemma_exits_prefix(ast, t, s, s.len() as int);
}

/// A node entered and replaced by another to enter (its body).
proof fn lemma_walk_through(ast: &Ast, s: Seq<Task>, id: NodeId, flags: u8, c: NodeId, f: u8, results: int)
    requires
        walk_ok(ast, s.push(Task::Enter(id, flags)), results),
    ensures
        walk_ok(ast, s.push(Task::Enter(c, f)), results),
{
    let t = s.push(Task::Enter(id, flags));
    let u = s.push(Task::Enter(c, f));
    lemma_net_push(ast, s, Task::Enter(id, flags));
    lemma_net_push(ast, s, Task::Enter(c, f));
    lemma_exits_prefix(ast, t, u, s.len() as int);
    assert(!(u[s.len() as int] is Exit));
}

/// A node entered and replaced by its `Exit` and tasks to enter (its
/// children) that leave the results the `Exit` takes.
proof fn lemma_walk_entered(ast: &Ast, s: Seq<Task>, u: Seq<Task>, id: NodeId, flags: u8, results: int)
    requires
        walk_ok(ast, s.push(Task::Enter(id, flags)), results),
        results >= 0,
        exits(ast, id),
        u.len() > s.len(),
        forall|j: int| 0 <= j < s.len() ==> u[j] == s[j],
        u[s.len() as int] == Task::Exit(id),
        forall|j: int| s.len() < j < u.len() ==> (#[trigger] u[j]) is Enter,
        stack_net(ast, u) == stack_net(ast, s) + 1,
    ensures
        walk_ok(ast, u, results),
{
    let t = s.push(Task::Enter(id, flags));
    lemma_net_push(ast, s, Task::Enter(id, flags));
    lemma_exits_prefix(ast, t, u, s.len() as int);
    assert(u.take(s.len() as int) =~= s);
    assert forall|j: int| 0 <= j < u.len() implies exit_ok(ast, #[trigger] u[j], u.take(j)) by {
        if j > s.len() {
            assert(u[j] is Enter);
        } else if j == s.len() {
            assert(u.take(j) =~= s);
        }
    }
}

/// `ir_children_before` holds with a node added whose children come
/// before it.
proof fn lemma_ir_push_node(n0: Seq<IrNode>, n1: Seq<IrNode>, children: Seq<u32>)
    requires
        ir_children_before(n0, children),
        n1.len() == n0.len() + 1,
        forall|i: int| 0 <= i < n0.len() ==> n1[i] == n0[i],
        ir_kind_below(n1[n0.len() as int].kind, n0.len() as int, children),
    ensures
        ir_children_before(n1, children),
{
    assert forall|i: int| 0 <= i < n1.len() implies ir_kind_below(#[trigger] n1[i].kind, i, children) by {
        if i < n0.len() {
            assert(ir_kind_below(n0[i].kind, i, children));
        }
    }
}

/// `ir_repeats_ordered` holds with a node added whose bounds are in order
/// (P3b, the class check).
proof fn lemma_ir_push_ordered(n0: Seq<IrNode>, n1: Seq<IrNode>)
    requires
        ir_repeats_ordered(n0),
        n1.len() == n0.len() + 1,
        forall|i: int| 0 <= i < n0.len() ==> n1[i] == n0[i],
        ir_repeat_ordered(n1[n0.len() as int].kind),
    ensures
        ir_repeats_ordered(n1),
{
    assert forall|i: int| 0 <= i < n1.len() implies ir_repeat_ordered(#[trigger] n1[i].kind) by {
        if i < n0.len() {
            assert(ir_repeat_ordered(n0[i].kind));
        }
    }
}

/// `ir_children_before` holds of a list of children that grew.
proof fn lemma_ir_children_grow(nodes: Seq<IrNode>, c0: Seq<u32>, c1: Seq<u32>)
    requires
        ir_children_before(nodes, c0),
        c0.len() <= c1.len(),
        forall|j: int| 0 <= j < c0.len() ==> c1[j] == c0[j],
    ensures
        ir_children_before(nodes, c1),
{
    assert forall|i: int| 0 <= i < nodes.len() implies ir_kind_below(#[trigger] nodes[i].kind, i, c1) by {
        assert(ir_kind_below(nodes[i].kind, i, c0));
    }
}

/// The set count and the references with a node added.
proof fn lemma_nodes_push(nodes: Seq<IrNode>, node: IrNode, lookarounds: u32, ref_groups: int)
    ensures
        set_lens(nodes.push(node)) == set_lens(nodes) + set_len(node.kind),
        refs_ok(nodes, lookarounds, ref_groups) && ref_ok(node.kind, lookarounds, ref_groups)
            ==> refs_ok(nodes.push(node), lookarounds, ref_groups),
{
    assert(nodes.push(node).drop_last() =~= nodes);
    if refs_ok(nodes, lookarounds, ref_groups) && ref_ok(node.kind, lookarounds, ref_groups) {
        assert forall|i: int| 0 <= i < nodes.push(node).len() implies ref_ok(
            #[trigger] nodes.push(node)[i].kind,
            lookarounds,
            ref_groups,
        ) by {
            if i < nodes.len() {
                assert(ref_ok(nodes[i].kind, lookarounds, ref_groups));
            }
        }
    }
}

/// The references stay within tables that grew.
proof fn lemma_refs_grow(nodes: Seq<IrNode>, l0: u32, r0: int, l1: u32, r1: int)
    requires
        refs_ok(nodes, l0, r0),
        l0 <= l1,
        r0 <= r1,
    ensures
        refs_ok(nodes, l1, r1),
{
    assert forall|i: int| 0 <= i < nodes.len() implies ref_ok(#[trigger] nodes[i].kind, l1, r1) by {
        assert(ref_ok(nodes[i].kind, l0, r0));
    }
}

/// No results, no sizes.
proof fn lemma_sum_empty(sizes: Seq<u64>)
    ensures
        sum_sizes(sizes, Seq::<u32>::empty()) == 0,
{
}

/// A sum of sizes is not negative.
proof fn lemma_sum_nonneg(sizes: Seq<u64>, r: Seq<u32>)
    ensures
        sum_sizes(sizes, r) >= 0,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_sum_nonneg(sizes, r.drop_last());
    }
}

/// The results' sizes are unchanged by a size added past them.
proof fn lemma_sum_grow(sizes: Seq<u64>, s: u64, r: Seq<u32>, id: u32)
    requires
        forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] < sizes.len(),
        id == sizes.len(),
    ensures
        sum_sizes(sizes.push(s), r) == sum_sizes(sizes, r),
        sum_sizes(sizes.push(s), r.push(id)) == sum_sizes(sizes, r) + s,
    decreases r.len(),
{
    if r.len() > 0 {
        let d = r.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] < sizes.len() by {
            assert(d[i] == r[i]);
        }
        lemma_sum_grow(sizes, s, d, id);
        let x = r.last();
        assert(x == r[r.len() - 1]);
        assert(size_at(sizes.push(s), x) == size_at(sizes, x));
        assert(sum_sizes(sizes.push(s), r) == sum_sizes(sizes.push(s), d) + size_at(sizes.push(s), x));
        assert(sum_sizes(sizes, r) == sum_sizes(sizes, d) + size_at(sizes, x));
    } else {
        assert(sum_sizes(sizes.push(s), r) == 0);
    }
    let p = r.push(id);
    assert(p.drop_last() =~= r);
    assert(size_at(sizes.push(s), id) == s);
}

/// The sum splits at `k`.
proof fn lemma_sum_split(sizes: Seq<u64>, r: Seq<u32>, k: int)
    requires
        0 <= k <= r.len(),
    ensures
        sum_sizes(sizes, r) == sum_sizes(sizes, r.take(k)) + sum_sizes(sizes, r.skip(k)),
    decreases r.len(),
{
    if k == r.len() {
        assert(r.take(k) =~= r);
        assert(r.skip(k) =~= Seq::<u32>::empty());
    } else {
        lemma_sum_split(sizes, r.drop_last(), k);
        assert(r.drop_last().take(k) =~= r.take(k));
        assert(r.skip(k).drop_last() =~= r.drop_last().skip(k));
        assert(r.skip(k).last() == r.last());
    }
}

/// The sum of the first `t + 1` is the first `t`'s and the next one's.
proof fn lemma_sum_take(sizes: Seq<u64>, r: Seq<u32>, t: int)
    requires
        0 <= t < r.len(),
    ensures
        sum_sizes(sizes, r.take(t + 1)) == sum_sizes(sizes, r.take(t)) + size_at(sizes, r[t]),
        sum_sizes(sizes, r.take(t + 1)) <= sum_sizes(sizes, r),
{
    assert(r.take(t + 1).drop_last() =~= r.take(t));
    lemma_sum_split(sizes, r, t + 1);
    lemma_sum_nonneg(sizes, r.skip(t + 1));
}
} // verus!

#[cfg(test)]
mod tests;
