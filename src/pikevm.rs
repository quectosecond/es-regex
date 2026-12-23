//! L3: the NFA simulation that always fits (`ARCHITECTURE.md`, "L3").
//!
//! Two sparse sets over the NFA's instructions hold the threads alive at
//! the current boundary and at the next one; the input is read one code
//! point at a time, and a code point moves every thread on a set that holds
//! it into the epsilon closure of its successor. Assertions are decided in
//! the closure, at the boundary it is computed for, from the code points on
//! either side: the start and end of the input, a LineTerminator before or
//! after (`^` and `$` under `m`), and IsWordChar on both sides (`\b`,
//! `\B`), with ECMAScript's word characters, the 63 ASCII ones (no `i`
//! until stage E5). The search is unanchored: the start instruction joins
//! the threads at every boundary. It stops at the first boundary where a
//! thread reaches `Match`.
//!
//! **Steps.** The closure is a loop over an explicit stack, and an
//! instruction is pushed only when it enters the boundary's set, so each is
//! popped at most once per boundary; a step over a code point examines
//! each thread once. Counting a pop or an examination as one step, a run
//! over n code points with an NFA of L instructions takes at most
//! L·(n + 1) + L·n steps, and with L <= 2·E (`nfa.rs`) at most
//! **4·(E + 1)·(n + 1)** steps; each step is O(1) work but for a set test,
//! a binary search over that set's intervals. The tests count them
//! ([`Counter`]) and check the bound on adversarial patterns.
//!
//! **Scratch** is per call: two sparse sets and a stack, O(L) words, so a
//! compiled pattern is immutable and shared freely. No recursion; every
//! index is checked by `get`, and none can fail for an NFA that
//! [`Nfa::check`] accepted.
//!
//! **Lookarounds** (`look.rs`) are read like assertions: an
//! [`Inst::Look`] continues in the closure at a boundary if its
//! lookaround's row ([`Rows`]) holds there, read by the boundary's index.
//! A lookaround's own **pass** ([`pass`]) is the same simulation of its
//! body's NFA, the unanchored search (a new thread at every boundary, the
//! `Σ*` before the body) left to right for a lookbehind and right to left
//! for a lookahead (whose NFA is reversed), with two differences: it never
//! stops, and a closure goes on past `Match`, so that the threads at every
//! boundary are complete; and it records, at every boundary, whether a
//! closure there reached `Match`, which is the lookaround's truth there,
//! negated for a negative one. Each boundary's assertions and rows are
//! read with its absolute neighbours and index, whichever way the pass
//! reads. A pass takes at most L·(2n + 1) + (n + 1) steps for its NFA of L
//! instructions (its row's bits counted), within 4·(E + 1)·(n + 1) for
//! L <= 2·E.

use alloc::vec;
use alloc::vec::Vec;
use core::str::Chars;

use crate::ir::Assertion;
use crate::nfa::{set_contains, Inst, Nfa, Pc};

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::dfa::closing;
#[cfg(verus_keep_ghost)]
use crate::lang::{ah_at, assertion_holds, in_set, lh_at, pass_at, pass_read, pass_read_at, pcs};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// The truth values of the lookarounds a run reads (`look.rs`).
// Verus (P4): `holds` is proven, of every implementation, to read the rows
// as their specification gives them (`Rows::looks`, a ghost function of the
// trait, declared only under the verifier).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Rows {
    #[cfg(verus_keep_ghost)]
    verus! {
        /// Verus only (P4): whether lookaround `index` holds at boundary
        /// `at`, as a specification: the rows' meaning, which
        /// [`Rows::holds`] is proven to read. None holds unless an
        /// implementation says which.
        open spec fn looks(&self, index: u32, at: int) -> bool {
            false
        }
    }

    /// Whether lookaround `index` holds at boundary `at`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.looks(index, at as int),
    ))]
    fn holds(&self, index: u32, at: usize) -> bool;
}

/// The rows of a pattern without lookarounds: none is ever read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct NoRows;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Rows for NoRows {
    #[cfg(verus_keep_ghost)]
    verus! {
        /// Verus only (P4): no lookaround holds anywhere
        /// (`lang::no_rows`).
        open spec fn looks(&self, index: u32, at: int) -> bool {
            false
        }
    }

    #[inline(always)]
    fn holds(&self, _index: u32, _at: usize) -> bool {
        false
    }
}

/// Counts the steps of a run; the engine's runs count nothing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Counter {
    /// One step: an instruction popped in a closure, or a thread examined
    /// in a step over a code point.
    fn step(&mut self);
}

/// The counter of the engine's runs: no work at all.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct NoCount;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Counter for NoCount {
    #[inline(always)]
    fn step(&mut self) {}
}

/// The counter of the step-bound tests, and of the fuzz crate's bound
/// oracle (`fuzzing.rs`).
#[cfg(any(test, es_regex_fuzzing))]
#[derive(Debug, Default)]
pub(crate) struct Steps(pub(crate) u64);

#[cfg(any(test, es_regex_fuzzing))]
impl Counter for Steps {
    fn step(&mut self) {
        self.0 += 1;
    }
}

/// A set of instruction indices below a fixed capacity, with O(1) insert,
/// membership and clear (Briggs and Torczon's sparse set).
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct SparseSet {
    dense: Vec<Pc>,
    sparse: Vec<u32>,
    len: usize,
}

/// An empty set of capacity `capacity`.
// Verus (P1): a free function, where it was `SparseSet::new`: on an
// associated function without a receiver, `verus_spec`'s `ensures` makes
// this Verus report `cannot find function` (as smalti-json's `padded_new`).
// (P4): it holds no instruction, and has the invariant the set's
// operations keep (`SparseSet::sound`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.wf(),
        r.len == 0,
        r.cap() == capacity,
        r.sound(),
))]
fn sparse_set(capacity: usize) -> SparseSet {
    SparseSet {
        dense: vec![0; capacity],
        sparse: vec![0; capacity],
        len: 0,
    }
}

impl SparseSet {
    // Verus (P4): proven to say whether the set holds `pc`
    // (`SparseSet::list`): an instruction held has its place in `dense`
    // recorded in `sparse`, and a place below `len` that holds `pc` shows
    // it held. The closure's parameter and result types are written out,
    // for its postcondition.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            self.sound() ==> r == self.list().contains(pc),
    ))]
    fn contains(&self, pc: Pc) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            if self.sound() {
                lemma_sparse_contains(self.dense@, self.sparse@, self.len as int, pc);
            }
        }
        self.sparse.get(pc as usize).and_then(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r == if self.len <= self.dense@.len() && (*i as int) < self.len {
                        Some(&self.dense@[*i as int])
                    } else {
                        None::<&Pc>
                    },
            ))]
            |i: &u32| -> Option<&Pc> { self.dense.get(..self.len)?.get(*i as usize) },
        ) == Some(&pc)
    }

    /// Adds `pc`; false if it was there already (or is out of range, which
    /// a checked NFA never asks).
    // Verus (P1): it grows by one exactly when it says so, within its
    // capacity: what bounds a closure's work (`add_closure`).
    // (P4): for a set that has its invariant (`SparseSet::sound`), it says
    // whether an instruction below the capacity was missing, adds it last
    // if it was, and keeps the invariant. That there is room for it is the
    // pigeonhole: the instructions held are distinct and below the
    // capacity, and `pc` is none of them (`lemma_sparse_room`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).len == old(self).len + if r { 1int } else { 0int },
            old(self).sound() ==> final(self).sound(),
            old(self).sound() ==> final(self).list() == if r {
                old(self).list().push(pc)
            } else {
                old(self).list()
            },
            old(self).sound() && (pc as int) < old(self).cap() ==> r == !old(self).list().contains(pc),
    ))]
    fn insert(&mut self, pc: Pc) -> bool {
        if self.contains(pc) {
            return false;
        }
        // `len` < capacity: each index below the capacity enters once.
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.dense.len() == self.dense@.len());
            if self.sound() && (pc as int) < self.cap() {
                lemma_sparse_distinct(self.dense@, self.sparse@, self.len as int);
                lemma_sparse_room(self.list(), self.cap() as int, pc);
                lemma_sparse_room(self.list(), u32::MAX as int + 1, pc);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = *self; }
        let (Some(slot), Ok(i)) = (self.dense.get_mut(self.len), u32::try_from(self.len)) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.len < self.dense@.len()); }
        let Some(back) = self.sparse.get_mut(pc as usize) else {
            return false;
        };
        *slot = pc;
        *back = i;
        self.len += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            if before.sound() {
                lemma_sparse_insert(before.dense@, before.sparse@, before.len as int, pc);
                assert(self.dense@ == before.dense@.update(before.len as int, pc));
                assert(self.sparse@ == before.sparse@.update(pc as int, before.len as u32));
            }
        }
        true
    }

    // (P4): an empty set has the invariant, if the set had.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).wf(),
            final(self).len == 0,
            final(self).cap() == old(self).cap(),
            old(self).sound() ==> final(self).sound(),
    ))]
    fn clear(&mut self) {
        self.len = 0;
    }

    // (P4): the instructions held, in the order they entered.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r@.len() == self.len,
            r@ == self.list(),
    ))]
    fn as_slice(&self) -> &[Pc] {
        self.dense.get(..self.len).unwrap_or(&[])
    }
}

/// What the assertions see at a boundary: the code points on either side,
/// `None` at the start and the end of the input, and the boundary's index
/// (0 to n), at which the lookarounds' rows are read.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Boundary {
    before: Option<char>,
    after: Option<char>,
    at: usize,
}

/// LineTerminator (ECMA-262 §12.3): LF, CR, LS, PS.
// Verus (P4): proven to be the specification's (`lang::is_line_terminator`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == crate::lang::is_line_terminator(c),
))]
fn is_line_terminator(c: char) -> bool {
    matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}')
}

/// IsWordChar's test (§22.2.2.4.1) without `i`: the ASCII word characters.
// Verus (P4): proven to be the specification's (`lang::word_side`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == crate::lang::word_side(c),
))]
fn is_word(c: Option<char>) -> bool {
    matches!(c, Some('a'..='z' | 'A'..='Z' | '0'..='9' | '_'))
}

/// IsWordChar's test under `u` with `i`: WordCharacters holds U+017F and
/// U+212A as well (`set::WORD_IGNORE_CASE`).
// Verus (P4): proven to be the specification's (`lang::word_i_side`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == crate::lang::word_i_side(c),
))]
fn is_word_ignore_case(c: Option<char>) -> bool {
    is_word(c) || matches!(c, Some('\u{17F}' | '\u{212A}'))
}

impl Boundary {
    // Verus (P4): proven to decide an assertion as the specification does
    // (`lang::assertion_holds`, ECMA-262 §22.2.2.4), from the code points
    // on either side.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == crate::lang::assertion_holds(a, self.before, self.after),
    ))]
    fn holds(self, a: Assertion) -> bool {
        match a {
            Assertion::InputStart => self.before.is_none(),
            Assertion::InputEnd => self.after.is_none(),
            Assertion::LineStart => self.before.is_none_or(is_line_terminator),
            Assertion::LineEnd => self.after.is_none_or(is_line_terminator),
            Assertion::WordBoundary => is_word(self.before) != is_word(self.after),
            Assertion::NotWordBoundary => is_word(self.before) == is_word(self.after),
            Assertion::WordBoundaryIgnoreCase => {
                is_word_ignore_case(self.before) != is_word_ignore_case(self.after)
            }
            Assertion::NotWordBoundaryIgnoreCase => {
                is_word_ignore_case(self.before) == is_word_ignore_case(self.after)
            }
        }
    }
}

/// Adds the epsilon closure of `pc` at boundary `b` to `set`, reading the
/// lookarounds' `rows`; true if it reaches `Match`. With `STOP`, it stops
/// there (the run is over); without, it goes on, so that `set` holds the
/// whole closure (a pass, which goes on to the next boundary).
// Verus (P1): it returns, as every instruction is pushed only when it
// enters `set`, which holds at most its capacity, and `set` only grows.
// (P2): `steps`, the ghost counter of `count.step()`, grows by at most
// what `set` grows: an instruction is popped only after it was pushed.
// (P4): for the NFA of a validated pattern and a set that holds the closure
// at `b` of the instructions `seeds` (`l3_set`), the set then holds the
// closure of `seeds` and `pc` (`Nfa::closure`, `lang.rs`), unless the
// closure stopped at `Match`; it says true only if that closure holds
// `Match`, and, if it says false, adds no `Match` (`l3_closed`). The
// worklist's invariant is the DFA's closures' (`dfa::closing`): the set is
// the instructions seen, and those neither on the stack nor being expanded
// have their successors in the set.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(steps): Tracked<&mut nat>, Ghost(seeds): Ghost<ISet<Pc>>
    requires
        old(set).wf(),
        old(stack)@.len() == 0,
    ensures
        final(set).wf(),
        final(set).cap() == old(set).cap(),
        old(set).len <= final(set).len,
        final(stack)@.len() == 0,
        *final(steps) <= *old(steps) + (final(set).len - old(set).len),
        l3_set(nfa, old(set), b, rows, seeds) && nfa.has(pc) ==> l3_closed(
            nfa,
            old(set),
            final(set),
            b,
            rows,
            seeds.insert(pc),
            STOP,
            r,
        ),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn add_closure<C: Counter, R: Rows, const STOP: bool>(
    nfa: &Nfa,
    set: &mut SparseSet,
    stack: &mut Vec<Pc>,
    pc: Pc,
    b: Boundary,
    rows: &R,
    count: &mut C,
) -> bool {
    let mut matched = false;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost len0 = set.len; let ghost cap = set.cap(); let ghost s0: nat = *steps; }
    // Verus (P4): the closure in progress (`l3_closing`), of `seeds` and
    // `pc` at the boundary. `done` are the instructions expanded, at first
    // all that the set held, which are a closure already; `l0` and `k0`
    // are the set's list and the stack before a visit, `st` the stack at
    // the loop's head.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ok = l3_set(nfa, set, b, rows, seeds) && nfa.has(pc);
        let ghost ah = b_ah(b);
        let ghost lh = b_lh(rows, b);
        let ghost pc0 = pc;
        let ghost pcs0 = set.pcs();
        let ghost mut done = set.pcs();
        let ghost mut l0 = set.list();
        let ghost mut k0 = stack@;
        let ghost mut st = stack@;
        let ghost mut was = false;
    }
    if set.insert(pc) {
        stack.push(pc);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if ok {
            lemma_l3_start(*nfa, ah, lh, seeds, pc0, l0);
            assert(stack@ =~= pushed(l0, Seq::empty(), pc0));
        }
        st = stack@;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            set.wf(),
            set.cap() == cap,
            len0 <= set.len,
            stack@.len() <= set.len - len0,
            *steps + stack@.len() <= s0 + (set.len - len0),
            st == stack@,
            ok ==> set.sound(),
            ok ==> l3_closing(*nfa, ah, lh, seeds, pc0, pcs0, set.list(), stack@, done, None, matched),
        decreases set.cap() - set.len + stack@.len(),
    ))]
    while let Some(pc) = stack.pop() {
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_l3_pop(*nfa, ah, lh, seeds, pc0, pcs0, set.list(), st, done, matched);
                assert(stack@ =~= st.drop_last());
            }
            was = matched;
        }
        count.step();
        #[cfg(verus_keep_ghost)]
        proof! { *steps = *steps + 1; }
        match nfa.insts.get(pc as usize) {
            Some(&Inst::Split(x, y)) => {
                #[cfg(verus_keep_ghost)]
                proof! { l0 = set.list(); k0 = stack@; }
                if set.insert(x) {
                    stack.push(x);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if ok {
                        lemma_l3_visit(*nfa, ah, lh, seeds, pc0, pcs0, l0, k0, done, pc, matched, x);
                    }
                    l0 = set.list();
                    k0 = stack@;
                }
                if set.insert(y) {
                    stack.push(y);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if ok {
                        lemma_l3_visit(*nfa, ah, lh, seeds, pc0, pcs0, l0, k0, done, pc, matched, y);
                    }
                }
            }
            Some(&Inst::Assert(a, next)) => {
                #[cfg(verus_keep_ghost)]
                proof! { l0 = set.list(); k0 = stack@; }
                if b.holds(a) && set.insert(next) {
                    stack.push(next);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if ok && ah.contains(a) {
                        lemma_l3_visit(*nfa, ah, lh, seeds, pc0, pcs0, l0, k0, done, pc, matched, next);
                    }
                }
            }
            Some(&Inst::Look { index, next }) => {
                #[cfg(verus_keep_ghost)]
                proof! { l0 = set.list(); k0 = stack@; }
                if rows.holds(index, b.at) && set.insert(next) {
                    stack.push(next);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if ok && lh.contains(index) {
                        lemma_l3_visit(*nfa, ah, lh, seeds, pc0, pcs0, l0, k0, done, pc, matched, next);
                    }
                }
            }
            Some(Inst::Match) => {
                if STOP {
                    stack.clear();
                    // Verus (P4): the `Match` popped is an instruction of
                    // the closure.
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if ok {
                            assert(nfa.is_match(pc));
                        }
                    }
                    return true;
                }
                matched = true;
            }
            // A thread waiting for a code point, kept in the set.
            Some(Inst::Set { .. }) | None => {}
        }
        // Verus (P4): every step in place from the instruction popped
        // leads into the set, so it is expanded.
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_l3_done(*nfa, ah, lh, seeds, pc0, pcs0, set.list(), stack@, done, pc, was, matched);
            }
            done = done.insert(pc);
            st = stack@;
        }
    }
    // Verus (P4): with the stack empty, the set holds the closure.
    #[cfg(verus_keep_ghost)]
    proof! {
        if ok {
            lemma_l3_end(*nfa, ah, lh, seeds, pc0, pcs0, set.list(), stack@, done, matched);
        }
    }
    matched
}

/// Whether the NFA matches anywhere in `haystack`.
// Verus (P4): for the NFA of a validated pattern, the answer is the
// specification's: whether the NFA matches somewhere in the string
// (`Nfa::matches`, `lang.rs`), no lookaround's row holding.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        nfa.wf() ==> r == nfa.matches(haystack@, crate::lang::no_rows()),
))]
pub(crate) fn is_match(nfa: &Nfa, haystack: &str) -> bool {
    // Verus (P2): a ghost counter of its own, which nothing reads.
    #[cfg(verus_keep_ghost)]
    proof_decl! { let tracked mut steps: nat = 0nat; }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut steps));
    run(nfa, haystack, &mut NoCount)
}

/// [`is_match`], with its steps counted by `count`.
// Verus (P2): at most L·(2n + 1) steps for an NFA of L instructions on n
// code points, so at most 4·(E + 1)·(n + 1) for any E with L <= 2·E, which
// `Nfa::check` establishes for the pattern's E (`l3_bound`).
// (P4): as `is_match`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(steps): Tracked<&mut nat>
    ensures
        l3_bound(*old(steps), *final(steps), nfa.insts@.len(), haystack@.len(), 0),
        nfa.wf() ==> r == nfa.matches(haystack@, crate::lang::no_rows()),
))]
pub(crate) fn run<C: Counter>(nfa: &Nfa, haystack: &str, count: &mut C) -> bool {
    // Verus (P4): the rows of `NoRows` are the specification's rows of
    // which none holds.
    #[cfg(verus_keep_ghost)]
    proof! { assert(rows_fn(&NoRows) =~= crate::lang::no_rows()); }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *steps));
    run_rows(nfa, haystack, &NoRows, count)
}

/// [`run`] for an NFA that reads the lookarounds' `rows`: the main pass of
/// a pattern with lookarounds.
// Verus (P2): as `run`.
// (P4): for the NFA of a validated pattern, the answer is whether the NFA
// matches somewhere in the string with the lookarounds holding as the rows
// say (`Nfa::matches` on `rows_fn`): the unanchored search's threads
// decide it (`Nfa::lemma_threads_match`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(steps): Tracked<&mut nat>
    ensures
        l3_bound(*old(steps), *final(steps), nfa.insts@.len(), haystack@.len(), 0),
        nfa.wf() ==> r == nfa.matches(haystack@, rows_fn(rows)),
))]
pub(crate) fn run_rows<C: Counter, R: Rows>(
    nfa: &Nfa,
    haystack: &str,
    rows: &R,
    count: &mut C,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_l3_bound(nfa.insts@.len(), haystack@.len(), 0);
        nfa.lemma_threads_match(haystack@, rows_fn(rows));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *steps));
    search(nfa, haystack, rows, false, count)
}

/// [`run_rows`] anchored at the input's start: whether the NFA matches some
/// prefix of `haystack` (`s[0..j]` for some j). The only thread starts at
/// boundary 0, so the run stops as soon as none is left: a lookahead
/// consulted only at boundary 0 (`look.rs`).
// Verus (P2): as `run`.
// (P4): for the NFA of a validated pattern, the answer is whether the NFA
// accepts the string from its start to some boundary (`prefix_match`):
// the threads started at the first boundary decide it
// (`Nfa::lemma_threads_match_prefix`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(steps): Tracked<&mut nat>
    ensures
        l3_bound(*old(steps), *final(steps), nfa.insts@.len(), haystack@.len(), 0),
        nfa.wf() ==> r == prefix_match(nfa, haystack@, rows_fn(rows)),
))]
pub(crate) fn run_anchored_rows<C: Counter, R: Rows>(
    nfa: &Nfa,
    haystack: &str,
    rows: &R,
    count: &mut C,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_l3_bound(nfa.insts@.len(), haystack@.len(), 0);
        nfa.lemma_threads_match_prefix(haystack@, rows_fn(rows));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *steps));
    search(nfa, haystack, rows, true, count)
}

/// The search: from every boundary, or from boundary 0 only if
/// `anchored`.
// Verus (P1): every boundary reads one code point, and the index of a
// boundary counts them, so it cannot overflow (`trusted::axiom_str_len`).
// (P2): at most L steps a boundary for the closures, each instruction
// entering a boundary's set once, and at most L a step over a code
// point, a thread examined: L·(2n + 1) in all on n code points.
// (P4): for the NFA of a validated pattern, the answer is whether the
// specification's threads (`Nfa::threads`, `lang.rs`) hold `Match` at some
// boundary (`threads_match`). At the head of the loop the set holds the
// closure of the instructions that arrived at the boundary (`searching`);
// with the start instruction it holds the boundary's threads
// (`threaded`); and the step over a code point builds the closure of
// what arrives at the next boundary, thread by thread (`stepping`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(steps): Tracked<&mut nat>
    ensures
        *final(steps) <= *old(steps) + nfa.insts@.len() * (2 * haystack@.len() + 1),
        nfa.wf() ==> r == threads_match(nfa, haystack@, rows_fn(rows), !anchored),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn search<C: Counter, R: Rows>(
    nfa: &Nfa,
    haystack: &str,
    rows: &R,
    anchored: bool,
    count: &mut C,
) -> bool {
    let n = nfa.len();
    let mut current = sparse_set(n);
    let mut next = sparse_set(n);
    // Each instruction is pushed at most once per closure (when it enters
    // the boundary's set), so the stack never holds more than `n`.
    let mut stack: Vec<Pc> = Vec::with_capacity(n);
    let mut chars = haystack.chars();
    let mut before: Option<char> = None;
    let mut at: Option<char> = chars.next();
    let mut index = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! { crate::trusted::axiom_str_len(haystack); }
    // Verus (P2): the steps before this call, and the budget of the
    // boundaries passed, 2·L each.
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s0: nat = *steps; let ghost mut bud: nat = s0; }
    // Verus (P4): the text and the search the specification's threads are
    // of; `set0` is a set before a closure adds to it, `rest0` the text
    // not yet read before a code point is.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ok = nfa.wf();
        let ghost text = haystack@;
        let ghost un = !anchored;
        let ghost looks = rows_fn(rows);
        let ghost mut set0 = current;
        let ghost mut rest0 = chars.remaining();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if ok {
            lemma_search_start(nfa, text, rows, un, current, at, chars.remaining());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            current.wf(),
            next.wf(),
            current.cap() == n,
            next.cap() == n,
            stack@.len() == 0,
            index + chars.remaining().len() + (if at is Some { 1int } else { 0int })
                == haystack@.len(),
            bud == s0 + 2 * n * index,
            *steps <= bud + current.len,
            ok ==> next.sound(),
            ok ==> searching(nfa, text, rows, un, index as nat, current, before, at, chars.remaining()),
        decreases haystack@.len() - index,
    ))]
    loop {
        // The boundary between `before` and `at`: a new thread starts here
        // (the unanchored search), joining those that arrived; anchored,
        // at the first boundary only.
        let b = Boundary {
            before,
            after: at,
            at: index,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            set0 = current;
            if ok {
                lemma_search_at(nfa, text, rows, un, index as nat, current, before, at, chars.remaining());
            }
        }
        if (!anchored || index == 0) && {
            #[cfg(verus_keep_ghost)]
            proof_with!(
                Tracked(&mut *steps),
                Ghost(arrived(nfa, text, looks, un, index as nat))
            );
            add_closure::<C, R, true>(nfa, &mut current, &mut stack, nfa.start, b, rows, count)
        } {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_l3_search(*steps, s0, n as nat, index as nat, current.len as nat, haystack@.len());
                if ok {
                    lemma_search_seeded(nfa, text, rows, un, index as nat, set0, current, before, at, chars.remaining(), true);
                }
            }
            return true;
        }
        // Verus (P4): the set holds the boundary's threads, without
        // `Match`.
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_search_seeded(nfa, text, rows, un, index as nat, set0, current, before, at, chars.remaining(), false);
            }
        }
        if anchored && current.as_slice().is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_l3_search(*steps, s0, n as nat, index as nat, current.len as nat, haystack@.len());
                if ok {
                    lemma_search_dead(nfa, text, rows, index as nat, current, before, at, chars.remaining());
                }
            }
            return false;
        }
        let Some(c) = at else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_l3_search(*steps, s0, n as nat, index as nat, current.len as nat, haystack@.len());
                if ok {
                    lemma_search_end(nfa, text, rows, un, index as nat, current, before, chars.remaining());
                }
            }
            return false;
        };
        // Step over `c` to the next boundary.
        #[cfg(verus_keep_ghost)]
        proof! { rest0 = chars.remaining(); }
        let after = chars.next();
        index += 1;
        #[cfg(verus_keep_ghost)]
        proof! { lemma_double_succ(n as nat, index - 1); bud = (bud + 2 * n) as nat; }
        let nb = Boundary {
            before: Some(c),
            after,
            at: index,
        };
        next.clear();
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_step_start(
                    nfa,
                    text,
                    rows,
                    un,
                    (index - 1) as nat,
                    current,
                    before,
                    c,
                    rest0,
                    next,
                    after,
                    chars.remaining(),
                );
                crate::trusted::axiom_char_code();
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                next.wf(),
                next.cap() == n,
                stack@.len() == 0,
                it.seq().len() == current.len,
                *steps + 2 * n <= bud + current.len + it.index() + next.len,
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == current.list()[q],
                ok ==> stepping(nfa, text, rows, un, (index - 1) as nat, current.list(), it.index() as int, next),
        ))]
        for &pc in current.as_slice() {
            // Verus (P4): the thread examined is an instruction as the
            // validator checked it, a `Set` with its intervals in order.
            #[cfg(verus_keep_ghost)]
            proof! {
                set0 = next;
                if ok {
                    lemma_step_at(nfa, text, rows, un, (index - 1) as nat, current.list(), it.index() as int, next);
                }
            }
            count.step();
            #[cfg(verus_keep_ghost)]
            proof! { *steps = *steps + 1; }
            if let Some(&Inst::Set {
                first,
                len,
                next: to,
            }) = nfa.insts.get(pc as usize)
            {
                if set_contains(nfa.set(first, len), u32::from(c)) && {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(
                        Tracked(&mut *steps),
                        Ghost(nfa.moved(pcs(current.list().subrange(0, it.index() as int)), c))
                    );
                    add_closure::<C, R, true>(nfa, &mut next, &mut stack, to, nb, rows, count)
                } {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_l3_search(*steps, s0, n as nat, index as nat, next.len as nat, haystack@.len());
                        if ok {
                            lemma_step_moved(
                                nfa,
                                text,
                                rows,
                                un,
                                (index - 1) as nat,
                                current.list(),
                                it.index() as int,
                                set0,
                                next,
                                true,
                            );
                        }
                    }
                    return true;
                }
            }
            // Verus (P4): the next set holds the closure of what the
            // threads examined step to.
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_step_moved(
                        nfa,
                        text,
                        rows,
                        un,
                        (index - 1) as nat,
                        current.list(),
                        it.index() as int,
                        set0,
                        next,
                        false,
                    );
                }
            }
        }
        // Verus (P4): every thread examined: the next set holds the
        // closure of all that arrive at the next boundary.
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_step_end(nfa, text, rows, un, (index - 1) as nat, current.list(), next, c, after, chars.remaining());
            }
        }
        core::mem::swap(&mut current, &mut next);
        before = Some(c);
        at = after;
    }
}

/// Sets bit `at` of a row of words.
// Verus (P4): the row then has bit `at`, if it holds it, and every other
// bit as it was (`row_bit`).
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int| #[trigger] row_bit(final(row)@, i)
            == (row_bit(old(row)@, i) || (i == at && at / 64 < old(row)@.len())),
))]
pub(crate) fn set_bit(row: &mut [u64], at: usize) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost row0 = row@; }
    if let Some(w) = row.get_mut(at / 64) {
        *w |= 1 << (at % 64);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| #[trigger] row_bit(row@, i)
            == (row_bit(row0, i) || (i == at && at / 64 < row0.len())) by {
            if 0 <= i && at / 64 < row0.len() && i / 64 == at / 64 {
                lemma_bit_set(row0[at as int / 64], at % 64, (i % 64) as usize);
            }
        }
    }
}

/// The next code point in the order a pass reads them: from the front, or
/// from the back with `REV` (right to left), as `chars.rev()` reads them.
// Verus (P1): `Rev<Chars>` has no specification in this Verus's vstd
// (`Chars` has no double-ended one), so a pass reads `Chars` itself, its
// direction a constant (METRICS.md, P1).
// (P4): which code point it gives, and which it leaves (`read_of`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (*old(chars)).remaining().len() > 0 ==> r is Some
            && (*final(chars)).remaining().len() == (*old(chars)).remaining().len() - 1,
        (*old(chars)).remaining().len() == 0 ==> r is None
            && (*final(chars)).remaining().len() == 0,
        read_of(REV, (*old(chars)).remaining(), r, (*final(chars)).remaining()),
))]
#[inline(always)]
pub(crate) fn read<const REV: bool>(chars: &mut Chars<'_>) -> Option<char> {
    if REV {
        chars.next_back()
    } else {
        chars.next()
    }
}

/// A lookaround's pass on L3: the simulation of its body's NFA over the
/// `n` code points of `haystack`, right to left if `reverse` (a lookahead,
/// whose NFA is reversed) and left to right otherwise, reading the inner
/// lookarounds' `rows`; at every boundary `at` from 0 to n, bit `at` of
/// `out` is set if a closure there reaches `Match`, or, if `negative`, if
/// none does (`out` is clear on entry and holds at least n + 1 bits).
#[allow(clippy::too_many_arguments)]
// Verus (P2): at most L·(2n + 1) + n + 1 steps, one more a boundary than a
// search, so at most 4·(E + 1)·(n + 1) for any E with L <= 2·E
// (`l3_bound`).
// (P4): for the NFA of a validated pattern, `n` the string's length where
// it is read right to left, and a row with a bit for every boundary, the
// bit of each boundary is then set where the lookaround holds there by
// its body's NFA (`pass_row`: the NFA, read in the pass's direction,
// accepts the string from some boundary to that one, or from none if
// `negative`), and every other bit is as it was. The threads at each
// boundary decide it (`Nfa::lemma_pass_threads`, `lang.rs`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Tracked(steps): Tracked<&mut nat>
    ensures
        l3_bound(*old(steps), *final(steps), nfa.insts@.len(), haystack@.len(), haystack@.len() + 1),
        final(out)@.len() == old(out)@.len(),
        pass_asks(nfa, haystack@, n, reverse, old(out)@) ==> forall|at: int| #[trigger]
            row_bit(final(out)@, at) == (row_bit(old(out)@, at) || (0 <= at <= haystack@.len()
                && pass_row(nfa, haystack@, rows_fn(rows), reverse, negative, at))),
))]
pub(crate) fn pass<C: Counter, R: Rows>(
    nfa: &Nfa,
    haystack: &str,
    n: usize,
    reverse: bool,
    negative: bool,
    rows: &R,
    out: &mut [u64],
    count: &mut C,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_l3_bound(nfa.insts@.len(), haystack@.len(), haystack@.len() + 1);
        crate::trusted::axiom_str_len(haystack);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost out0 = out@; }
    if reverse {
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(haystack@), Tracked(&mut *steps)))]
        pass_over::<C, R, true>(nfa, haystack.chars(), n, true, negative, rows, out, count);
    } else {
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(haystack@), Tracked(&mut *steps)))]
        pass_over::<C, R, false>(nfa, haystack.chars(), n, false, negative, rows, out, count);
    }
    // Verus (P4): the threads at each boundary hold `Match` exactly when
    // the NFA accepts to that boundary.
    #[cfg(verus_keep_ghost)]
    proof! {
        if pass_asks(nfa, haystack@, n, reverse, out0) {
            let text = haystack@;
            let looks = rows_fn(rows);
            assert forall|at: int| #[trigger] row_bit(out@, at) == (row_bit(out0, at) || (0 <= at <= text.len()
                && pass_row(nfa, text, looks, reverse, negative, at))) by {
                if 0 <= at <= text.len() {
                    nfa.lemma_pass_threads(text, looks, reverse, pass_read_at(text, reverse, at));
                }
            }
        }
    }
}

/// [`pass`] over the code points in the order the pass reads them: right
/// to left with `REV` (and `reverse`, which is `REV`).
// Verus (P1): as `search`, over `text`, the code points of `chars`; the
// index of a boundary saturates, so it cannot overflow whatever `n` is.
// (P2): as `search`, and one step a boundary besides.
// (P4): under what `pass_ok` asks, the row then holds, at every boundary,
// whether the specification's threads there (`Nfa::pass_threads`,
// `lang.rs`) hold `Match`, or do not if `negative` (`rows_written`). At
// the head of the loop the set holds the closure of the instructions
// that arrived at the boundary and `matched` says whether it holds
// `Match` (`passing`); with the start instruction it holds the
// boundary's threads (`pass_threaded`); the step builds the closure of
// what arrives at the next boundary, thread by thread (`pass_stepping`).
// The closure that makes a boundary is given its parameter and result
// types, for its postcondition.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(text): Ghost<Seq<char>>, Tracked(steps): Tracked<&mut nat>
    requires
        chars.remaining() == text,
    ensures
        *final(steps) <= *old(steps) + nfa.insts@.len() * (2 * text.len() + 1) + text.len() + 1,
        final(out)@.len() == old(out)@.len(),
        pass_ok(nfa, text, n, reverse, REV, old(out)@) ==> rows_written(
            nfa,
            text,
            rows_fn(rows),
            REV,
            negative,
            old(out)@,
            final(out)@,
            text.len() + 1,
        ),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn pass_over<C: Counter, R: Rows, const REV: bool>(
    nfa: &Nfa,
    mut chars: Chars<'_>,
    n: usize,
    reverse: bool,
    negative: bool,
    rows: &R,
    out: &mut [u64],
    count: &mut C,
) {
    let len = nfa.len();
    let mut current = sparse_set(len);
    let mut next = sparse_set(len);
    let mut stack: Vec<Pc> = Vec::with_capacity(len);
    // The boundary in the order read: the code point read last (`None` at
    // the first boundary read), the one to read next (`None` at the last),
    // and the boundary's index, counted down from n when reading right to
    // left.
    let mut prev: Option<char> = None;
    let mut ahead: Option<char> = read::<REV>(&mut chars);
    let mut index = if reverse { n } else { 0 };
    // Whether a closure at the current boundary has reached `Match`.
    let mut matched = false;
    // Verus (P4): the closure in a block, where an attribute may stand, and
    // its result's type written out, so that it carries a postcondition.
    let boundary = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                r == (if reverse {
                    Boundary { before: ahead, after: prev, at }
                } else {
                    Boundary { before: prev, after: ahead, at }
                }),
        ))]
        |prev: Option<char>, ahead: Option<char>, at: usize| -> Boundary {
            if reverse {
                Boundary {
                    before: ahead,
                    after: prev,
                    at,
                }
            } else {
                Boundary {
                    before: prev,
                    after: ahead,
                    at,
                }
            }
        }
    };
    // Verus (P1): the code points read so far; (P2) the steps before this
    // call, and the budget of the boundaries passed, 2·L + 1 each.
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut done: int = 0; let ghost s0: nat = *steps; let ghost mut bud: nat = s0; }
    // Verus (P4): the row given and the rows read; `set0` and `m0` are a
    // set and the flag before a closure adds to them, `out1` the row
    // before a bit is set, `rest0` and `index0` the text not yet read and
    // the boundary's index before a code point is.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = out@;
        let ghost ok = pass_ok(nfa, text, n, reverse, REV, out@);
        let ghost looks = rows_fn(rows);
        let ghost mut set0 = current;
        let ghost mut m0 = matched;
        let ghost mut out1 = out@;
        let ghost mut rest0 = chars.remaining();
        let ghost mut index0 = index;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if ok {
            lemma_pass_start(nfa, text, rows, REV, current, ahead, chars.remaining(), index);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            current.wf(),
            next.wf(),
            current.cap() == len,
            next.cap() == len,
            stack@.len() == 0,
            0 <= done,
            done + chars.remaining().len() + (if ahead is Some { 1int } else { 0int })
                == text.len(),
            bud == s0 + (2 * len + 1) * done,
            *steps <= bud + current.len,
            out@.len() == out0.len(),
            ok ==> next.sound(),
            ok ==> passing(nfa, text, rows, REV, done as nat, current, matched, prev, ahead, chars.remaining(), index),
            ok ==> rows_written(nfa, text, looks, REV, negative, out0, out@, done as nat),
        decreases text.len() - done,
    ))]
    loop {
        let b = boundary(prev, ahead, index);
        #[cfg(verus_keep_ghost)]
        proof! {
            set0 = current;
            m0 = matched;
            if ok {
                lemma_pass_here(nfa, text, rows, REV, done as nat, current, matched, prev, ahead, chars.remaining(), index);
            }
        }
        // A new thread here (the `Σ*` before the body), joining those
        // that arrived.
        matched |= {
            #[cfg(verus_keep_ghost)]
            proof_with!(
                Tracked(&mut *steps),
                Ghost(pass_arrived(nfa, text, looks, REV, done as nat))
            );
            add_closure::<C, R, false>(nfa, &mut current, &mut stack, nfa.start, b, rows, count)
        };
        // Verus (P4): the set holds the boundary's threads, and `matched`
        // says whether they hold `Match`.
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_pass_seeded(nfa, text, rows, REV, done as nat, set0, current, m0, matched, prev, ahead, chars.remaining(), index);
            }
            out1 = out@;
        }
        count.step();
        #[cfg(verus_keep_ghost)]
        proof! { *steps = *steps + 1; }
        if matched != negative {
            set_bit(out, index);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_pass_bit(nfa, text, rows, REV, negative, done as nat, current, matched, prev, ahead, chars.remaining(), index, out0, out1, out@);
            }
        }
        let Some(c) = ahead else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_l3_pass(*steps, s0, len as nat, done as nat, current.len as nat, text.len());
                if ok {
                    lemma_pass_end(nfa, text, rows, REV, negative, done as nat, current, matched, prev, chars.remaining(), index, out0, out@);
                }
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! { rest0 = chars.remaining(); index0 = index; }
        let following = read::<REV>(&mut chars);
        index = if reverse {
            index.saturating_sub(1)
        } else {
            index.saturating_add(1)
        };
        let nb = boundary(Some(c), following, index);
        next.clear();
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_pass_step_start(
                    nfa,
                    text,
                    rows,
                    REV,
                    done as nat,
                    current,
                    matched,
                    prev,
                    c,
                    rest0,
                    index0,
                    next,
                    following,
                    chars.remaining(),
                    index,
                );
                crate::trusted::axiom_char_code();
            }
        }
        matched = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                next.wf(),
                next.cap() == len,
                stack@.len() == 0,
                it.seq().len() == current.len,
                *steps <= bud + 1 + current.len + it.index() + next.len,
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == current.list()[q],
                ok ==> pass_stepping(nfa, text, rows, REV, done as nat, current.list(), it.index() as int, next, matched),
        ))]
        for &pc in current.as_slice() {
            // Verus (P4): the thread examined is an instruction as the
            // validator checked it, a `Set` with its intervals in order.
            #[cfg(verus_keep_ghost)]
            proof! {
                set0 = next;
                m0 = matched;
                if ok {
                    lemma_pass_step_at(nfa, text, rows, REV, done as nat, current.list(), it.index() as int, next, matched);
                }
            }
            count.step();
            #[cfg(verus_keep_ghost)]
            proof! { *steps = *steps + 1; }
            if let Some(&Inst::Set {
                first,
                len,
                next: to,
            }) = nfa.insts.get(pc as usize)
            {
                if set_contains(nfa.set(first, len), u32::from(c)) {
                    matched |= {
                        #[cfg(verus_keep_ghost)]
                        proof_with!(
                            Tracked(&mut *steps),
                            Ghost(nfa.moved(pcs(current.list().subrange(0, it.index() as int)), c))
                        );
                        add_closure::<C, R, false>(nfa, &mut next, &mut stack, to, nb, rows, count)
                    };
                }
            }
            // Verus (P4): the next set holds the closure of what the
            // threads examined step to.
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_pass_step_moved(
                        nfa,
                        text,
                        rows,
                        REV,
                        done as nat,
                        current.list(),
                        it.index() as int,
                        set0,
                        next,
                        m0,
                        matched,
                    );
                }
            }
        }
        // Verus (P4): every thread examined: the next set holds the
        // closure of all that arrive at the next boundary.
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_pass_step_end(nfa, text, rows, REV, done as nat, current.list(), next, matched, c, following, chars.remaining(), index);
            }
        }
        core::mem::swap(&mut current, &mut next);
        prev = Some(c);
        ahead = following;
        #[cfg(verus_keep_ghost)]
        proof! { lemma_double_succ_plus(len as nat, done); done = done + 1; bud = (bud + 2 * len + 1) as nat; }
    }
}

// Verus only (P1): the sparse set's invariant, erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl SparseSet {
    /// `len` within the capacity.
    spec fn wf(&self) -> bool {
        self.len <= self.dense@.len()
    }

    /// The capacity: how many instructions the set can hold.
    spec fn cap(&self) -> nat {
        self.dense@.len()
    }

    /// (P4) The instructions the set holds, in the order they entered.
    spec fn list(&self) -> Seq<Pc> {
        self.dense@.subrange(0, self.len as int)
    }

    /// (P4) The instructions the set holds.
    spec fn pcs(&self) -> ISet<Pc> {
        pcs(self.list())
    }

    /// (P4) The set's invariant, which makes its answers the list's: every
    /// instruction held is below the capacity, and `sparse` gives its
    /// place in `dense`.
    spec fn sound(&self) -> bool {
        &&& self.len <= self.dense@.len()
        &&& sparse_ok(self.dense@, self.sparse@, self.len as int)
    }
}

/// (P4) A sparse set's invariant over its two tables, the first `len`
/// places of `dense` held: each instruction held is below the capacity,
/// and `sparse` gives its place.
spec fn sparse_ok(dense: Seq<Pc>, sparse: Seq<u32>, len: int) -> bool {
    &&& sparse.len() == dense.len()
    &&& forall|i: int|
        0 <= i < len ==> (#[trigger] dense[i] as int) < dense.len() && sparse[dense[i] as int] == i
}

/// (P4) What `SparseSet::contains` reads decides membership: `pc` is held
/// exactly when it is below the capacity and the place `sparse` gives it is
/// below `len` and holds it.
proof fn lemma_sparse_contains(dense: Seq<Pc>, sparse: Seq<u32>, len: int, pc: Pc)
    requires
        0 <= len <= dense.len(),
        sparse_ok(dense, sparse, len),
    ensures
        dense.subrange(0, len).contains(pc) <==> (pc as int) < sparse.len() && (sparse[pc as int] as int) < len
            && dense[sparse[pc as int] as int] == pc,
{
    let list = dense.subrange(0, len);
    if (pc as int) < sparse.len() && (sparse[pc as int] as int) < len && dense[sparse[pc as int] as int] == pc {
        assert(list[sparse[pc as int] as int] == pc);
    }
    if list.contains(pc) {
        let j = choose|j: int| 0 <= j < list.len() && list[j] == pc;
        assert(dense[j] == pc);
    }
}

/// (P4) The instructions a sparse set holds are distinct, and each below
/// the capacity: two places that held one instruction would both be the
/// place `sparse` gives it.
proof fn lemma_sparse_distinct(dense: Seq<Pc>, sparse: Seq<u32>, len: int)
    requires
        0 <= len <= dense.len(),
        sparse_ok(dense, sparse, len),
    ensures
        dense.subrange(0, len).no_duplicates(),
        forall|i: int| 0 <= i < len ==> (#[trigger] dense.subrange(0, len)[i] as int) < dense.len(),
{
    let list = dense.subrange(0, len);
    assert forall|i: int, j: int| 0 <= i < list.len() && 0 <= j < list.len() && i != j implies list[i]
        != list[j] by {
        assert(sparse[dense[i] as int] == i);
        assert(sparse[dense[j] as int] == j);
    }
    assert forall|i: int| 0 <= i < len implies (#[trigger] list[i] as int) < dense.len() by {
        assert((dense[i] as int) < dense.len());
    }
}

/// (P4) The pigeonhole: distinct instructions below `m`, none of them
/// `pc`, which is below `m` too, are fewer than `m`. What gives
/// `SparseSet::insert` its room: a place in `dense` for an instruction not
/// yet held, numbered within a `u32`.
proof fn lemma_sparse_room(list: Seq<Pc>, m: int, pc: Pc)
    requires
        list.no_duplicates(),
        forall|i: int| 0 <= i < list.len() ==> (#[trigger] list[i] as int) < m,
        !list.contains(pc),
        (pc as int) < m,
    ensures
        list.len() < m,
{
    let ints = list.map_values(|x: Pc| x as int);
    assert(ints.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < ints.len() && 0 <= j < ints.len() && i != j implies ints[i]
            != ints[j] by {
            assert(list[i] != list[j]);
        }
    }
    ints.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, m);
    vstd::set_lib::lemma_int_range(0, m);
    let rest = all.remove(pc as int);
    vstd::set::lemma_set_remove_len(all, pc as int);
    assert(ints.to_set().subset_of(rest)) by {
        ints.to_set_ensures();
        assert forall|x: int| ints.to_set().contains(x) implies rest.contains(x) by {
            let i = choose|i: int| 0 <= i < ints.len() && ints[i] == x;
            assert(ints[i] == list[i] as int);
            if x == pc as int {
                assert(list[i] == pc);
            }
        }
    }
    vstd::set_lib::lemma_len_subset(ints.to_set(), rest);
}

/// (P4) A sparse set with `pc`, which it did not hold and which is below
/// its capacity, put in the next place keeps its invariant, and holds the
/// instructions it held and then `pc`.
proof fn lemma_sparse_insert(dense: Seq<Pc>, sparse: Seq<u32>, len: int, pc: Pc)
    requires
        0 <= len < dense.len(),
        len <= u32::MAX,
        sparse_ok(dense, sparse, len),
        (pc as int) < sparse.len(),
        !dense.subrange(0, len).contains(pc),
    ensures
        sparse_ok(dense.update(len, pc), sparse.update(pc as int, len as u32), len + 1),
        dense.update(len, pc).subrange(0, len + 1) == dense.subrange(0, len).push(pc),
{
    let d = dense.update(len, pc);
    let s = sparse.update(pc as int, len as u32);
    assert forall|i: int| 0 <= i < len + 1 implies (#[trigger] d[i] as int) < d.len() && s[d[i] as int] == i by {
        if i < len {
            assert(dense.subrange(0, len)[i] == dense[i]);
            assert(dense[i] != pc);
            assert(sparse[dense[i] as int] == i);
        }
    }
    assert(d.subrange(0, len + 1) =~= dense.subrange(0, len).push(pc));
}

// P2: the step bound.

/// 4·(E + 1)·(n + 1): the bound the fuzz target checks of an L3 run on n
/// code points for a pattern of expanded size E (a lookaround's pass
/// included), as `Regex::l3_bound` computes it for k = 0.
pub(crate) open spec fn l3_cap(e: nat, n: nat) -> nat {
    4 * (e + 1) * (n + 1)
}

/// A run of L3 on n code points, with an NFA of `l` instructions, that took
/// the counter from `s0` to `s1`: at most l·(2n + 1) + `extra` steps (0 for
/// a search, n + 1 for a pass), and so at most 4·(E + 1)·(n + 1) for any E
/// with l <= 2·E, the NFA's bound (`Nfa::check`).
pub(crate) open spec fn l3_bound(s0: nat, s1: nat, l: nat, n: nat, extra: nat) -> bool {
    &&& s1 <= s0 + l * (2 * n + 1) + extra
    &&& forall|e: nat| l <= 2 * e ==> s1 <= s0 + #[trigger] l3_cap(e, n)
}

/// l·(2n + 1) + extra <= 4·(E + 1)·(n + 1) for every E with l <= 2·E, for
/// `extra` at most n + 1.
pub(crate) proof fn lemma_l3_bound(l: nat, n: nat, extra: nat)
    requires
        extra <= n + 1,
    ensures
        forall|e: nat| l <= 2 * e ==> l * (2 * n + 1) + extra <= #[trigger] l3_cap(e, n),
{
    assert forall|e: nat| l <= 2 * e implies l * (2 * n + 1) + extra <= #[trigger] l3_cap(e, n) by {
        assert(l * (2 * n + 1) <= 2 * e * (2 * n + 1)) by (nonlinear_arith)
            requires l <= 2 * e;
        assert(2 * e * (2 * n + 1) + n + 1 <= 4 * (e + 1) * (n + 1)) by (nonlinear_arith);
    }
}

/// 2·l·(i + 1) = 2·l·i + 2·l: a search's budget, one boundary on.
proof fn lemma_double_succ(l: nat, i: int)
    ensures
        2 * l * (i + 1) == 2 * l * i + 2 * l,
{
    assert(2 * l * (i + 1) == 2 * l * i + 2 * l) by (nonlinear_arith);
}

/// (2·l + 1)·(d + 1) = (2·l + 1)·d + 2·l + 1: a pass's budget, one boundary
/// on.
proof fn lemma_double_succ_plus(l: nat, d: int)
    ensures
        (2 * l + 1) * (d + 1) == (2 * l + 1) * d + 2 * l + 1,
{
    assert((2 * l + 1) * (d + 1) == (2 * l + 1) * d + 2 * l + 1) by (nonlinear_arith);
}

/// A search's count at its end: within 2·l·i of its budget for the i
/// boundaries passed and `x` <= l for the last, so within l·(2n + 1).
proof fn lemma_l3_search(steps: nat, s0: nat, l: nat, i: nat, x: nat, n: nat)
    requires
        steps <= s0 + 2 * l * i + x,
        x <= l,
        i <= n,
    ensures
        steps <= s0 + l * (2 * n + 1),
{
    assert(2 * l * i <= 2 * l * n) by (nonlinear_arith)
        requires i <= n;
    assert(l * (2 * n + 1) == 2 * l * n + l) by (nonlinear_arith);
}

/// A pass's count at its end: within (2·l + 1)·d for the d code points
/// read, `x` <= l and one step for the last boundary, so within
/// l·(2n + 1) + n + 1.
proof fn lemma_l3_pass(steps: nat, s0: nat, l: nat, d: nat, x: nat, n: nat)
    requires
        steps <= s0 + (2 * l + 1) * d + x + 1,
        x <= l,
        d <= n,
    ensures
        steps <= s0 + l * (2 * n + 1) + n + 1,
{
    assert((2 * l + 1) * d <= (2 * l + 1) * n) by (nonlinear_arith)
        requires d <= n;
    assert(l * (2 * n + 1) + n == (2 * l + 1) * n + l) by (nonlinear_arith);
}
// P4: L3 against its NFA (`docs/VERIFICATION.md`). The closure.

/// The assertions that hold at the boundary `b`, decided from the code
/// points on either side (`lang::assertion_holds`).
spec fn b_ah(b: Boundary) -> ISet<Assertion> {
    ISet::new(|a: Assertion| assertion_holds(a, b.before, b.after))
}

/// The rows a run reads, as the specification takes them: a truth value
/// for each lookaround and boundary (`Rows::looks`).
pub(crate) open spec fn rows_fn<R: Rows>(rows: &R) -> spec_fn(u32, int) -> bool {
    |x: u32, at: int| rows.looks(x, at)
}

/// The lookarounds whose row holds at the boundary `b`.
spec fn b_lh<R: Rows>(rows: &R, b: Boundary) -> ISet<u32> {
    lh_at(rows_fn(rows), b.at as int)
}

/// What a closure is given, for its claim: the NFA of a validated pattern
/// (`Nfa::wf`), and a set sized for it, with its invariant, that holds
/// the closure at the boundary `b` of the instructions `seeds`.
spec fn l3_set<R: Rows>(nfa: &Nfa, set: &SparseSet, b: Boundary, rows: &R, seeds: ISet<Pc>) -> bool {
    &&& nfa.wf()
    &&& set.sound()
    &&& set.cap() == nfa.insts@.len()
    &&& set.pcs() == nfa.closure(b_ah(b), b_lh(rows, b), seeds)
}

/// What a closure leaves, with `sd` the seeds and the instruction it was
/// given: unless it stopped at `Match`, the set holds the closure of `sd`;
/// it says true only if that closure holds `Match`; and if it says false
/// of a set that held no `Match`, the set holds none.
spec fn l3_closed<R: Rows>(
    nfa: &Nfa,
    set0: &SparseSet,
    set: &SparseSet,
    b: Boundary,
    rows: &R,
    sd: ISet<Pc>,
    stop: bool,
    r: bool,
) -> bool {
    &&& set.sound()
    &&& r ==> nfa.matched(nfa.closure(b_ah(b), b_lh(rows, b), sd))
    &&& !(stop && r) ==> l3_set(nfa, set, b, rows, sd)
    &&& !r && !nfa.matched(set0.pcs()) ==> !nfa.matched(set.pcs())
}

/// A closure of L3 in progress, of `seeds` and `pc0` at a boundary where
/// the assertions `ah` and the lookarounds `lh` hold, into a set that held
/// `pcs0`, the closure of `seeds`: the worklist's invariant
/// (`dfa::closing`) with the set's instructions (`list`) as those seen;
/// the set still holds what it held, and `pc0`; `matched` only if the
/// closure holds `Match`, and, while it is false, no instruction expanded
/// that the set did not hold before is `Match`.
#[verifier::opaque]
spec fn l3_closing(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    pc0: Pc,
    pcs0: ISet<Pc>,
    list: Seq<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    at: Option<Pc>,
    matched: bool,
) -> bool {
    let sd = seeds.insert(pc0);
    let seen = pcs(list);
    &&& nfa.wf()
    &&& closing(nfa, ah, lh, sd, seen, stack, done, at)
    &&& forall|p: Pc| pcs0.contains(p) ==> seen.contains(p)
    &&& forall|p: Pc| sd.contains(p) && nfa.has(p) ==> seen.contains(p)
    &&& matched ==> nfa.matched(nfa.closure(ah, lh, sd))
    &&& !matched ==> forall|p: Pc| done.contains(p) && !pcs0.contains(p) ==> !nfa.is_match(p)
}

/// A list with `q` added last unless it held it: what `SparseSet::insert`
/// makes of a set's list.
spec fn with_pc(list: Seq<Pc>, q: Pc) -> Seq<Pc> {
    if list.contains(q) {
        list
    } else {
        list.push(q)
    }
}

/// A stack with `q` pushed unless `list` held it: what a visit makes of
/// the closure's stack.
spec fn pushed(list: Seq<Pc>, stack: Seq<Pc>, q: Pc) -> Seq<Pc> {
    if list.contains(q) {
        stack
    } else {
        stack.push(q)
    }
}

/// The instructions of a list with `q` added are the list's and `q`.
proof fn lemma_with_pc(list: Seq<Pc>, q: Pc)
    ensures
        pcs(with_pc(list, q)) =~= pcs(list).insert(q),
{
    crate::dfa::lemma_pcs_push(list, q);
    if list.contains(q) {
        assert(pcs(list).insert(q) =~= pcs(list));
    }
}

/// A closure starts: the set holds the closure of `seeds`, which is
/// closed under a step in place, so all it holds is expanded already; the
/// instruction given is visited.
proof fn lemma_l3_start(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    pc0: Pc,
    list: Seq<Pc>,
)
    requires
        nfa.wf(),
        nfa.has(pc0),
        pcs(list) == nfa.closure(ah, lh, seeds),
    ensures
        l3_closing(
            nfa,
            ah,
            lh,
            seeds,
            pc0,
            pcs(list),
            with_pc(list, pc0),
            pushed(list, Seq::empty(), pc0),
            pcs(list),
            None,
            false,
        ),
{
    reveal(l3_closing);
    let sd = seeds.insert(pc0);
    let seen = pcs(list);
    let c = nfa.closure(ah, lh, sd);
    // The set's instructions as a closure in progress of `sd`: within its
    // closure, all expanded.
    assert(closing(nfa, ah, lh, sd, seen, Seq::empty(), seen, None)) by {
        reveal(closing);
        assert forall|p: Pc| seeds.contains(p) && nfa.has(p) implies sd.contains(p) by {}
        assert forall|p: Pc, q: Pc| #[trigger] nfa.eps(ah, lh, p, q) implies nfa.eps(ah, lh, p, q) by {}
        nfa.lemma_closure_mono(ah, lh, seeds, ah, lh, sd);
        assert forall|p: Pc, q: Pc| seen.contains(p) && #[trigger] nfa.eps(ah, lh, p, q) implies seen.contains(
            q,
        ) by {
            nfa.lemma_closure_step(ah, lh, seeds, p, q);
        }
    }
    crate::dfa::lemma_closing_visit(nfa, ah, lh, sd, seen, Seq::empty(), seen, None, pc0);
    lemma_with_pc(list, pc0);
    assert forall|p: Pc| sd.contains(p) && nfa.has(p) implies pcs(with_pc(list, pc0)).contains(p) by {
        if p != pc0 {
            nfa.lemma_closure_seed(ah, lh, seeds, p);
        }
    }
}

/// A pop: the instruction popped is the one being expanded, an
/// instruction of the closure, as the validator checked it.
proof fn lemma_l3_pop(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    pc0: Pc,
    pcs0: ISet<Pc>,
    list: Seq<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    matched: bool,
)
    requires
        l3_closing(nfa, ah, lh, seeds, pc0, pcs0, list, stack, done, None, matched),
        stack.len() > 0,
    ensures
        l3_closing(nfa, ah, lh, seeds, pc0, pcs0, list, stack.drop_last(), done, Some(stack.last()), matched),
        nfa.closure(ah, lh, seeds.insert(pc0)).contains(stack.last()),
        nfa.has(stack.last()),
        nfa.inst_wf(stack.last()),
{
    reveal(l3_closing);
    crate::dfa::lemma_closing_pop(nfa, ah, lh, seeds.insert(pc0), pcs(list), stack, done);
}

/// A visit of `q`, a step in place from the instruction `p` being
/// expanded: it joins the set, and the stack if it is new.
proof fn lemma_l3_visit(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    pc0: Pc,
    pcs0: ISet<Pc>,
    list: Seq<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    p: Pc,
    matched: bool,
    q: Pc,
)
    requires
        l3_closing(nfa, ah, lh, seeds, pc0, pcs0, list, stack, done, Some(p), matched),
        nfa.eps(ah, lh, p, q),
    ensures
        l3_closing(
            nfa,
            ah,
            lh,
            seeds,
            pc0,
            pcs0,
            with_pc(list, q),
            pushed(list, stack, q),
            done,
            Some(p),
            matched,
        ),
        pcs(with_pc(list, q)).contains(q),
        forall|x: Pc| pcs(list).contains(x) ==> pcs(with_pc(list, q)).contains(x),
{
    reveal(l3_closing);
    crate::dfa::lemma_closing_visit(nfa, ah, lh, seeds.insert(pc0), pcs(list), stack, done, Some(p), q);
    lemma_with_pc(list, q);
}

/// The instruction being expanded is done once every step in place from
/// it leads into the set; `matched` is set if it is `Match`.
proof fn lemma_l3_done(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    pc0: Pc,
    pcs0: ISet<Pc>,
    list: Seq<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    p: Pc,
    matched: bool,
    now: bool,
)
    requires
        l3_closing(nfa, ah, lh, seeds, pc0, pcs0, list, stack, done, Some(p), matched),
        forall|q: Pc| #[trigger] nfa.eps(ah, lh, p, q) ==> pcs(list).contains(q),
        nfa.closure(ah, lh, seeds.insert(pc0)).contains(p),
        now == (matched || nfa.is_match(p)),
    ensures
        l3_closing(nfa, ah, lh, seeds, pc0, pcs0, list, stack, done.insert(p), None, now),
{
    reveal(l3_closing);
    crate::dfa::lemma_closing_done(nfa, ah, lh, seeds.insert(pc0), pcs(list), stack, done, p);
}

/// With the stack empty the set holds the closure, all of it expanded.
proof fn lemma_l3_end(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    pc0: Pc,
    pcs0: ISet<Pc>,
    list: Seq<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    matched: bool,
)
    requires
        l3_closing(nfa, ah, lh, seeds, pc0, pcs0, list, stack, done, None, matched),
        stack.len() == 0,
    ensures
        pcs(list) == nfa.closure(ah, lh, seeds.insert(pc0)),
        matched ==> nfa.matched(pcs(list)),
        !matched && !nfa.matched(pcs0) ==> !nfa.matched(pcs(list)),
{
    reveal(l3_closing);
    let sd = seeds.insert(pc0);
    let seen = pcs(list);
    crate::dfa::lemma_closing_end(nfa, ah, lh, sd, seen, stack, done);
    // Everything seen is expanded: the stack is empty.
    assert(seen =~= done) by {
        reveal(closing);
    }
    assert(seen =~= nfa.closure(ah, lh, sd));
    if !matched && nfa.matched(seen) {
        let p = choose|p: Pc| seen.contains(p) && #[trigger] nfa.is_match(p);
        assert(done.contains(p));
        assert(pcs0.contains(p));
    }
}
// P4: L3 against its NFA. The search.

/// Whether the threads of a search over `text` (`Nfa::threads`, `lang.rs`:
/// the start instruction joining at every boundary if `un`, else at the
/// first only) hold `Match` at some boundary: what `search` answers. For
/// the unanchored search it is whether the NFA matches somewhere in the
/// text (`Nfa::lemma_threads_match`); for the anchored one, whether it
/// accepts from the text's start (`Nfa::lemma_threads_match_prefix`).
pub(crate) open spec fn threads_match(
    nfa: &Nfa,
    text: Seq<char>,
    looks: spec_fn(u32, int) -> bool,
    un: bool,
) -> bool {
    exists|k: nat| k <= text.len() && #[trigger] nfa.matched(nfa.threads(text, looks, un, k))
}

/// Whether the NFA accepts `text` from its start to some boundary, read
/// left to right (`Nfa::accepts`, `lang.rs`): what a search anchored at
/// the input's start answers.
pub(crate) open spec fn prefix_match(nfa: &Nfa, text: Seq<char>, looks: spec_fn(u32, int) -> bool) -> bool {
    exists|j: int| #[trigger] nfa.accepts(text, looks, false, 0, j)
}

/// Boundary `k` of `text`, as the search builds it: the code points on
/// either side, and its index.
spec fn bound(text: Seq<char>, k: nat) -> Boundary {
    Boundary {
        before: crate::lang::before(text, k as int),
        after: crate::lang::after(text, k as int),
        at: k as usize,
    }
}

/// The instructions that arrive at boundary `k`: where the threads of the
/// boundary before step to over the code point between.
spec fn arrived(nfa: &Nfa, text: Seq<char>, looks: spec_fn(u32, int) -> bool, un: bool, k: nat) -> ISet<Pc> {
    if k == 0 {
        ISet::empty()
    } else {
        nfa.moved(nfa.threads(text, looks, un, (k - 1) as nat), text[k - 1])
    }
}

/// Where the search's reader is at boundary `k`: `before` and `at` are
/// the code points on either side, and `rest` is the text after `at`.
spec fn reading(text: Seq<char>, k: nat, before: Option<char>, at: Option<char>, rest: Seq<char>) -> bool {
    &&& k <= text.len() <= usize::MAX
    &&& before == crate::lang::before(text, k as int)
    &&& at == crate::lang::after(text, k as int)
    &&& rest == text.subrange(
        k + if at is Some {
            1int
        } else {
            0int
        },
        text.len() as int,
    )
}

/// The search at the head of its loop, at boundary `k`: no boundary
/// before it had `Match` among its threads, and the set holds the closure
/// there of the instructions that arrived, without `Match`.
#[verifier::opaque]
spec fn searching<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    cur: SparseSet,
    before: Option<char>,
    at: Option<char>,
    rest: Seq<char>,
) -> bool {
    let looks = rows_fn(rows);
    &&& reading(text, k, before, at, rest)
    &&& forall|j: nat| j < k ==> !#[trigger] nfa.matched(nfa.threads(text, looks, un, j))
    &&& l3_set(nfa, &cur, bound(text, k), rows, arrived(nfa, text, looks, un, k))
    &&& !nfa.matched(cur.pcs())
}

/// The search at boundary `k` once the start instruction has joined: the
/// set holds the specification's threads there, and no boundary up to `k`
/// had `Match` among its threads.
#[verifier::opaque]
spec fn threaded<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    cur: SparseSet,
    before: Option<char>,
    at: Option<char>,
    rest: Seq<char>,
) -> bool {
    let looks = rows_fn(rows);
    &&& reading(text, k, before, at, rest)
    &&& nfa.wf()
    &&& cur.sound()
    &&& cur.cap() == nfa.insts@.len()
    &&& forall|j: nat| j <= k ==> !#[trigger] nfa.matched(nfa.threads(text, looks, un, j))
    &&& cur.pcs() == nfa.threads(text, looks, un, k)
}

/// The search in its step over the code point after boundary `k`, the
/// first `m` of the threads `list` examined: `next` holds the closure at
/// the next boundary of where those step to, without `Match`.
#[verifier::opaque]
spec fn stepping<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    list: Seq<Pc>,
    m: int,
    next: SparseSet,
) -> bool {
    let looks = rows_fn(rows);
    &&& k < text.len() <= usize::MAX
    &&& 0 <= m <= list.len()
    &&& pcs(list) == nfa.threads(text, looks, un, k)
    &&& forall|j: nat| j <= k ==> !#[trigger] nfa.matched(nfa.threads(text, looks, un, j))
    &&& l3_set(
        nfa,
        &next,
        bound(text, k + 1),
        rows,
        nfa.moved(pcs(list.subrange(0, m)), text[k as int]),
    )
    &&& !nfa.matched(next.pcs())
}

/// Where the instruction `p` steps to over the code point `c`: its
/// target, if it is a `Set` whose set holds `c`.
spec fn step_to(nfa: &Nfa, p: Pc, c: char) -> Option<Pc> {
    match nfa.insts@[p as int] {
        Inst::Set { first, len, next } => if in_set(nfa.spec_set(first, len), c as u32) {
            Some(next)
        } else {
            None
        },
        _ => None,
    }
}

/// The boundary the search builds reads the assertions and the rows the
/// specification reads at that boundary of the text.
proof fn lemma_bound<R: Rows>(text: Seq<char>, rows: &R, k: nat)
    requires
        k <= usize::MAX,
    ensures
        b_ah(bound(text, k)) == ah_at(text, k as int),
        b_lh(rows, bound(text, k)) == lh_at(rows_fn(rows), k as int),
{
    assert(b_ah(bound(text, k)) =~= ah_at(text, k as int));
}

/// The closure of no instruction holds none.
proof fn lemma_closure_none(nfa: &Nfa, ah: ISet<Assertion>, lh: ISet<u32>)
    ensures
        nfa.closure(ah, lh, ISet::empty()) == ISet::<Pc>::empty(),
{
    assert(nfa.closure(ah, lh, ISet::empty()) =~= ISet::<Pc>::empty());
}

/// The search starts at boundary 0 with an empty set, the first code
/// point read ahead.
proof fn lemma_search_start<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    cur: SparseSet,
    at: Option<char>,
    rest: Seq<char>,
)
    requires
        nfa.wf(),
        text.len() <= usize::MAX,
        cur.sound(),
        cur.cap() == nfa.insts@.len(),
        cur.len == 0,
        at == if text.len() > 0 {
            Some(text[0])
        } else {
            None
        },
        rest == if text.len() > 0 {
            text.drop_first()
        } else {
            text
        },
    ensures
        searching(nfa, text, rows, un, 0, cur, None, at, rest),
{
    reveal(searching);
    let b = bound(text, 0);
    lemma_closure_none(nfa, b_ah(b), b_lh(rows, b));
    assert(cur.pcs() =~= ISet::<Pc>::empty());
    assert(rest =~= text.subrange(
        if at is Some {
            1int
        } else {
            0int
        },
        text.len() as int,
    ));
    assert(!nfa.matched(cur.pcs()));
}

/// At the head of the loop the set is one a closure can add to, at the
/// boundary the search builds.
proof fn lemma_search_at<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    cur: SparseSet,
    before: Option<char>,
    at: Option<char>,
    rest: Seq<char>,
)
    requires
        searching(nfa, text, rows, un, k, cur, before, at, rest),
    ensures
        nfa.wf(),
        nfa.has(nfa.start),
        l3_set(
            nfa,
            &cur,
            Boundary { before, after: at, at: k as usize },
            rows,
            arrived(nfa, text, rows_fn(rows), un, k),
        ),
{
    reveal(searching);
}

/// Once the start instruction has joined where the search seeds it (at
/// every boundary, or for the anchored search at the first), a closure
/// that reached `Match` is a match, and otherwise the set holds the
/// specification's threads of the boundary, the closure of its seeds
/// (`Nfa::seeds`): those that arrived, and the start instruction.
proof fn lemma_search_seeded<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    cur0: SparseSet,
    cur: SparseSet,
    before: Option<char>,
    at: Option<char>,
    rest: Seq<char>,
    r: bool,
)
    requires
        searching(nfa, text, rows, un, k, cur0, before, at, rest),
        if un || k == 0 {
            l3_closed(
                nfa,
                &cur0,
                &cur,
                Boundary { before, after: at, at: k as usize },
                rows,
                arrived(nfa, text, rows_fn(rows), un, k).insert(nfa.start),
                true,
                r,
            )
        } else {
            cur == cur0 && !r
        },
    ensures
        r ==> threads_match(nfa, text, rows_fn(rows), un),
        !r ==> threaded(nfa, text, rows, un, k, cur, before, at, rest),
{
    reveal(searching);
    reveal(threaded);
    let looks = rows_fn(rows);
    let a = arrived(nfa, text, looks, un, k);
    let seeds = nfa.seeds(text, looks, un, k);
    let b = Boundary { before, after: at, at: k as usize };
    assert(b == bound(text, k));
    lemma_bound(text, rows, k);
    if un || k == 0 {
        assert(seeds =~= a.insert(nfa.start));
    } else {
        assert(seeds =~= a);
    }
    if r {
        assert(nfa.threads(text, looks, un, k) == nfa.closure(b_ah(b), b_lh(rows, b), seeds));
        assert(k <= text.len() && nfa.matched(nfa.threads(text, looks, un, k)));
    }
}

/// An anchored search whose threads are none has no match: no thread
/// starts later, so no later boundary has any.
proof fn lemma_search_dead<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    k: nat,
    cur: SparseSet,
    before: Option<char>,
    at: Option<char>,
    rest: Seq<char>,
)
    requires
        threaded(nfa, text, rows, false, k, cur, before, at, rest),
        cur.len == 0,
    ensures
        !threads_match(nfa, text, rows_fn(rows), false),
{
    reveal(threaded);
    let looks = rows_fn(rows);
    assert(cur.pcs() =~= ISet::<Pc>::empty());
    assert forall|j: nat| j <= text.len() implies !#[trigger] nfa.matched(nfa.threads(text, looks, false, j)) by {
        if j > k {
            nfa.lemma_threads_none(text, looks, k, j);
        }
    }
}

/// At the text's end, with no `Match` among the threads of any boundary,
/// there is no match.
proof fn lemma_search_end<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    cur: SparseSet,
    before: Option<char>,
    rest: Seq<char>,
)
    requires
        threaded(nfa, text, rows, un, k, cur, before, None, rest),
    ensures
        !threads_match(nfa, text, rows_fn(rows), un),
{
    reveal(threaded);
}

/// The step over the code point after boundary `k` starts with an empty
/// next set, and the reader one code point on.
proof fn lemma_step_start<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    cur: SparseSet,
    before: Option<char>,
    c: char,
    rest: Seq<char>,
    next: SparseSet,
    after: Option<char>,
    rest1: Seq<char>,
)
    requires
        threaded(nfa, text, rows, un, k, cur, before, Some(c), rest),
        next.sound(),
        next.cap() == nfa.insts@.len(),
        next.len == 0,
        after == if rest.len() > 0 {
            Some(rest[0])
        } else {
            None
        },
        rest1 == if rest.len() > 0 {
            rest.drop_first()
        } else {
            rest
        },
    ensures
        stepping(nfa, text, rows, un, k, cur.list(), 0, next),
        cur.sound(),
        c == text[k as int],
        reading(text, k + 1, Some(c), after, rest1),
        bound(text, k + 1) == (Boundary { before: Some(c), after, at: (k + 1) as usize }),
{
    reveal(threaded);
    reveal(stepping);
    let list = cur.list();
    let b = bound(text, k + 1);
    assert(list.subrange(0, 0) =~= Seq::<Pc>::empty());
    assert(pcs(list.subrange(0, 0)) =~= ISet::<Pc>::empty());
    assert(nfa.moved(ISet::empty(), c) =~= ISet::<Pc>::empty());
    lemma_closure_none(nfa, b_ah(b), b_lh(rows, b));
    assert(next.pcs() =~= ISet::<Pc>::empty());
    assert(!nfa.matched(next.pcs()));
    assert(rest1 =~= text.subrange(
        k + 1 + if after is Some {
            1int
        } else {
            0int
        },
        text.len() as int,
    ));
}

/// The thread examined is an instruction as the validator checked it,
/// and the next set is one a closure can add to.
proof fn lemma_step_at<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    list: Seq<Pc>,
    m: int,
    next: SparseSet,
)
    requires
        stepping(nfa, text, rows, un, k, list, m, next),
        m < list.len(),
    ensures
        nfa.wf(),
        nfa.has(list[m]),
        nfa.inst_wf(list[m]),
        l3_set(nfa, &next, bound(text, k + 1), rows, nfa.moved(pcs(list.subrange(0, m)), text[k as int])),
{
    reveal(stepping);
    assert(pcs(list).contains(list[m]));
}

/// One thread examined. If it is a `Set` that holds the code point, the
/// closure of its target has joined the next set, and a `Match` it
/// reached is one of the next boundary's threads, a match; if not, it
/// steps nowhere.
proof fn lemma_step_moved<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    list: Seq<Pc>,
    m: int,
    next0: SparseSet,
    next: SparseSet,
    r: bool,
)
    requires
        stepping(nfa, text, rows, un, k, list, m, next0),
        m < list.len(),
        match step_to(nfa, list[m], text[k as int]) {
            Some(to) => l3_closed(
                nfa,
                &next0,
                &next,
                bound(text, k + 1),
                rows,
                nfa.moved(pcs(list.subrange(0, m)), text[k as int]).insert(to),
                true,
                r,
            ),
            None => next == next0 && !r,
        },
    ensures
        r ==> threads_match(nfa, text, rows_fn(rows), un),
        !r ==> stepping(nfa, text, rows, un, k, list, m + 1, next),
{
    reveal(stepping);
    let looks = rows_fn(rows);
    let c = text[k as int];
    let k1 = (k + 1) as nat;
    let p = list[m];
    let s0 = pcs(list.subrange(0, m));
    let s1 = pcs(list.subrange(0, m + 1));
    let t = nfa.threads(text, looks, un, k);
    let ah = ah_at(text, k1 as int);
    let lh = lh_at(looks, k1 as int);
    lemma_bound(text, rows, k1);
    assert(list.subrange(0, m + 1) =~= list.subrange(0, m).push(p));
    crate::dfa::lemma_pcs_push(list.subrange(0, m), p);
    assert(pcs(list).contains(p));
    assert(nfa.inst_wf(p));
    match step_to(nfa, p, c) {
        Some(to) => {
            assert(nfa.consumes(p, c, to));
            let sd = nfa.moved(s0, c).insert(to);
            assert(nfa.moved(s1, c) =~= sd);
            if r {
                // What moved is among the next boundary's seeds, so its
                // closure is among that boundary's threads.
                let seeds = nfa.seeds(text, looks, un, k1);
                assert forall|q: Pc| sd.contains(q) && nfa.has(q) implies seeds.contains(q) by {
                    if q == to {
                        assert(nfa.moved(t, c).contains(to));
                    } else {
                        let o = choose|o: Pc| s0.contains(o) && #[trigger] nfa.consumes(o, c, q);
                        assert(pcs(list).contains(o));
                        assert(nfa.moved(t, c).contains(q));
                    }
                }
                assert forall|x: Pc, y: Pc| #[trigger] nfa.eps(ah, lh, x, y) implies nfa.eps(ah, lh, x, y) by {}
                nfa.lemma_closure_mono(ah, lh, sd, ah, lh, seeds);
                let x = choose|x: Pc| nfa.closure(ah, lh, sd).contains(x) && #[trigger] nfa.is_match(x);
                assert(nfa.threads(text, looks, un, k1).contains(x));
                assert(nfa.matched(nfa.threads(text, looks, un, k1)));
            }
        },
        None => {
            assert(nfa.moved(s1, c) =~= nfa.moved(s0, c));
        },
    }
}

/// With every thread examined, the next set holds the closure of all
/// that arrive at the next boundary: the search is at the head of its
/// loop there.
proof fn lemma_step_end<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    un: bool,
    k: nat,
    list: Seq<Pc>,
    next: SparseSet,
    c: char,
    after: Option<char>,
    rest1: Seq<char>,
)
    requires
        stepping(nfa, text, rows, un, k, list, list.len() as int, next),
        reading(text, k + 1, Some(c), after, rest1),
    ensures
        searching(nfa, text, rows, un, k + 1, next, Some(c), after, rest1),
{
    reveal(stepping);
    reveal(searching);
    assert(list.subrange(0, list.len() as int) =~= list);
    let looks = rows_fn(rows);
    assert forall|j: nat| j < k + 1 implies !#[trigger] nfa.matched(nfa.threads(text, looks, un, j)) by {}
}
// P4: L3 against its NFA. The passes.

/// Bit `at` of a row of words: clear past the row's end.
pub(crate) open spec fn row_bit(row: Seq<u64>, at: int) -> bool {
    0 <= at && at / 64 < row.len() && (row[at / 64] >> ((at % 64) as usize)) & 1 != 0
}

/// A word with bit `b` set has that bit, and its others as they were.
proof fn lemma_bit_set(w: u64, b: usize, c: usize)
    requires
        b < 64,
        c < 64,
    ensures
        (((w | (1u64 << b)) >> c) & 1 != 0) == (((w >> c) & 1 != 0) || c == b),
{
    assert((((w | (1u64 << b)) >> c) & 1 != 0) == (((w >> c) & 1 != 0) || c == b)) by (bit_vector)
        requires
            b < 64,
            c < 64,
    ;
}

/// What `read` gives of the code points `rest0` not yet read: none if
/// there is none, else the first, or with `rev` the last, the others
/// left.
pub(crate) open spec fn read_of(rev: bool, rest0: Seq<char>, r: Option<char>, rest: Seq<char>) -> bool {
    if rest0.len() == 0 {
        r is None && rest == rest0
    } else if rev {
        r == Some(rest0.last()) && rest == rest0.drop_last()
    } else {
        r == Some(rest0[0]) && rest == rest0.drop_first()
    }
}

/// The boundary a pass builds from the code point it read last, the one
/// it reads next and the boundary's index: the two are the boundary's
/// neighbours, in the text's order.
spec fn pass_bound(rev: bool, prev: Option<char>, ahead: Option<char>, at: usize) -> Boundary {
    if rev {
        Boundary { before: ahead, after: prev, at }
    } else {
        Boundary { before: prev, after: ahead, at }
    }
}

/// What a pass's claim asks of its caller: the NFA of a validated
/// pattern; reading right to left, `n` the text's length, from which the
/// boundaries are counted down; and a row that holds a bit for every
/// boundary.
pub(crate) open spec fn pass_asks(nfa: &Nfa, text: Seq<char>, n: usize, reverse: bool, out: Seq<u64>) -> bool {
    &&& nfa.wf()
    &&& reverse ==> n == text.len()
    &&& text.len() / 64 < out.len()
}

/// What the claim of a pass over the code points asks: what a pass's
/// does, the direction it is compiled for, and a text whose boundaries a
/// `usize` counts (a string's are: `trusted::axiom_str_len`).
pub(crate) open spec fn pass_ok(nfa: &Nfa, text: Seq<char>, n: usize, reverse: bool, rev: bool, out: Seq<u64>) -> bool {
    &&& pass_asks(nfa, text, n, reverse, out)
    &&& reverse == rev
    &&& text.len() <= usize::MAX
}

/// Whether a pass that has read `k` boundaries has written boundary
/// `at`'s bit: the first `k` boundaries in the order it reads them.
pub(crate) open spec fn pass_wrote(text: Seq<char>, rev: bool, k: nat, at: int) -> bool {
    0 <= at <= text.len() && pass_read_at(text, rev, at) < k
}

/// The row a pass has written at its first `k` boundaries, from the row
/// `out0`: a boundary's bit is set where the specification's threads
/// there (`Nfa::pass_threads`, `lang.rs`) hold `Match`, or, if
/// `negative`, where they do not; every other bit is as it was.
pub(crate) open spec fn rows_written(
    nfa: &Nfa,
    text: Seq<char>,
    looks: spec_fn(u32, int) -> bool,
    rev: bool,
    negative: bool,
    out0: Seq<u64>,
    out: Seq<u64>,
    k: nat,
) -> bool {
    &&& out.len() == out0.len()
    &&& forall|at: int| #[trigger]
        row_bit(out, at) == (row_bit(out0, at) || (pass_wrote(text, rev, k, at) && (nfa.matched(
            nfa.pass_threads(text, looks, rev, pass_read_at(text, rev, at)),
        ) != negative)))
}

/// Whether a lookaround holds at boundary `at`, by its body's NFA: the
/// NFA, read in the pass's direction, accepts the text from some
/// boundary to `at` (`Nfa::accepts`, `lang.rs`), or, if `negative`, from
/// none.
pub(crate) open spec fn pass_row(
    nfa: &Nfa,
    text: Seq<char>,
    looks: spec_fn(u32, int) -> bool,
    rev: bool,
    negative: bool,
    at: int,
) -> bool {
    (exists|i: int| #[trigger] nfa.accepts(text, looks, rev, i, at)) != negative
}

/// The instructions that arrive at the boundary a pass is at once it
/// has read `k` code points: where the threads of the boundary before
/// step to over the code point read last.
spec fn pass_arrived(nfa: &Nfa, text: Seq<char>, looks: spec_fn(u32, int) -> bool, rev: bool, k: nat) -> ISet<Pc> {
    if k == 0 {
        ISet::empty()
    } else {
        nfa.moved(nfa.pass_threads(text, looks, rev, (k - 1) as nat), pass_read(text, rev, (k - 1) as nat))
    }
}

/// Where a pass's reader is once it has read `k` code points: `index`
/// is its boundary, `prev` and `ahead` the code points on either side of
/// it, in the order read, and `rest` the text not yet read, without
/// `ahead`.
spec fn pass_reading(
    text: Seq<char>,
    rev: bool,
    k: nat,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
) -> bool {
    let at = pass_at(text, rev, k);
    &&& k <= text.len() <= usize::MAX
    &&& index == at
    &&& if rev {
        &&& prev == crate::lang::after(text, at)
        &&& ahead == crate::lang::before(text, at)
        &&& rest == text.subrange(
            0,
            at - if ahead is Some {
                1int
            } else {
                0int
            },
        )
    } else {
        &&& prev == crate::lang::before(text, at)
        &&& ahead == crate::lang::after(text, at)
        &&& rest == text.subrange(
            at + if ahead is Some {
                1int
            } else {
                0int
            },
            text.len() as int,
        )
    }
}

/// A pass at the head of its loop, `k` code points read: the set holds
/// the closure, at its boundary, of the instructions that arrived, and
/// `matched` says whether it holds `Match`.
#[verifier::opaque]
spec fn passing<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    cur: SparseSet,
    matched: bool,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
) -> bool {
    let looks = rows_fn(rows);
    &&& pass_reading(text, rev, k, prev, ahead, rest, index)
    &&& l3_set(nfa, &cur, bound(text, pass_at(text, rev, k) as nat), rows, pass_arrived(nfa, text, looks, rev, k))
    &&& matched == nfa.matched(cur.pcs())
}

/// A pass once the start instruction has joined: the set holds the
/// specification's threads of the boundary, and `matched` says whether
/// they hold `Match`.
#[verifier::opaque]
spec fn pass_threaded<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    cur: SparseSet,
    matched: bool,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
) -> bool {
    let looks = rows_fn(rows);
    &&& pass_reading(text, rev, k, prev, ahead, rest, index)
    &&& nfa.wf()
    &&& cur.sound()
    &&& cur.cap() == nfa.insts@.len()
    &&& cur.pcs() == nfa.pass_threads(text, looks, rev, k)
    &&& matched == nfa.matched(nfa.pass_threads(text, looks, rev, k))
}

/// A pass in its step over the code point it reads after `k`, the first
/// `m` of the threads `list` examined: `next` holds the closure at the
/// next boundary of where those step to, and `matched` says whether it
/// holds `Match`.
#[verifier::opaque]
spec fn pass_stepping<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    list: Seq<Pc>,
    m: int,
    next: SparseSet,
    matched: bool,
) -> bool {
    let looks = rows_fn(rows);
    &&& k < text.len() <= usize::MAX
    &&& 0 <= m <= list.len()
    &&& pcs(list) == nfa.pass_threads(text, looks, rev, k)
    &&& l3_set(
        nfa,
        &next,
        bound(text, pass_at(text, rev, k + 1) as nat),
        rows,
        nfa.moved(pcs(list.subrange(0, m)), pass_read(text, rev, k)),
    )
    &&& matched == nfa.matched(next.pcs())
}

/// What a closure that goes on past `Match` (`STOP` false) leaves, for a
/// caller that or-s its answer into `m0`: `l3_closed` for the answer it
/// gave, either one.
spec fn closed_or<R: Rows>(
    nfa: &Nfa,
    set0: &SparseSet,
    set: &SparseSet,
    b: Boundary,
    rows: &R,
    sd: ISet<Pc>,
    m0: bool,
    m: bool,
) -> bool {
    ||| (l3_closed(nfa, set0, set, b, rows, sd, false, true) && m)
    ||| (l3_closed(nfa, set0, set, b, rows, sd, false, false) && m == m0)
}

/// A flag that said whether the set held `Match`, or-ed with the answer
/// of a closure that goes on past `Match`, says it of the set the
/// closure leaves, which holds the closure of the seeds and the
/// instruction given.
proof fn lemma_closed_matched<R: Rows>(
    nfa: &Nfa,
    set0: &SparseSet,
    set: &SparseSet,
    b: Boundary,
    rows: &R,
    seeds: ISet<Pc>,
    pc: Pc,
    m0: bool,
    m: bool,
)
    requires
        l3_set(nfa, set0, b, rows, seeds),
        m0 == nfa.matched(set0.pcs()),
        closed_or(nfa, set0, set, b, rows, seeds.insert(pc), m0, m),
    ensures
        l3_set(nfa, set, b, rows, seeds.insert(pc)),
        m == nfa.matched(set.pcs()),
{
    let ah = b_ah(b);
    let lh = b_lh(rows, b);
    let sd = seeds.insert(pc);
    if m0 {
        // What the set held, it holds.
        assert forall|x: Pc, y: Pc| #[trigger] nfa.eps(ah, lh, x, y) implies nfa.eps(ah, lh, x, y) by {}
        nfa.lemma_closure_mono(ah, lh, seeds, ah, lh, sd);
        let p = choose|p: Pc| set0.pcs().contains(p) && #[trigger] nfa.is_match(p);
        assert(set.pcs().contains(p));
    }
}

/// The boundary a pass builds is the text's boundary it is at.
proof fn lemma_pass_bound(
    text: Seq<char>,
    rev: bool,
    k: nat,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
)
    requires
        pass_reading(text, rev, k, prev, ahead, rest, index),
    ensures
        pass_bound(rev, prev, ahead, index) == bound(text, pass_at(text, rev, k) as nat),
{
}

/// A pass starts with an empty set at the text's first boundary, or with
/// `rev` its last, the first code point in its order read ahead.
proof fn lemma_pass_start<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    cur: SparseSet,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
)
    requires
        nfa.wf(),
        text.len() <= usize::MAX,
        cur.sound(),
        cur.cap() == nfa.insts@.len(),
        cur.len == 0,
        read_of(rev, text, ahead, rest),
        index == pass_at(text, rev, 0),
    ensures
        passing(nfa, text, rows, rev, 0, cur, false, None, ahead, rest, index),
{
    reveal(passing);
    let at = pass_at(text, rev, 0);
    let b = bound(text, at as nat);
    lemma_closure_none(nfa, b_ah(b), b_lh(rows, b));
    assert(cur.pcs() =~= ISet::<Pc>::empty());
    assert(!nfa.matched(cur.pcs()));
    if rev {
        assert(rest =~= text.subrange(
            0,
            at - if ahead is Some {
                1int
            } else {
                0int
            },
        ));
    } else {
        assert(rest =~= text.subrange(
            at + if ahead is Some {
                1int
            } else {
                0int
            },
            text.len() as int,
        ));
    }
}

/// At the head of its loop a pass's set is one a closure can add to, at
/// the boundary the pass builds.
proof fn lemma_pass_here<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    cur: SparseSet,
    matched: bool,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
)
    requires
        passing(nfa, text, rows, rev, k, cur, matched, prev, ahead, rest, index),
    ensures
        nfa.wf(),
        nfa.has(nfa.start),
        l3_set(nfa, &cur, pass_bound(rev, prev, ahead, index), rows, pass_arrived(nfa, text, rows_fn(rows), rev, k)),
{
    reveal(passing);
    lemma_pass_bound(text, rev, k, prev, ahead, rest, index);
}

/// Once the start instruction has joined, a pass's set holds the
/// specification's threads of its boundary, the closure of its seeds
/// (`Nfa::pass_seeds`): those that arrived, and the start instruction;
/// and its flag says whether they hold `Match`.
proof fn lemma_pass_seeded<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    cur0: SparseSet,
    cur: SparseSet,
    m0: bool,
    matched: bool,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
)
    requires
        passing(nfa, text, rows, rev, k, cur0, m0, prev, ahead, rest, index),
        closed_or(
            nfa,
            &cur0,
            &cur,
            pass_bound(rev, prev, ahead, index),
            rows,
            pass_arrived(nfa, text, rows_fn(rows), rev, k).insert(nfa.start),
            m0,
            matched,
        ),
    ensures
        pass_threaded(nfa, text, rows, rev, k, cur, matched, prev, ahead, rest, index),
{
    reveal(passing);
    reveal(pass_threaded);
    let looks = rows_fn(rows);
    let at = pass_at(text, rev, k);
    let a = pass_arrived(nfa, text, looks, rev, k);
    let seeds = nfa.pass_seeds(text, looks, rev, k);
    let b = pass_bound(rev, prev, ahead, index);
    lemma_pass_bound(text, rev, k, prev, ahead, rest, index);
    lemma_bound(text, rows, at as nat);
    assert(seeds =~= a.insert(nfa.start));
    lemma_closed_matched(nfa, &cur0, &cur, b, rows, a, nfa.start, m0, matched);
    assert(nfa.pass_threads(text, looks, rev, k) == nfa.closure(b_ah(b), b_lh(rows, b), seeds));
}

/// A boundary's bit written: the row holds the pass's verdicts at one
/// boundary more.
proof fn lemma_pass_bit<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    negative: bool,
    k: nat,
    cur: SparseSet,
    matched: bool,
    prev: Option<char>,
    ahead: Option<char>,
    rest: Seq<char>,
    index: usize,
    out0: Seq<u64>,
    out1: Seq<u64>,
    out2: Seq<u64>,
)
    requires
        pass_threaded(nfa, text, rows, rev, k, cur, matched, prev, ahead, rest, index),
        rows_written(nfa, text, rows_fn(rows), rev, negative, out0, out1, k),
        text.len() / 64 < out0.len(),
        out2.len() == out1.len(),
        forall|at: int| #[trigger]
            row_bit(out2, at) == (row_bit(out1, at) || (matched != negative && at == index && index / 64
                < out1.len())),
    ensures
        rows_written(nfa, text, rows_fn(rows), rev, negative, out0, out2, k + 1),
{
    reveal(pass_threaded);
    let looks = rows_fn(rows);
    let here = pass_at(text, rev, k);
    assert(pass_read_at(text, rev, here) == k);
    assert(index / 64 < out1.len());
    assert forall|at: int| #[trigger]
        row_bit(out2, at) == (row_bit(out0, at) || (pass_wrote(text, rev, k + 1, at) && (nfa.matched(
            nfa.pass_threads(text, looks, rev, pass_read_at(text, rev, at)),
        ) != negative))) by {
        assert(pass_wrote(text, rev, k + 1, at) == (pass_wrote(text, rev, k, at) || at == here));
        assert(row_bit(out1, at) == (row_bit(out0, at) || (pass_wrote(text, rev, k, at) && (nfa.matched(
            nfa.pass_threads(text, looks, rev, pass_read_at(text, rev, at)),
        ) != negative))));
    }
}

/// With no code point left to read, every boundary's bit is written.
proof fn lemma_pass_end<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    negative: bool,
    k: nat,
    cur: SparseSet,
    matched: bool,
    prev: Option<char>,
    rest: Seq<char>,
    index: usize,
    out0: Seq<u64>,
    out: Seq<u64>,
)
    requires
        pass_threaded(nfa, text, rows, rev, k, cur, matched, prev, None, rest, index),
        rows_written(nfa, text, rows_fn(rows), rev, negative, out0, out, k + 1),
    ensures
        rows_written(nfa, text, rows_fn(rows), rev, negative, out0, out, text.len() + 1),
{
    reveal(pass_threaded);
    assert(k == text.len());
}

/// The step over the code point read after `k` starts with an empty
/// next set, the reader one code point on.
proof fn lemma_pass_step_start<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    cur: SparseSet,
    matched: bool,
    prev: Option<char>,
    c: char,
    rest: Seq<char>,
    index0: usize,
    next: SparseSet,
    following: Option<char>,
    rest1: Seq<char>,
    index: usize,
)
    requires
        pass_threaded(nfa, text, rows, rev, k, cur, matched, prev, Some(c), rest, index0),
        next.sound(),
        next.cap() == nfa.insts@.len(),
        next.len == 0,
        read_of(rev, rest, following, rest1),
        index as int == if rev {
            if index0 as int - 1 < 0 {
                0int
            } else {
                index0 - 1
            }
        } else {
            if index0 + 1 > usize::MAX {
                usize::MAX as int
            } else {
                index0 + 1
            }
        },
    ensures
        pass_stepping(nfa, text, rows, rev, k, cur.list(), 0, next, false),
        cur.sound(),
        c == pass_read(text, rev, k),
        pass_reading(text, rev, k + 1, Some(c), following, rest1, index),
        pass_bound(rev, Some(c), following, index) == bound(text, pass_at(text, rev, k + 1) as nat),
{
    reveal(pass_threaded);
    reveal(pass_stepping);
    let list = cur.list();
    let at1 = pass_at(text, rev, k + 1);
    let b = bound(text, at1 as nat);
    assert(list.subrange(0, 0) =~= Seq::<Pc>::empty());
    assert(pcs(list.subrange(0, 0)) =~= ISet::<Pc>::empty());
    assert(nfa.moved(ISet::empty(), c) =~= ISet::<Pc>::empty());
    lemma_closure_none(nfa, b_ah(b), b_lh(rows, b));
    assert(next.pcs() =~= ISet::<Pc>::empty());
    assert(!nfa.matched(next.pcs()));
    if rev {
        assert(rest1 =~= text.subrange(
            0,
            at1 - if following is Some {
                1int
            } else {
                0int
            },
        ));
    } else {
        assert(rest1 =~= text.subrange(
            at1 + if following is Some {
                1int
            } else {
                0int
            },
            text.len() as int,
        ));
    }
    lemma_pass_bound(text, rev, k + 1, Some(c), following, rest1, index);
}

/// The thread a pass examines is an instruction as the validator
/// checked it, and the next set is one a closure can add to.
proof fn lemma_pass_step_at<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    list: Seq<Pc>,
    m: int,
    next: SparseSet,
    matched: bool,
)
    requires
        pass_stepping(nfa, text, rows, rev, k, list, m, next, matched),
        m < list.len(),
    ensures
        nfa.wf(),
        nfa.has(list[m]),
        nfa.inst_wf(list[m]),
        l3_set(
            nfa,
            &next,
            bound(text, pass_at(text, rev, k + 1) as nat),
            rows,
            nfa.moved(pcs(list.subrange(0, m)), pass_read(text, rev, k)),
        ),
{
    reveal(pass_stepping);
    assert(pcs(list).contains(list[m]));
}

/// One thread of a pass examined: if it is a `Set` that holds the code
/// point, the closure of its target has joined the next set; if not, it
/// steps nowhere. The flag says whether the next set holds `Match`.
proof fn lemma_pass_step_moved<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    list: Seq<Pc>,
    m: int,
    next0: SparseSet,
    next: SparseSet,
    m0: bool,
    matched: bool,
)
    requires
        pass_stepping(nfa, text, rows, rev, k, list, m, next0, m0),
        m < list.len(),
        match step_to(nfa, list[m], pass_read(text, rev, k)) {
            Some(to) => closed_or(
                nfa,
                &next0,
                &next,
                bound(text, pass_at(text, rev, k + 1) as nat),
                rows,
                nfa.moved(pcs(list.subrange(0, m)), pass_read(text, rev, k)).insert(to),
                m0,
                matched,
            ),
            None => next == next0 && matched == m0,
        },
    ensures
        pass_stepping(nfa, text, rows, rev, k, list, m + 1, next, matched),
{
    reveal(pass_stepping);
    let c = pass_read(text, rev, k);
    let p = list[m];
    let s0 = pcs(list.subrange(0, m));
    let s1 = pcs(list.subrange(0, m + 1));
    let b = bound(text, pass_at(text, rev, k + 1) as nat);
    assert(list.subrange(0, m + 1) =~= list.subrange(0, m).push(p));
    crate::dfa::lemma_pcs_push(list.subrange(0, m), p);
    assert(pcs(list).contains(p));
    assert(nfa.inst_wf(p));
    match step_to(nfa, p, c) {
        Some(to) => {
            assert(nfa.consumes(p, c, to));
            assert(nfa.moved(s1, c) =~= nfa.moved(s0, c).insert(to));
            lemma_closed_matched(nfa, &next0, &next, b, rows, nfa.moved(s0, c), to, m0, matched);
        },
        None => {
            assert(nfa.moved(s1, c) =~= nfa.moved(s0, c));
        },
    }
}

/// With every thread examined, the next set holds the closure of all
/// that arrive at the next boundary: the pass is at the head of its loop
/// there.
proof fn lemma_pass_step_end<R: Rows>(
    nfa: &Nfa,
    text: Seq<char>,
    rows: &R,
    rev: bool,
    k: nat,
    list: Seq<Pc>,
    next: SparseSet,
    matched: bool,
    c: char,
    following: Option<char>,
    rest1: Seq<char>,
    index: usize,
)
    requires
        pass_stepping(nfa, text, rows, rev, k, list, list.len() as int, next, matched),
        pass_reading(text, rev, k + 1, Some(c), following, rest1, index),
    ensures
        passing(nfa, text, rows, rev, k + 1, next, matched, Some(c), following, rest1, index),
{
    reveal(pass_stepping);
    reveal(passing);
    assert(list.subrange(0, list.len() as int) =~= list);
}
} // verus!

#[cfg(test)]
mod tests;
