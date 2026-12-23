//! L1: a DFA built at compile time, under a budget (`ARCHITECTURE.md`,
//! "L1").
//!
//! **The alphabet.** The scalar values are partitioned into classes so that
//! every set of the pattern is a union of classes (its minterms), refined by
//! the word characters when the pattern holds `\b` or `\B`, and by the line
//! terminators when it holds `^` or `$` under `m`, so that the assertions
//! read a class as they would read its code points. A class is looked up
//! in a 128-entry table for an ASCII code point, and by a binary search over
//! the sorted starts of the intervals above it otherwise. At most 255
//! classes ([`MAX_CLASSES`], so that a class id is a `u8`); a pattern with
//! more keeps L3. The partition is refined set by set, each step a walk over
//! the current intervals; the walks have a work limit ([`ALPHABET_WORK`])
//! past which the pattern keeps L3, so that the alphabet's cost is bounded
//! whatever the pattern (the refinement costs O(S·M) for S distinct sets
//! and M intervals, not `ARCHITECTURE.md`'s O(R·log R)). The limit is one
//! automaton's; the automata of a pattern with lookarounds share twice it
//! ([`Work`], `look.rs`).
//!
//! **States.** Subset construction from L3's NFA, over the classes. A
//! state is the set of NFA instructions alive at a boundary *before* the
//! assertions there are decided, closed over splits only and kept to the
//! instructions that matter (sets, assertions, `Match`), plus the kind of
//! the previous code point: the start of the input, a word character, a
//! line terminator or another, each kept apart only where an assertion of
//! the pattern can tell it from the others (the input start for `^`; the
//! start and line terminators for `^` under `m`; word characters for `\b`
//! and `\B`, and under `i` also U+017F and U+212A, which are word
//! characters there only). A step on a class decides the assertions at the
//! boundary before the code point with both neighbours known (the previous
//! kind from the state, the next from the class), closes over them, and
//! moves every set instruction holding the class; the end of the input is one
//! more step, with the end as the next neighbour, which [`Dfa::eoi`]
//! records per state. The unanchored search is folded in: unless the NFA
//! can only start at the input's start, every state also holds the start
//! closure (`Σ*` before the pattern, Σ every scalar value, line terminators
//! included). A step whose boundary closure reaches `Match` goes to the
//! **accept** state, where `is_match` stops at once (so a pattern that needs
//! the end of the input to decide reaches it only through [`Dfa::eoi`]); a
//! state with nothing left alive is the **dead** state. Both come first
//! ([`DEAD`] 0, [`ACCEPT`] 1), so one comparison detects them.
//!
//! **The budget.** At most [`Options::max_dfa_states`] states (and never
//! more than 65,536, as state ids are `u16`) and at most
//! [`Options::max_dfa_bytes`] bytes of tables, counted while the states are
//! made; and a limit on the construction's work, proportional to the state
//! budget ([`WORK_PER_STATE`]), so that compilation stays bounded for
//! patterns whose states are few but large; the automata of a pattern with
//! lookarounds share the bytes, and twice one DFA's work ([`Work`],
//! `look.rs`). A pattern over any of them is matched by L3; it is never
//! refused ([`Refusal`] says why).
//!
//! **Minimisation** by Valmari and Lehtinen's partition refinement
//! ("Efficient minimization of DFAs with partial transition functions",
//! STACS 2008), Hopcroft's algorithm on a refinable partition of states
//! and one of transitions, O(m·log n) for m transitions and n states. It
//! merges every state equivalent to the dead or the accept state into it.
//!
//! **The validator** ([`Dfa::check`]) checks the tables after construction:
//! every transition names a state, every class id is below the number of
//! classes, the dead and accept states loop on themselves with the right
//! end-of-input verdicts, the start is a state, the interval starts above
//! ASCII are sorted from 128. The matching loop's freedom from panics and
//! its bound rest on that check alone: one class lookup and one table load
//! per code point, plus the end step, so at most n + 1 table steps on a
//! string of n code points, and no allocation.
//!
//! **Lookarounds** (`look.rs`, stage E6). An NFA that reads lookarounds'
//! rows ([`Inst::Look`]) gets a DFA whose **symbol** is a class and the
//! bits of up to [`MAX_LOOK_BITS`] lookarounds at the boundary before the
//! code point (`class << bits | b`), and whose end step reads the bits at
//! the last boundary: a lookaround is decided in the transition function as
//! an assertion is, from what the boundary's input says. Past that many
//! lookarounds, or past the budget (the table grows by 2^bits), the NFA
//! keeps L3. Such a DFA ([`Mode`]) runs the search of a pattern with
//! lookarounds, its main pass ([`Dfa::run_rows`]), or a lookaround's own
//! **pass** ([`Dfa::pass`]): the unanchored search of the body (`Σ*`
//! before it, as above), which never stops and gives, at every boundary,
//! whether a closure there reaches `Match`, as the output of the
//! transition read there (bit [`OUT`] of the table's entry, so a pass has
//! at most 2^15 states) and, at the last boundary, as its end-of-input
//! verdict: a Mealy machine, with no accept state. A lookahead's pass reads
//! right to left, on the body's reversed NFA: its state keeps the kind of
//! the code point read last, the neighbour **after** the boundary, its
//! transition supplies the one before, and its last boundary is the
//! input's start; assertions are decided with the neighbours in their
//! absolute places either way. Minimisation starts from the states with
//! the same outputs (end-of-input verdicts and, for a pass, every
//! transition's output), and the validator checks the dead state's
//! silence.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use core::str::Chars;

use crate::ir::Assertion;
use crate::nfa::{set_contains, Inst, Nfa, Pc};
use crate::options::Options;
use crate::pikevm::{read, set_bit, Counter, NoCount, Rows};
use crate::set::{self, MAX, SURROGATE_FIRST, SURROGATE_LAST};

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::lang::{
    assertion_holds, in_set, is_extra_word, is_line_terminator, is_word, no_rows, ordered, pcs,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// The dead state: no match can follow.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const DEAD: u16 = 0;
/// The accept state: the pattern has matched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ACCEPT: u16 = 1;
/// The most classes an alphabet may have (ids are `u8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_CLASSES: usize = 255;
/// State ids are `u16`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_STATE_IDS: usize = 1 << 16;
/// A pass's table entry: the output (a closure at the boundary reached
/// `Match`) in this bit, the next state below it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const OUT: u16 = 1 << 15;
/// A pass's state ids are below [`OUT`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_PASS_STATE_IDS: usize = 1 << 15;
/// The most lookaround bits a symbol holds: the table grows by 2^bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_LOOK_BITS: usize = 6;
/// The work one DFA's alphabet may take: intervals walked, in all. It is
/// one automaton's limit; the automata of a pattern with lookarounds share
/// twice this between them (`look.rs`), so that a pattern's alphabets take
/// at most 2^23 units of work in all, whatever k.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ALPHABET_WORK: u64 = 1 << 22;
/// The construction's work allowed per state of the budget: instructions
/// visited in closures, set instructions tested per class, and the lengths
/// of the state sets stored.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const WORK_PER_STATE: u64 = 1 << 14;

/// The work a construction may still spend, from which it takes what it
/// spends, whether it succeeds or not: shared by the automata of a pattern
/// with lookarounds (`look.rs`). Each construction is held besides to one
/// DFA's limits ([`Work::one`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Work {
    /// Subset construction's: instructions visited in closures, set
    /// instructions tested per class, and the lengths of the state sets
    /// stored.
    pub(crate) construction: u64,
    /// The alphabet's refinement: intervals walked.
    pub(crate) alphabet: u64,
}

impl Work {
    /// One DFA's limits under `opts`: [`WORK_PER_STATE`] per state of the
    /// state budget for its construction, and [`ALPHABET_WORK`] for its
    /// alphabet.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.construction == opts.max_dfa_states * WORK_PER_STATE,
            r.alphabet == ALPHABET_WORK,
    ))]
    pub(crate) fn one(opts: &Options) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! { lemma_consts(); }
        Self {
            construction: u64::from(opts.max_dfa_states).saturating_mul(WORK_PER_STATE),
            alphabet: ALPHABET_WORK,
        }
    }
}

/// Why a DFA was not built: the pattern keeps L3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Refusal {
    /// More than [`MAX_CLASSES`] classes, or the alphabet's work limit
    /// (with lookarounds, the automaton's share of it: `look.rs`).
    Classes,
    /// More than [`Options::max_dfa_states`] states.
    States,
    /// More than [`Options::max_dfa_bytes`] bytes (with lookarounds, the
    /// bytes left by the pattern's other tables).
    Bytes,
    /// The construction's work limit (with lookarounds, the automaton's
    /// share of it).
    Work,
    /// The NFA reads more than [`MAX_LOOK_BITS`] lookarounds' rows.
    Lookarounds,
    /// The tables failed the validator, or the NFA was malformed: a bug,
    /// kept from becoming a panic.
    Invalid,
}

// ---------------------------------------------------------------------------
// The alphabet.

/// The partition of the scalar values into classes.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Alphabet {
    /// The class of each ASCII code point.
    ascii: [u8; 128],
    /// The first code point of each interval from 128 up, sorted, the
    /// first 128; each interval runs to the next start, the last to
    /// [`MAX`].
    starts: Vec<u32>,
    /// The class of each interval of `starts`.
    classes: Vec<u8>,
    /// The number of classes, 1 to [`MAX_CLASSES`].
    len: usize,
}

impl Alphabet {
    /// The class of `c`.
    // Verus (P1): below 256, whatever the tables hold; `partition_point` is
    // std's, TRUSTED to return within the slice (`trusted.rs`).
    // (P4): proven to be the specification's class (`Alphabet::spec_class`)
    // where the starts are in order; `partition_point` is TRUSTED to give
    // the partition point of a slice its predicate partitions, as its
    // documentation says, and `u32::from` to give a character's code
    // point (`trusted.rs`). For that the predicate is bound first, and the
    // closures' parameter and result types are written out, so that their
    // postconditions can be stated.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r < 256,
            self.sorted() ==> r == self.spec_class(c),
    ))]
    #[inline]
    pub(crate) fn class(&self, c: char) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! { crate::trusted::axiom_char_code(); }
        let c = u32::from(c);
        let id = if c < 128 {
            self.ascii.get(c as usize).copied()
        } else {
            let below = {
                #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (*s <= c)))]
                |s: &u32| -> bool { *s <= c }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.sorted() {
                    lemma_count_le(self.starts@, c);
                    assert(crate::trusted::partitioned_at(
                        self.starts@,
                        below,
                        count_le(self.starts@, c) as int,
                    ));
                }
            }
            let i = self.starts.partition_point(below);
            i.checked_sub(1)
                .and_then(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                        ensures
                            i < self.classes@.len() ==> r == Some(&self.classes@[i as int]),
                            i >= self.classes@.len() ==> r is None,
                    ))]
                    |i: usize| -> Option<&u8> { self.classes.get(i) },
                )
                .copied()
        };
        usize::from(id.unwrap_or(0))
    }

    /// The number of classes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.n_classes()))]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The bytes of the lookup tables.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.size()))]
    fn bytes(&self) -> usize {
        self.starts.len().saturating_mul(5).saturating_add(128)
    }
}

/// What the construction needs of the alphabet besides the lookup: one code
/// point of each class, each class's kind, and the classes of each set.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Classes {
    alphabet: Alphabet,
    /// The kind of each class's code points ([`K_WORD`], [`K_WORD_I`],
    /// [`K_LT`] or [`K_OTHER`], before projection).
    kind: Vec<u8>,
    /// For each distinct set, the classes it holds, as a bitmap.
    holds: Vec<[u64; 4]>,
}

/// The partition while it is refined: pieces of the scalar values, each
/// from `cuts[i]` to the next cut (the last to [`MAX`]), with a class.
// Verus (P3b): what the proof keeps of it is `Refiner::wf`: a class for
// each piece, 1 to `MAX_CLASSES` classes, the work within its limit, at
// most `ALPHABET_WORK`, and at most `work + 1` pieces, since a refinement
// charges for every piece it can make; so the pieces, and the counts of
// them, are bounded.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Refiner {
    cuts: Vec<u32>,
    cls: Vec<u8>,
    classes: usize,
    /// The work spent, and the work allowed (at most [`ALPHABET_WORK`]).
    work: u64,
    cap: u64,
}

/// Whether the piece from `lo` to `hi` holds surrogates only, which no
/// string holds: such a piece never decides a class.
// Verus (P4): its result stated, for the refinement's proof.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (lo >= SURROGATE_FIRST && hi <= SURROGATE_LAST),
))]
fn surrogates_only(lo: u32, hi: u32) -> bool {
    lo >= SURROGATE_FIRST && hi <= SURROGATE_LAST
}

impl Refiner {
    /// One class of every scalar value, with `cap` units of work allowed.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            cap <= ALPHABET_WORK,
        ensures
            r.wf(),
            r.work == 0,
            r.cap == cap,
            r.is_new(),
    ))]
    fn new(cap: u64) -> Self {
        Self {
            cuts: vec![0],
            cls: vec![0],
            classes: 1,
            work: 0,
            cap,
        }
    }

    /// The last code point of piece `i`.
    // Verus (P4): its result stated (`spec_end`); for that the closure's
    // parameter and result types are written out, where it was
    // `|&next| next.saturating_sub(1)`, so that it can carry its
    // postcondition.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            i < usize::MAX,
        ensures
            r == spec_end(cuts@, i as int),
    ))]
    fn piece_end(cuts: &[u32], i: usize) -> u32 {
        cuts.get(i + 1).map_or(
            MAX,
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r == (if next == 0 { 0u32 } else { (next - 1) as u32 }),
            ))]
            |&next: &u32| -> u32 { next.saturating_sub(1) },
        )
    }

    /// Refines the partition so that `set` (sorted, disjoint, not adjacent,
    /// no surrogates) is a union of classes.
    // Verus (P3b): the merge of the pieces and the set's bounds ends as
    // one of them moves on at every step, and makes at most as many pieces
    // as both have, which the work charged first covers; a class is made
    // only below `MAX_CLASSES`.
    // (P4): of a partition and a set as the validator checks one, it
    // leaves a partition that refines the one before, for which the set is
    // a union of classes (`refines`, `uniform`, over the scalar values).
    // The merge gives every code point a piece of its old class that lies
    // in the set exactly when it does (`merged`); a class with pieces on
    // both sides that hold scalar values gets a new id, one for each such
    // class (`flagged`, `renaming`); and joining neighbours of one class
    // changes no code point's class (`joined`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).work >= old(self).work,
            final(self).cap == old(self).cap,
            r is Ok ==> final(self).wf(),
            r is Ok && old(self).parts() && ordered(set@) ==> {
                &&& final(self).parts()
                &&& refines(final(self).cuts@, final(self).cls@, old(self).cuts@, old(self).cls@)
                &&& uniform(final(self).cuts@, final(self).cls@, set@)
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn refine(&mut self, set: &[(u32, u32)]) -> Result<(), Refusal> {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_intervals_len(set);
            lemma_consts();
        }
        // Verus (P4): the partition before, and whether the refinement
        // is one the proof speaks of; what the loops keep for it, they
        // keep under `ok`.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cuts0 = self.cuts@;
            let ghost cls0 = self.cls@;
            let ghost n0 = self.classes as int;
            let ghost ok = refining(cuts0, cls0, n0, set@);
        }
        self.work = self
            .work
            .saturating_add((self.cuts.len() + 2 * set.len()) as u64);
        if self.work > self.cap {
            return Err(Refusal::Classes);
        }
        // The set's bounds, entering and leaving in turn (the intervals do
        // not touch, so the list is strictly increasing).
        let mut points: Vec<u32> = Vec::with_capacity(2 * set.len());
        #[cfg(verus_keep_ghost)]
        proof! { lemma_bounds_start(points@, set@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                points@.len() <= 2 * it.index(),
                it.seq().len() == set@.len(),
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == set@[q],
                ok ==> bounds(points@, set@, it.index() as int),
        ))]
        for &(lo, hi) in set {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost points0 = points@; }
            points.push(lo);
            if hi < MAX {
                points.push(hi + 1);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_bounds_step(cuts0, cls0, n0, points0, set@, it.index() as int, lo, hi, points@);
                }
            }
        }
        // The pieces with the set's bounds inserted, each with its class
        // and whether it lies in the set.
        let mut cuts: Vec<u32> = Vec::with_capacity(self.cuts.len() + points.len());
        let mut cls: Vec<u8> = Vec::with_capacity(cuts.capacity());
        let mut inside: Vec<bool> = Vec::with_capacity(cuts.capacity());
        let (mut i, mut j) = (0usize, 0usize);
        let (mut cur_cls, mut cur_in) = (0u8, false);
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_merge_start(cuts0, cls0, n0, points@, set@, cuts@, cls@, inside@);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.cuts@ == cuts0,
                self.cls@ == cls0,
                ok ==> bounds(points@, set@, set@.len() as int),
                i <= self.cuts@.len(),
                j <= points@.len(),
                cuts@.len() <= i + j,
                cls@.len() == cuts@.len(),
                inside@.len() == cuts@.len(),
                ok ==> merged(
                    cuts0,
                    cls0,
                    n0,
                    points@,
                    set@,
                    i as int,
                    j as int,
                    cuts@,
                    cls@,
                    inside@,
                    cur_cls,
                    cur_in,
                ),
            decreases self.cuts@.len() - i + points@.len() - j,
        ))]
        loop {
            let a = self.cuts.get(i).copied();
            let b = points.get(j).copied();
            let p = match (a, b) {
                (None, None) => break,
                (Some(x), None) => x,
                (None, Some(y)) => y,
                (Some(x), Some(y)) => x.min(y),
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost i1 = i as int;
                let ghost j1 = j as int;
                let ghost cuts1 = cuts@;
                let ghost cls1 = cls@;
                let ghost inside1 = inside@;
                let ghost cur_cls1 = cur_cls;
                let ghost cur_in1 = cur_in;
            }
            if a == Some(p) {
                cur_cls = self.cls.get(i).copied().ok_or(Refusal::Invalid)?;
                i += 1;
            }
            if b == Some(p) {
                cur_in = !cur_in;
                j += 1;
            }
            cuts.push(p);
            cls.push(cur_cls);
            inside.push(cur_in);
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_merge_step(
                        cuts0,
                        cls0,
                        n0,
                        points@,
                        set@,
                        i1,
                        j1,
                        cuts1,
                        cls1,
                        inside1,
                        cur_cls1,
                        cur_in1,
                        p,
                        i as int,
                        j as int,
                        cuts@,
                        cls@,
                        inside@,
                        cur_cls,
                        cur_in,
                    );
                }
            }
        }
        // The classes with pieces both in and out of the set split: the
        // pieces in it take a new class.
        let mut has_in = [false; 256];
        let mut has_out = [false; 256];
        #[cfg(verus_keep_ghost)]
        proof! { lemma_flag_start(cuts@, cls@, inside@, has_in@, has_out@); }
        // Verus (P3b): by index, where it was `cls.iter().zip(&inside)
        // .enumerate()` (here and below), which this Verus's vstd does not
        // specify; it stops where the shorter list ends, as `zip` did.
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                cls@.len() == cuts@.len(),
                ok ==> flagged(cuts@, cls@, inside@, has_in@, has_out@, it.index() as int),
        ))]
        for k in 0..cls.len() {
            let (Some(&c), Some(&inn)) = (cls.get(k), inside.get(k)) else {
                break;
            };
            let lo = cuts.get(k).copied().unwrap_or(0);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost in1 = has_in@;
                let ghost out1 = has_out@;
            }
            // Verus (P3b): the rest under `if !`, where it followed
            // `continue` (here and below), which this Verus does not
            // support in a `for` loop.
            if !surrogates_only(lo, Self::piece_end(&cuts, k)) {
                let flag = if inn { &mut has_in } else { &mut has_out };
                if let Some(f) = flag.get_mut(usize::from(c)) {
                    *f = true;
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_flag_step(cuts@, cls@, inside@, in1, out1, k as int, has_in@, has_out@);
                }
            }
        }
        let mut renamed = [0u8; 256];
        #[cfg(verus_keep_ghost)]
        proof! { lemma_rename_start(renamed@, has_in@, has_out@, n0); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                1 <= self.classes <= MAX_CLASSES,
                self.cap == old(self).cap,
                self.work == old(self).work + old(self).cuts@.len() + 2 * set@.len(),
                it.seq().len() == n0,
                ok ==> renaming(renamed@, has_in@, has_out@, n0, it.index() as int, self.classes as int),
        ))]
        for c in 0..self.classes {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost renamed1 = renamed@;
                let ghost n = self.classes as int;
            }
            if has_in.get(c) == Some(&true) && has_out.get(c) == Some(&true) {
                if self.classes >= MAX_CLASSES {
                    return Err(Refusal::Classes);
                }
                // Below MAX_CLASSES <= 255: fits a u8.
                let id = u8::try_from(self.classes).map_err(|_| Refusal::Classes)?;
                if let Some(r) = renamed.get_mut(c) {
                    *r = id;
                }
                self.classes += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_rename_step(
                        renamed1,
                        has_in@,
                        has_out@,
                        n0,
                        c as int,
                        n,
                        renamed@,
                        self.classes as int,
                    );
                }
            }
        }
        // Rename, and merge neighbouring pieces of one class.
        self.cuts.clear();
        self.cls.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost n1 = self.classes as int; }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_join_start(
                    cuts0,
                    cls0,
                    n0,
                    points@,
                    set@,
                    cuts@,
                    cls@,
                    inside@,
                    cur_cls,
                    cur_in,
                    renamed@,
                    self.cuts@,
                    self.cls@,
                    n1,
                );
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                1 <= self.classes <= MAX_CLASSES,
                self.cap == old(self).cap,
                self.work == old(self).work + old(self).cuts@.len() + 2 * set@.len(),
                self.cuts@.len() == self.cls@.len(),
                self.cuts@.len() <= k,
                self.classes == n1,
                ok ==> joined(
                    cuts@,
                    cls@,
                    inside@,
                    renamed@,
                    it.index() as int,
                    self.cuts@,
                    self.cls@,
                    n1,
                ),
        ))]
        for k in 0..cls.len() {
            let (Some(&c), Some(&inn)) = (cls.get(k), inside.get(k)) else {
                break;
            };
            let r = renamed.get(usize::from(c)).copied().unwrap_or(0);
            let c = if inn && r != 0 { r } else { c };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost out_cuts = self.cuts@;
                let ghost out_cls = self.cls@;
            }
            if self.cls.last() != Some(&c) {
                self.cuts.push(cuts.get(k).copied().unwrap_or(0));
                self.cls.push(c);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_join_step(
                        cuts0,
                        cls0,
                        n0,
                        points@,
                        set@,
                        cuts@,
                        cls@,
                        inside@,
                        cur_cls,
                        cur_in,
                        has_in@,
                        has_out@,
                        renamed@,
                        k as int,
                        out_cuts,
                        out_cls,
                        n1,
                        c,
                        self.cuts@,
                        self.cls@,
                    );
                }
            }
        }
        // Verus (P4): the partition left refines the one before, and the
        // set is a union of its classes.
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_refined(
                    cuts0,
                    cls0,
                    n0,
                    points@,
                    set@,
                    cuts@,
                    cls@,
                    inside@,
                    cur_cls,
                    cur_in,
                    has_in@,
                    has_out@,
                    renamed@,
                    n1,
                    self.cuts@,
                    self.cls@,
                );
            }
            assert(ok == (parted(cuts0, cls0, n0) && ordered(set@))) by {
                reveal(refining);
            }
        }
        Ok(())
    }

    /// The alphabet, a code point of each class (the first scalar value of
    /// its first piece that holds one), and each class's kind.
    // Verus (P3b): as many classes, kinds and representatives as the
    // refiner has classes, and a bitmap for each set; at most as many
    // intervals above ASCII as pieces.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Ok(c) ==> {
                &&& c.alphabet.n_classes() == self.classes
                &&& c.alphabet.starts@.len() <= self.cuts@.len()
                &&& c.kind@.len() == self.classes
                &&& c.holds@.len() == sets@.len()
            },
            // (P4): the alphabet of a partition refined by the sets and
            // the needs models them (`Classes::models`).
            r matches Ok(c) ==> forall|needs: Needs| #[trigger]
                self.done(views(sets@), needs) ==> c.models(views(sets@), needs),
    ))]
    #[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn finish(self, sets: &[&[(u32, u32)]]) -> Result<Classes, Refusal> {
        #[cfg(verus_keep_ghost)]
        proof! { lemma_consts(); }
        // Verus (P4): whether the refiner holds a partition (`parted`), as
        // one refined from a new refiner by sets in order does; what the
        // loops keep for the alphabet's meaning, they keep under it.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost parts = parted(self.cuts@, self.cls@, self.classes as int);
        }
        let n = self.classes;
        let mut rep: Vec<Option<u32>> = vec![None; n];
        let mut ascii = [0u8; 128];
        let mut starts: Vec<u32> = Vec::new();
        let mut classes: Vec<u8> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            if parts {
                lemma_fill_start(self.cuts@, self.cls@, n as int, rep@, ascii@, starts@, classes@);
            }
        }
        // Verus (P3b): the index counted by hand, where it was
        // `enumerate`, which this Verus's vstd does not specify.
        let mut k = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                k == it.index(),
                it.seq().len() == self.cls@.len(),
                self.cls@.len() == self.cuts@.len(),
                rep@.len() == n,
                starts@.len() <= k,
                // (P4): the tables of the pieces so far (`filled`).
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == self.cls@[q],
                parts ==> filled(self.cuts@, self.cls@, k as int, rep@, ascii@, starts@, classes@),
        ))]
        for &c in self.cls.iter() {
            let lo = self.cuts.get(k).copied().unwrap_or(0);
            let hi = Self::piece_end(&self.cuts, k);
            // The first scalar value of the piece, if it has one.
            let scalar = if !(SURROGATE_FIRST..=SURROGATE_LAST).contains(&lo) {
                Some(lo)
            } else if hi > SURROGATE_LAST {
                Some(SURROGATE_LAST + 1)
            } else {
                None
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost rep0 = rep@;
                let ghost ascii0 = ascii@;
                let ghost starts0 = starts@;
                let ghost classes0 = classes@;
            }
            if let (Some(slot), Some(s)) = (rep.get_mut(usize::from(c)), scalar) {
                if slot.is_none() {
                    *slot = Some(s);
                }
            }
            // Verus (P4): `lo..hi.min(127) + 1`, where it was
            // `lo..=hi.min(127)`, whose iterator this Verus's vstd does not
            // specify: the same code points, the end being at most 127.
            #[cfg_attr(verus_keep_ghost, verus_spec(at =>
                invariant
                    forall|b: int| 0 <= b < 128 ==> ascii@[b] == (if lo <= b < lo + at.index() {
                        c
                    } else {
                        ascii0[b]
                    }),
            ))]
            for a in lo..hi.min(127) + 1 {
                if let Some(x) = ascii.get_mut(a as usize) {
                    *x = c;
                }
            }
            if hi >= 128 {
                starts.push(lo.max(128));
                classes.push(c);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if parts {
                    lemma_fill_step(
                        self.cuts@,
                        self.cls@,
                        n as int,
                        k as int,
                        rep0,
                        ascii0,
                        starts0,
                        classes0,
                        rep@,
                        ascii@,
                        starts@,
                        classes@,
                    );
                }
            }
            k += 1;
        }
        // Verus (P3b): a loop, where it was
        // `rep.into_iter().collect::<Option<Vec<u32>>>()`, which this
        // Verus's vstd does not specify (nor `map` and `collect` for the
        // kinds and the sets' bitmaps below); the first class without a
        // code point is refused, as `collect` stopped at it.
        let mut reps: Vec<u32> = Vec::with_capacity(rep.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == rep@.len(),
                reps@.len() == it.index(),
                // (P4): every class so far has its code point.
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == rep@[q],
                forall|q: int| 0 <= q < reps@.len() ==> rep@[q] == Some(#[trigger] reps@[q]),
        ))]
        for &r in rep.iter() {
            reps.push(r.ok_or(Refusal::Invalid)?);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost opt = rep@; }
        let rep = reps;
        let mut kind: Vec<u8> = Vec::with_capacity(rep.len());
        #[cfg(verus_keep_ghost)]
        proof! { lemma_fixed_sets(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == rep@.len(),
                kind@.len() == it.index(),
                // (P4): each class's kind is that of its code point.
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == rep@[q],
                forall|q: int| 0 <= q < kind@.len() ==> #[trigger] kind@[q] == kind_of(rep@[q]),
        ))]
        for &r in rep.iter() {
            kind.push(if set_contains(set::WORD, r) {
                K_WORD
            } else if set_contains(set::WORD_IGNORE_CASE, r) {
                K_WORD_I
            } else if set_contains(set::LINE_TERMINATOR, r) {
                K_LT
            } else {
                K_OTHER
            });
        }
        let mut holds: Vec<[u64; 4]> = Vec::with_capacity(sets.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == sets@.len(),
                holds@.len() == it.index(),
                // (P4): each set's bitmap so far holds the classes whose
                // code point the set holds.
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == sets@[q],
                forall|q: int, d: int|
                    0 <= q < holds@.len() && 0 <= d < rep@.len() && ordered(sets@[q]@) ==> (#[trigger] class_bit(
                        holds@[q],
                        d,
                    ) <==> in_set(sets@[q]@, rep@[d])),
        ))]
        for s in sets.iter() {
            let mut bits = [0u64; 4];
            let mut c = 0usize;
            #[cfg(verus_keep_ghost)]
            proof! { lemma_no_bit(bits); }
            #[cfg_attr(verus_keep_ghost, verus_spec(it2 =>
                invariant
                    c == it2.index(),
                    it2.seq().len() == rep@.len(),
                    forall|q: int| 0 <= q < it2.seq().len() ==> *(#[trigger] it2.seq()[q]) == rep@[q],
                    forall|d: int|
                        0 <= d < c && ordered(s@) ==> (#[trigger] class_bit(bits, d) <==> in_set(s@, rep@[d])),
                    forall|d: int| c <= d < 256 ==> !#[trigger] class_bit(bits, d),
            ))]
            for &r in rep.iter() {
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost before = bits; }
                if set_contains(s, r) {
                    if let Some(w) = bits.get_mut(c / 64) {
                        *w |= 1 << (c % 64);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! { lemma_set_bit(before, bits, c); }
                }
                c += 1;
            }
            holds.push(bits);
        }
        let made = Classes {
            alphabet: Alphabet {
                ascii,
                starts,
                classes,
                len: n,
            },
            kind,
            holds,
        };
        // Verus (P4): the alphabet of a refined partition models the sets.
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|needs: Needs| #[trigger]
                self.done(views(sets@), needs) implies made.models(views(sets@), needs) by {
                lemma_models(self, made, opt, rep@, views(sets@), needs);
            }
        }
        Ok(made)
    }
}

// Verus only (P3b): the alphabet's counts, and what the refinement keeps of
// its partition; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Alphabet {
    /// The number of classes.
    pub(crate) closed spec fn n_classes(&self) -> usize {
        self.len
    }

    /// The bytes of the lookup tables, as [`Alphabet::bytes`] counts them.
    pub(crate) closed spec fn size(&self) -> usize {
        (self.starts@.len() as usize).saturating_mul(5).saturating_add(128)
    }
}

impl Refiner {
    /// A class for each piece, 1 to `MAX_CLASSES` classes, the work within
    /// its limit, at most `ALPHABET_WORK`, and at most `work + 1` pieces.
    spec fn wf(&self) -> bool {
        &&& self.cuts@.len() == self.cls@.len()
        &&& 1 <= self.classes <= MAX_CLASSES
        &&& self.work <= self.cap <= ALPHABET_WORK
        &&& self.cuts@.len() <= self.work + 1
    }
}
} // verus!

// Verus only (P4): the alphabet against the sets (`docs/VERIFICATION.md`,
// P4, link 3): the class a partition gives a code point, what a refinement
// keeps of it, and why the alphabet finished from a refined partition
// models the sets (`Classes::models`); erased by plain rustc.
//
// What the loops of `Refiner::refine` and `Refiner::finish` keep (`bounds`,
// `merged`, `flagged`, `renaming`, `joined`, `filled`) and `parted` are
// opaque: the two functions hand them from one lemma to the next, and only
// the lemmas open them, so that their quantifiers stay out of the
// functions' own proofs.
#[cfg(verus_keep_ghost)]
verus! {

/// A scalar value: a code point that is not a surrogate, what a `char`
/// holds. The classes are told apart over these only: no string holds a
/// surrogate.
spec fn scalar(u: u32) -> bool {
    u <= MAX && !(SURROGATE_FIRST <= u && u <= SURROGATE_LAST)
}

/// Cuts in strictly increasing order.
spec fn ascending(cuts: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < cuts.len() ==> cuts[i] < cuts[j]
}

/// The piece that holds the code point `u`: that of the last cut at most
/// `u`, for cuts in order.
spec fn piece(cuts: Seq<u32>, u: u32) -> int {
    count_le(cuts, u) - 1
}

/// The class a partition gives the code point `u`: its piece's.
spec fn class_at(cuts: Seq<u32>, cls: Seq<u8>, u: u32) -> u8 {
    cls[piece(cuts, u)]
}

/// The last code point of piece `i`, as `Refiner::piece_end` computes it.
spec fn spec_end(cuts: Seq<u32>, i: int) -> u32 {
    if i + 1 < cuts.len() {
        if cuts[i + 1] == 0 {
            0
        } else {
            (cuts[i + 1] - 1) as u32
        }
    } else {
        MAX
    }
}

/// A partition of the code points: pieces from 0 on, their cuts in
/// strictly increasing order and within the code points, each with a class
/// below `n`.
#[verifier::opaque]
spec fn parted(cuts: Seq<u32>, cls: Seq<u8>, n: int) -> bool {
    &&& cuts.len() == cls.len()
    &&& cuts.len() > 0
    &&& cuts[0] == 0
    &&& ascending(cuts)
    &&& forall|k: int| 0 <= k < cuts.len() ==> #[trigger] cuts[k] <= MAX
    &&& forall|k: int| 0 <= k < cls.len() ==> (#[trigger] cls[k] as int) < n
}

/// Whether `set` is a union of classes, as far as the scalar values go:
/// two scalar values of one class are both in it or both out of it.
#[verifier::opaque]
spec fn uniform(cuts: Seq<u32>, cls: Seq<u8>, set: Seq<(u32, u32)>) -> bool {
    forall|u: u32, v: u32|
        scalar(u) && scalar(v) && #[trigger] class_at(cuts, cls, u) == #[trigger] class_at(cuts, cls, v)
            ==> (in_set(set, u) <==> in_set(set, v))
}

/// Whether the partition `(cuts2, cls2)` refines `(cuts1, cls1)` over the
/// scalar values: two of one class of the first are of one class of the
/// second.
#[verifier::opaque]
spec fn refines(cuts2: Seq<u32>, cls2: Seq<u8>, cuts1: Seq<u32>, cls1: Seq<u8>) -> bool {
    forall|u: u32, v: u32|
        scalar(u) && scalar(v) && #[trigger] class_at(cuts2, cls2, u) == #[trigger] class_at(cuts2, cls2, v)
            ==> class_at(cuts1, cls1, u) == class_at(cuts1, cls1, v)
}

impl Refiner {
    /// The refiner holds a partition ([`parted`]): what a new refiner
    /// holds, and what a refinement by a set in order keeps.
    spec fn parts(&self) -> bool {
        parted(self.cuts@, self.cls@, self.classes as int)
    }
}

/// A new refiner holds a partition: one piece, one class.
proof fn lemma_new_parted(r: Refiner)
    requires
        r.is_new(),
    ensures
        r.parts(),
{
    reveal(parted);
}

/// The piece of `u` holds it: it starts at most at `u`, and the next
/// starts after `u`.
proof fn lemma_piece(cuts: Seq<u32>, u: u32)
    requires
        ascending(cuts),
        cuts.len() > 0,
        cuts[0] == 0,
    ensures
        0 <= piece(cuts, u) < cuts.len(),
        cuts[piece(cuts, u)] <= u,
        piece(cuts, u) + 1 < cuts.len() ==> u < cuts[piece(cuts, u) + 1],
{
    lemma_count_le(cuts, u);
    if count_le(cuts, u) == 0 {
        assert(cuts[0] > u);
    }
}

/// A piece that holds `u` is its piece.
proof fn lemma_piece_is(cuts: Seq<u32>, k: int, u: u32)
    requires
        ascending(cuts),
        0 <= k < cuts.len(),
        cuts[k] <= u,
        k + 1 < cuts.len() ==> u < cuts[k + 1],
    ensures
        piece(cuts, u) == k,
{
    lemma_count_le(cuts, u);
    let c = count_le(cuts, u) as int;
    if c <= k {
        assert(cuts[k] > u);
    } else if c > k + 1 {
        assert(cuts[k + 1] <= u);
    }
}

/// A cut pushed counts for the code points from it on, and for no other.
proof fn lemma_piece_push(cuts: Seq<u32>, p: u32, u: u32)
    ensures
        count_le(cuts.push(p), u) == count_le(cuts, u) + if p <= u { 1int } else { 0int },
{
    assert(cuts.push(p).drop_last() =~= cuts);
}

/// Two scalar values of one class are both in a set the partition is
/// uniform for, or both out of it.
proof fn lemma_uniform_at(cuts: Seq<u32>, cls: Seq<u8>, set: Seq<(u32, u32)>, u: u32, v: u32)
    requires
        uniform(cuts, cls, set),
        scalar(u),
        scalar(v),
        class_at(cuts, cls, u) == class_at(cuts, cls, v),
    ensures
        in_set(set, u) <==> in_set(set, v),
{
    reveal(uniform);
}

/// A refinement keeps every set the partition was uniform for.
proof fn lemma_refines_keeps(cuts2: Seq<u32>, cls2: Seq<u8>, cuts1: Seq<u32>, cls1: Seq<u8>, set: Seq<(u32, u32)>)
    requires
        refines(cuts2, cls2, cuts1, cls1),
        uniform(cuts1, cls1, set),
    ensures
        uniform(cuts2, cls2, set),
{
    reveal(uniform);
    reveal(refines);
}

/// A refinement keeps the partition uniform for each of the first `n`
/// sets of a list.
proof fn lemma_refines_keeps_all(
    cuts2: Seq<u32>,
    cls2: Seq<u8>,
    cuts1: Seq<u32>,
    cls1: Seq<u8>,
    sets: Seq<Seq<(u32, u32)>>,
    n: int,
)
    requires
        refines(cuts2, cls2, cuts1, cls1),
        forall|q: int| 0 <= q < n ==> uniform(cuts1, cls1, #[trigger] sets[q]),
    ensures
        forall|q: int| 0 <= q < n ==> uniform(cuts2, cls2, #[trigger] sets[q]),
{
    assert forall|q: int| 0 <= q < n implies uniform(cuts2, cls2, #[trigger] sets[q]) by {
        lemma_refines_keeps(cuts2, cls2, cuts1, cls1, sets[q]);
    }
}

// ---------------------------------------------------------------------
// The fixed sets, and a class's kind.

/// The fixed sets the assertions read are as the validator checks a set,
/// and hold the code points ECMA-262 names (`lang::is_word`,
/// `is_extra_word`, `is_line_terminator`, here over code points).
proof fn lemma_fixed_sets()
    ensures
        ordered(set::spec_word()),
        ordered(set::spec_word_ignore_case()),
        ordered(set::spec_line_terminator()),
        forall|u: u32| #[trigger]
            in_set(set::spec_word(), u) <==> (0x30 <= u && u <= 0x39) || (0x41 <= u && u <= 0x5A) || u == 0x5F || (
            0x61 <= u && u <= 0x7A),
        forall|u: u32| #[trigger]
            in_set(set::spec_word_ignore_case(), u) <==> (0x30 <= u && u <= 0x39) || (0x41 <= u && u <= 0x5A) || u
                == 0x5F || (0x61 <= u && u <= 0x7A) || u == 0x17F || u == 0x212A,
        forall|u: u32| #[trigger]
            in_set(set::spec_line_terminator(), u) <==> u == 0x0A || u == 0x0D || u == 0x2028 || u == 0x2029,
{
    let w = set::spec_word();
    let wi = set::spec_word_ignore_case();
    let lt = set::spec_line_terminator();
    assert forall|u: u32| #[trigger]
        in_set(w, u) <==> (0x30 <= u && u <= 0x39) || (0x41 <= u && u <= 0x5A) || u == 0x5F || (0x61 <= u && u
            <= 0x7A) by {
        if 0x30 <= u && u <= 0x39 {
            assert(w[0].0 <= u && u <= w[0].1);
        }
        if 0x41 <= u && u <= 0x5A {
            assert(w[1].0 <= u && u <= w[1].1);
        }
        if u == 0x5F {
            assert(w[2].0 <= u && u <= w[2].1);
        }
        if 0x61 <= u && u <= 0x7A {
            assert(w[3].0 <= u && u <= w[3].1);
        }
    }
    assert forall|u: u32| #[trigger]
        in_set(wi, u) <==> (0x30 <= u && u <= 0x39) || (0x41 <= u && u <= 0x5A) || u == 0x5F || (0x61 <= u && u
            <= 0x7A) || u == 0x17F || u == 0x212A by {
        if 0x30 <= u && u <= 0x39 {
            assert(wi[0].0 <= u && u <= wi[0].1);
        }
        if 0x41 <= u && u <= 0x5A {
            assert(wi[1].0 <= u && u <= wi[1].1);
        }
        if u == 0x5F {
            assert(wi[2].0 <= u && u <= wi[2].1);
        }
        if 0x61 <= u && u <= 0x7A {
            assert(wi[3].0 <= u && u <= wi[3].1);
        }
        if u == 0x17F {
            assert(wi[4].0 <= u && u <= wi[4].1);
        }
        if u == 0x212A {
            assert(wi[5].0 <= u && u <= wi[5].1);
        }
    }
    assert forall|u: u32| #[trigger]
        in_set(lt, u) <==> u == 0x0A || u == 0x0D || u == 0x2028 || u == 0x2029 by {
        if u == 0x0A {
            assert(lt[0].0 <= u && u <= lt[0].1);
        }
        if u == 0x0D {
            assert(lt[1].0 <= u && u <= lt[1].1);
        }
        if u == 0x2028 || u == 0x2029 {
            assert(lt[2].0 <= u && u <= lt[2].1);
        }
    }
}

/// The kind `Refiner::finish` gives a class whose code point is `r`: the
/// first of the fixed sets that holds it.
spec fn kind_of(r: u32) -> u8 {
    if in_set(set::spec_word(), r) {
        K_WORD
    } else if in_set(set::spec_word_ignore_case(), r) {
        K_WORD_I
    } else if in_set(set::spec_line_terminator(), r) {
        K_LT
    } else {
        K_OTHER
    }
}

// ---------------------------------------------------------------------
// `Refiner::finish`: the lookup tables, the classes' code points, the
// kinds and the bitmaps.

/// The first scalar value of a piece from `lo` to `hi`, if it has one, as
/// `Refiner::finish` computes it.
spec fn first_scalar(lo: u32, hi: u32) -> Option<u32> {
    if !(SURROGATE_FIRST <= lo && lo <= SURROGATE_LAST) {
        Some(lo)
    } else if hi > SURROGATE_LAST {
        Some((SURROGATE_LAST + 1) as u32)
    } else {
        None
    }
}

/// What `Refiner::finish` has made of the first `k` pieces: each class's
/// code point so far is a scalar value of the class; the ASCII table
/// holds the class of every code point of those pieces; and the intervals
/// above ASCII are those of the pieces from the first that ends at 128 or
/// above (`k - starts.len()`, which starts at 128 or below), each from its
/// cut or from 128, with its class.
#[verifier::opaque]
spec fn filled(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    k: int,
    rep: Seq<Option<u32>>,
    ascii: Seq<u8>,
    starts: Seq<u32>,
    classes: Seq<u8>,
) -> bool {
    let off = k - starts.len();
    let bound = if k < cuts.len() { cuts[k] as int } else { 0x11_0000 };
    &&& 0 <= k <= cuts.len()
    &&& ascii.len() == 128
    &&& starts.len() == classes.len()
    &&& 0 <= off < cuts.len()
    &&& cuts[off] <= 128
    &&& starts.len() > 0 && k < cuts.len() ==> cuts[k] > 128
    &&& forall|c: int|
        0 <= c < rep.len() ==> match #[trigger] rep[c] {
            Some(s) => scalar(s) && class_at(cuts, cls, s) == c,
            None => true,
        }
    &&& forall|a: int| 0 <= a < 128 && a < bound ==> #[trigger] ascii[a] == class_at(cuts, cls, a as u32)
    &&& forall|m: int|
        0 <= m < starts.len() ==> #[trigger] starts[m] == (if cuts[off + m] > 128 { cuts[off + m] } else { 128 })
            && classes[m] == cls[off + m]
}

/// Before the first piece, the tables are [`filled`]: no class has a code
/// point yet, and no interval is listed.
proof fn lemma_fill_start(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    n: int,
    rep: Seq<Option<u32>>,
    ascii: Seq<u8>,
    starts: Seq<u32>,
    classes: Seq<u8>,
)
    requires
        parted(cuts, cls, n),
        forall|c: int| 0 <= c < rep.len() ==> #[trigger] rep[c] is None,
        ascii.len() == 128,
        starts.len() == 0,
        classes.len() == 0,
    ensures
        filled(cuts, cls, 0, rep, ascii, starts, classes),
{
    reveal(parted);
    reveal(filled);
}

/// One piece more keeps [`filled`]: piece `k`, whose class takes the
/// piece's first scalar value if it has none yet, whose code points below
/// 128 get its class in the ASCII table, and which is listed if it ends at
/// 128 or above.
proof fn lemma_fill_step(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    n: int,
    k: int,
    rep: Seq<Option<u32>>,
    ascii: Seq<u8>,
    starts: Seq<u32>,
    classes: Seq<u8>,
    rep2: Seq<Option<u32>>,
    ascii2: Seq<u8>,
    starts2: Seq<u32>,
    classes2: Seq<u8>,
)
    requires
        parted(cuts, cls, n),
        rep.len() == n,
        filled(cuts, cls, k, rep, ascii, starts, classes),
        0 <= k < cuts.len(),
        rep2.len() == rep.len(),
        forall|c: int| 0 <= c < rep.len() && c != cls[k] ==> rep2[c] == rep[c],
        (cls[k] as int) < rep.len() ==> rep2[cls[k] as int] == (if rep[cls[k] as int] is None {
            first_scalar(cuts[k], spec_end(cuts, k))
        } else {
            rep[cls[k] as int]
        }),
        ascii2.len() == 128,
        forall|a: int|
            0 <= a < 128 ==> ascii2[a] == (if cuts[k] <= a && a <= spec_end(cuts, k) { cls[k] } else { ascii[a] }),
        spec_end(cuts, k) >= 128 ==> starts2 == starts.push(if cuts[k] > 128 { cuts[k] } else { 128 }) && classes2
            == classes.push(cls[k]),
        spec_end(cuts, k) < 128 ==> starts2 == starts && classes2 == classes,
    ensures
        filled(cuts, cls, k + 1, rep2, ascii2, starts2, classes2),
{
    reveal(parted);
    reveal(filled);
    let lo = cuts[k];
    let hi = spec_end(cuts, k);
    let c = cls[k];
    let off = k - starts.len();
    let off2 = k + 1 - starts2.len();
    let bound2 = if k + 1 < cuts.len() { cuts[k + 1] as int } else { 0x11_0000 };
    assert(lo <= MAX);
    if k + 1 < cuts.len() {
        assert(cuts[k] < cuts[k + 1]);
    }
    assert(lo <= hi);
    if starts.len() > 0 {
        assert(hi >= 128);
    }
    assert forall|d: int| 0 <= d < rep2.len() implies match #[trigger] rep2[d] {
        Some(s) => scalar(s) && class_at(cuts, cls, s) == d,
        None => true,
    } by {
        if d == c && rep[d] is None {
            match first_scalar(lo, hi) {
                Some(s) => {
                    lemma_piece_is(cuts, k, s);
                },
                None => {},
            }
        } else {
            assert(rep2[d] == rep[d]);
        }
    }
    assert forall|a: int| 0 <= a < 128 && a < bound2 implies #[trigger] ascii2[a] == class_at(
        cuts,
        cls,
        a as u32,
    ) by {
        if a < lo {
            assert(ascii2[a] == ascii[a]);
        } else {
            lemma_piece_is(cuts, k, a as u32);
        }
    }
    if hi >= 128 {
        assert(off2 == off);
        assert forall|m: int| 0 <= m < starts2.len() implies #[trigger] starts2[m] == (if cuts[off2 + m] > 128 {
            cuts[off2 + m]
        } else {
            128
        }) && classes2[m] == cls[off2 + m] by {
            if m < starts.len() {
                assert(starts2[m] == starts[m]);
                assert(classes2[m] == classes[m]);
            }
        }
    } else {
        assert(starts.len() == 0);
        assert(off2 == k + 1);
    }
}

/// The lookup tables [`filled`] from every piece give each character the
/// class of its code point in the partition, a class below the number of
/// classes, and their starts are in order.
proof fn lemma_lookup(r: Refiner, a: Alphabet, rep: Seq<Option<u32>>, ch: char)
    requires
        r.parts(),
        filled(r.cuts@, r.cls@, r.cuts@.len() as int, rep, a.ascii@, a.starts@, a.classes@),
    ensures
        a.sorted(),
        a.spec_class(ch) == class_at(r.cuts@, r.cls@, ch as u32),
        0 <= a.spec_class(ch) < r.classes,
{
    reveal(parted);
    reveal(filled);
    let cuts = r.cuts@;
    let cls = r.cls@;
    let starts = a.starts@;
    let off = cuts.len() - starts.len();
    let u = ch as u32;
    assert forall|i: int, j: int| 0 <= i < j < starts.len() implies starts[i] <= starts[j] by {
        assert(cuts[off + i] < cuts[off + j]);
    }
    lemma_piece(cuts, u);
    if u >= 128 {
        lemma_count_le(starts, u);
        let i = count_le(starts, u) as int;
        assert(starts[0] == 128);
        if i == 0 {
            assert(starts[0] > u);
        }
        assert(starts[i - 1] <= u);
        if i < starts.len() {
            assert(starts[i] > u);
        }
        lemma_piece_is(cuts, off + i - 1, u);
    }
}

/// A bitmap of zeros holds no class.
proof fn lemma_no_bit(h: [u64; 4])
    requires
        forall|w: int| 0 <= w < 4 ==> h@[w] == 0,
    ensures
        forall|d: int| 0 <= d < 256 ==> !#[trigger] class_bit(h, d),
{
    assert forall|d: int| 0 <= d < 256 implies !#[trigger] class_bit(h, d) by {
        let b = (d % 64) as u64;
        assert(0u64 & (1u64 << b) == 0) by (bit_vector);
    }
}

/// Setting bit `c % 64` of word `c / 64` adds class `c` to a bitmap, and
/// neither adds nor takes any other.
proof fn lemma_set_bit(h0: [u64; 4], h1: [u64; 4], c: usize)
    requires
        c < 256,
        h1@[c as int / 64] == h0@[c as int / 64] | (1u64 << ((c % 64) as u64)),
        forall|w: int| 0 <= w < 4 && w != c as int / 64 ==> h1@[w] == h0@[w],
    ensures
        forall|d: int| 0 <= d < 256 ==> (#[trigger] class_bit(h1, d) <==> d == c || class_bit(h0, d)),
{
    assert forall|d: int| 0 <= d < 256 implies (#[trigger] class_bit(h1, d) <==> d == c || class_bit(h0, d)) by {
        let a = (c % 64) as u64;
        let b = (d % 64) as u64;
        let w = h0@[d / 64];
        if d / 64 == c as int / 64 {
            assert(((w | (1u64 << a)) & (1u64 << b) != 0) <==> (a == b || w & (1u64 << b) != 0)) by (bit_vector)
                requires
                    a < 64,
                    b < 64,
            ;
        }
    }
}

/// **The alphabet models the sets** (`Classes::models`): the classes
/// `Refiner::finish` makes of a partition refined by the sets and by what
/// the needs' assertions read (`Refiner::done`), with the tables
/// [`filled`] from every piece, a scalar value `rep[c]` of each class `c`
/// (`opt[c]`, kept as an option), each class's kind that of its value
/// ([`kind_of`]), and each set's bitmap holding the classes whose value
/// the set holds.
proof fn lemma_models(
    r: Refiner,
    made: Classes,
    opt: Seq<Option<u32>>,
    rep: Seq<u32>,
    sets: Seq<Seq<(u32, u32)>>,
    needs: Needs,
)
    requires
        r.wf(),
        r.done(sets, needs),
        made.alphabet.len == r.classes,
        filled(
            r.cuts@,
            r.cls@,
            r.cuts@.len() as int,
            opt,
            made.alphabet.ascii@,
            made.alphabet.starts@,
            made.alphabet.classes@,
        ),
        rep.len() == r.classes,
        opt.len() == rep.len(),
        forall|c: int| 0 <= c < rep.len() ==> opt[c] == Some(#[trigger] rep[c]),
        made.kind@.len() == r.classes,
        forall|c: int| 0 <= c < rep.len() ==> #[trigger] made.kind@[c] == kind_of(rep[c]),
        made.holds@.len() == sets.len(),
        forall|i: int, c: int|
            0 <= i < sets.len() && 0 <= c < rep.len() ==> (#[trigger] class_bit(made.holds@[i], c) <==> in_set(
                sets[i],
                rep[c],
            )),
    ensures
        made.models(sets, needs),
{
    let cuts = r.cuts@;
    let cls = r.cls@;
    lemma_fixed_sets();
    // Each class's code point is a scalar value of the class.
    assert forall|c: int| 0 <= c < rep.len() implies scalar(#[trigger] rep[c]) && class_at(cuts, cls, rep[c])
        == c by {
        reveal(filled);
        assert(opt[c] == Some(rep[c]));
    }
    assert forall|ch: char| 0 <= #[trigger] made.alphabet.spec_class(ch) < made.alphabet.n_classes() by {
        lemma_lookup(r, made.alphabet, opt, ch);
    }
    assert(made.alphabet.sorted()) by {
        lemma_lookup(r, made.alphabet, opt, 'a');
    }
    assert forall|i: int, ch: char| 0 <= i < sets.len() implies (class_bit(
        made.holds@[i],
        made.alphabet.spec_class(ch),
    ) <==> #[trigger] in_set(sets[i], ch as u32)) by {
        lemma_lookup(r, made.alphabet, opt, ch);
        let c = made.alphabet.spec_class(ch);
        assert(uniform(cuts, cls, sets[i]));
        lemma_uniform_at(cuts, cls, sets[i], rep[c], ch as u32);
    }
    assert forall|ch: char| kind_ok(needs, made.kind@[#[trigger] made.alphabet.spec_class(ch)], ch) by {
        lemma_lookup(r, made.alphabet, opt, ch);
        let c = made.alphabet.spec_class(ch);
        let u = ch as u32;
        assert(made.kind@[c] == kind_of(rep[c]));
        if needs.word || needs.word_i {
            lemma_uniform_at(cuts, cls, set::spec_word(), rep[c], u);
        }
        if needs.word_i {
            lemma_uniform_at(cuts, cls, set::spec_word_ignore_case(), rep[c], u);
        }
        if needs.line_before || needs.line_after {
            lemma_uniform_at(cuts, cls, set::spec_line_terminator(), rep[c], u);
        }
    }
}

// ---------------------------------------------------------------------
// `Refiner::refine`: the set's bounds, the merge, the flags, the new ids
// and the join.

/// Whether a refinement is one the proof speaks of: of a partition, by a
/// set as the validator checks one.
#[verifier::opaque]
spec fn refining(cuts0: Seq<u32>, cls0: Seq<u8>, n0: int, set: Seq<(u32, u32)>) -> bool {
    parted(cuts0, cls0, n0) && ordered(set)
}

/// The bounds of the first `n` intervals of `set`, as `Refiner::refine`
/// lists them: each interval's first code point at an even index, then
/// the code point after its last, unless its last is the largest code
/// point (which only the last interval's can be, for intervals in order).
#[verifier::opaque]
spec fn bounds(points: Seq<u32>, set: Seq<(u32, u32)>, n: int) -> bool {
    &&& 0 <= n <= set.len()
    &&& points.len() == 2 * n - (if n > 0 && set[n - 1].1 >= MAX { 1int } else { 0int })
    &&& forall|t: int| 0 <= t < n ==> points[2 * t] == (#[trigger] set[t]).0
    &&& forall|t: int| 0 <= t < n && (#[trigger] set[t]).1 < MAX ==> points[2 * t + 1] == set[t].1 + 1
}

/// No interval yet, no bound.
proof fn lemma_bounds_start(points: Seq<u32>, set: Seq<(u32, u32)>)
    requires
        points.len() == 0,
    ensures
        bounds(points, set, 0),
{
    reveal(bounds);
}

/// One interval more keeps [`bounds`]: interval `n`, from `lo` to `hi`.
proof fn lemma_bounds_step(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    n: int,
    lo: u32,
    hi: u32,
    points2: Seq<u32>,
)
    requires
        refining(cuts0, cls0, n0, set),
        bounds(points, set, n),
        0 <= n < set.len(),
        set[n] == (lo, hi),
        points2 == (if hi < MAX { points.push(lo).push((hi + 1) as u32) } else { points.push(lo) }),
    ensures
        bounds(points2, set, n + 1),
{
    reveal(refining);
    reveal(bounds);
    if n > 0 {
        assert(set[n - 1].1 + 1 < set[n].0);
    }
    assert(set[n].0 <= set[n].1 <= 0x10_FFFF);
    assert(points.len() == 2 * n);
    assert forall|t: int| 0 <= t < n + 1 implies points2[2 * t] == (#[trigger] set[t]).0 by {
        if t < n {
            assert(points2[2 * t] == points[2 * t]);
        }
    }
    assert forall|t: int| 0 <= t < n + 1 && (#[trigger] set[t]).1 < MAX implies points2[2 * t + 1] == set[t].1
        + 1 by {
        if t < n {
            assert(points2[2 * t + 1] == points[2 * t + 1]);
        }
    }
}

/// What a bound is: at an even index an interval's first code point, at
/// an odd one the code point after its last, which is then not the
/// largest.
proof fn lemma_point(points: Seq<u32>, set: Seq<(u32, u32)>, a: int)
    requires
        ordered(set),
        bounds(points, set, set.len() as int),
        0 <= a < points.len(),
    ensures
        0 <= a / 2 < set.len(),
        a % 2 == 0 ==> points[a] == set[a / 2].0,
        a % 2 == 1 ==> set[a / 2].1 < MAX && points[a] == set[a / 2].1 + 1,
{
    reveal(bounds);
    let n = set.len() as int;
    let t = a / 2;
    assert(set[t].0 <= set[t].1 <= 0x10_FFFF);
    if a % 2 == 1 && t < n - 1 {
        assert(set[t].1 + 1 < set[t + 1].0);
        assert(set[t + 1].0 <= set[t + 1].1 <= 0x10_FFFF);
    }
}

/// The bounds of intervals in order are in strictly increasing order, and
/// within the code points.
proof fn lemma_points(points: Seq<u32>, set: Seq<(u32, u32)>)
    requires
        ordered(set),
        bounds(points, set, set.len() as int),
    ensures
        ascending(points),
        forall|k: int| 0 <= k < points.len() ==> #[trigger] points[k] <= MAX,
{
    assert forall|a: int, b: int| 0 <= a < b < points.len() implies points[a] < points[b] by {
        lemma_point(points, set, a);
        lemma_point(points, set, b);
        let ta = a / 2;
        let tb = b / 2;
        assert(set[ta].0 <= set[ta].1 <= 0x10_FFFF);
        assert(set[tb].0 <= set[tb].1 <= 0x10_FFFF);
        if ta < tb {
            assert(set[ta].1 + 1 < set[tb].0);
        }
    }
    assert forall|k: int| 0 <= k < points.len() implies #[trigger] points[k] <= MAX by {
        lemma_point(points, set, k);
        assert(set[k / 2].0 <= set[k / 2].1 <= 0x10_FFFF);
    }
}

/// A code point between bound `j - 1` and bound `j` is in the set exactly
/// when `j` is odd: the bounds enter and leave the set in turn.
proof fn lemma_between(points: Seq<u32>, set: Seq<(u32, u32)>, j: int, u: u32)
    requires
        ordered(set),
        bounds(points, set, set.len() as int),
        0 <= j <= points.len(),
        u <= MAX,
        j > 0 ==> points[j - 1] <= u,
        j < points.len() ==> u < points[j],
    ensures
        in_set(set, u) <==> j % 2 == 1,
{
    let n = set.len() as int;
    if j > 0 {
        lemma_point(points, set, j - 1);
    }
    if j < points.len() {
        lemma_point(points, set, j);
    }
    if j % 2 == 1 {
        let t = (j - 1) / 2;
        assert(set[t].1 >= MAX || u < set[t].1 + 1) by {
            reveal(bounds);
        }
        assert(set[t].0 <= u && u <= set[t].1);
    } else {
        let t = j / 2;
        assert(t < n ==> j < points.len()) by {
            reveal(bounds);
        }
        assert forall|i: int| 0 <= i < n implies !((#[trigger] set[i]).0 <= u && u <= set[i].1) by {
            assert(set[i].0 <= set[i].1 <= 0x10_FFFF);
            if i < t {
                assert(set[t - 1].0 <= set[t - 1].1 <= 0x10_FFFF);
                if i < t - 1 {
                    assert(set[i].1 + 1 < set[t - 1].0);
                }
            } else {
                assert(set[t].0 <= set[t].1 <= 0x10_FFFF);
                if i > t {
                    assert(set[t].1 + 1 < set[i].0);
                }
            }
        }
    }
}

/// Where the merge's next cut lies: at the next of the old cuts or the
/// next bound, whichever is smaller, or past the code points where neither
/// is left.
spec fn next_cut(cuts0: Seq<u32>, i: int, points: Seq<u32>, j: int) -> int {
    let a = if i < cuts0.len() { cuts0[i] as int } else { 0x11_0000 };
    let b = if j < points.len() { points[j] as int } else { 0x11_0000 };
    if a <= b {
        a
    } else {
        b
    }
}

/// What the merge has made of the code point `u`: its piece has the class
/// `u` had, and lies in the set exactly when `u` does.
spec fn merged_at(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    set: Seq<(u32, u32)>,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    u: u32,
) -> bool {
    let m = piece(cuts, u);
    &&& 0 <= m < cuts.len()
    &&& cls[m] == class_at(cuts0, cls0, u)
    &&& inside[m] == in_set(set, u)
}

/// The merge of the old pieces `(cuts0, cls0)` and the set's bounds
/// `points`, after `i` old cuts and `j` bounds: the new cuts are in order
/// from 0 and below the next one, the current class is that of the last
/// old cut taken and the current side that of the last bound taken, and
/// every code point below the next cut is merged ([`merged_at`]).
#[verifier::opaque]
spec fn merged(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    i: int,
    j: int,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    cur_cls: u8,
    cur_in: bool,
) -> bool {
    let next = next_cut(cuts0, i, points, j);
    &&& 0 <= i <= cuts0.len()
    &&& 0 <= j <= points.len()
    &&& cls.len() == cuts.len()
    &&& inside.len() == cuts.len()
    &&& ascending(cuts)
    &&& (cuts.len() == 0) == (i == 0)
    &&& cuts.len() == 0 ==> j == 0
    &&& cuts.len() > 0 ==> cuts[0] == 0
    &&& forall|m: int| 0 <= m < cuts.len() ==> (#[trigger] cuts[m] as int) < next
    &&& forall|m: int| 0 <= m < cls.len() ==> (#[trigger] cls[m] as int) < n0
    &&& i > 0 ==> cuts0[i - 1] <= cuts.last() && cur_cls == cls0[i - 1]
    &&& j > 0 ==> points[j - 1] <= cuts.last()
    &&& cur_in == (j % 2 == 1)
    &&& forall|u: u32| (u as int) < next ==> #[trigger] merged_at(cuts0, cls0, set, cuts, cls, inside, u)
}

/// Before the first cut, nothing is merged, and the first cut is 0.
proof fn lemma_merge_start(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
)
    requires
        refining(cuts0, cls0, n0, set),
        cuts.len() == 0,
        cls.len() == 0,
        inside.len() == 0,
    ensures
        merged(cuts0, cls0, n0, points, set, 0, 0, cuts, cls, inside, 0, false),
{
    reveal(refining);
    reveal(parted);
    reveal(merged);
    assert(next_cut(cuts0, 0, points, 0) == 0);
}

/// One cut more keeps [`merged`]: the cut `p`, the smaller of the next old
/// cut and the next bound, each taken if it is `p`.
proof fn lemma_merge_step(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    i: int,
    j: int,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    cur_cls: u8,
    cur_in: bool,
    p: u32,
    i2: int,
    j2: int,
    cuts2: Seq<u32>,
    cls2: Seq<u8>,
    inside2: Seq<bool>,
    cur_cls2: u8,
    cur_in2: bool,
)
    requires
        refining(cuts0, cls0, n0, set),
        bounds(points, set, set.len() as int),
        merged(cuts0, cls0, n0, points, set, i, j, cuts, cls, inside, cur_cls, cur_in),
        i < cuts0.len() || j < points.len(),
        p == (if i < cuts0.len() && j < points.len() {
            if cuts0[i] <= points[j] {
                cuts0[i]
            } else {
                points[j]
            }
        } else if i < cuts0.len() {
            cuts0[i]
        } else {
            points[j]
        }),
        i2 == (if i < cuts0.len() && cuts0[i] == p { i + 1 } else { i }),
        cur_cls2 == (if i < cuts0.len() && cuts0[i] == p { cls0[i] } else { cur_cls }),
        j2 == (if j < points.len() && points[j] == p { j + 1 } else { j }),
        cur_in2 == (if j < points.len() && points[j] == p { !cur_in } else { cur_in }),
        cuts2 == cuts.push(p),
        cls2 == cls.push(cur_cls2),
        inside2 == inside.push(cur_in2),
    ensures
        merged(cuts0, cls0, n0, points, set, i2, j2, cuts2, cls2, inside2, cur_cls2, cur_in2),
{
    reveal(refining);
    reveal(parted);
    reveal(merged);
    lemma_points(points, set);
    let next2 = next_cut(cuts0, i2, points, j2);
    if i < cuts0.len() {
        assert(cuts0[i] <= MAX);
    }
    if j < points.len() {
        assert(points[j] <= MAX);
    }
    assert(p as int == next_cut(cuts0, i, points, j));
    // The next cut lies after this one.
    if i2 < cuts0.len() {
        if i2 == i + 1 {
            assert(cuts0[i] < cuts0[i + 1]);
        }
        assert(cuts0[i2] > p);
    }
    if j2 < points.len() {
        if j2 == j + 1 {
            assert(points[j] < points[j + 1]);
        }
        assert(points[j2] > p);
    }
    assert(p < next2);
    // The first cut is the first old cut, 0.
    if i == 0 {
        assert(cuts0[0] == 0);
        assert(p == 0);
    }
    assert(i2 > 0);
    if cuts.len() > 0 {
        assert((cuts.last() as int) < p);
    }
    assert(ascending(cuts2));
    assert(cuts2[0] == 0);
    assert(cuts0[i2 - 1] <= p);
    assert((cur_cls2 as int) < n0);
    assert forall|u: u32| (u as int) < next2 implies #[trigger] merged_at(
        cuts0,
        cls0,
        set,
        cuts2,
        cls2,
        inside2,
        u,
    ) by {
        lemma_piece_push(cuts, p, u);
        if u < p {
            assert(merged_at(cuts0, cls0, set, cuts, cls, inside, u));
        } else {
            lemma_piece_is(cuts2, cuts.len() as int, u);
            lemma_piece_is(cuts0, i2 - 1, u);
            lemma_between(points, set, j2, u);
        }
    }
}

/// What the flags hold after the first `k` pieces: a piece that is not of
/// surrogates only has its class flagged on its side of the set.
#[verifier::opaque]
spec fn flagged(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    has_in: Seq<bool>,
    has_out: Seq<bool>,
    k: int,
) -> bool {
    forall|m: int|
        #![trigger inside[m]]
        0 <= m < k && !(cuts[m] >= SURROGATE_FIRST && spec_end(cuts, m) <= SURROGATE_LAST) ==> (if inside[m] {
            has_in[cls[m] as int]
        } else {
            has_out[cls[m] as int]
        })
}

/// Before the first piece, nothing is to be flagged.
proof fn lemma_flag_start(cuts: Seq<u32>, cls: Seq<u8>, inside: Seq<bool>, has_in: Seq<bool>, has_out: Seq<bool>)
    ensures
        flagged(cuts, cls, inside, has_in, has_out, 0),
{
    reveal(flagged);
}

/// One piece more keeps [`flagged`]: piece `k`, flagged on its side unless
/// it is of surrogates only; no flag is ever taken back.
proof fn lemma_flag_step(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    has_in: Seq<bool>,
    has_out: Seq<bool>,
    k: int,
    has_in2: Seq<bool>,
    has_out2: Seq<bool>,
)
    requires
        flagged(cuts, cls, inside, has_in, has_out, k),
        0 <= k,
        forall|d: int| 0 <= d < 256 && has_in[d] ==> has_in2[d],
        forall|d: int| 0 <= d < 256 && has_out[d] ==> has_out2[d],
        !(cuts[k] >= SURROGATE_FIRST && spec_end(cuts, k) <= SURROGATE_LAST) ==> (if inside[k] {
            has_in2[cls[k] as int]
        } else {
            has_out2[cls[k] as int]
        }),
    ensures
        flagged(cuts, cls, inside, has_in2, has_out2, k + 1),
{
    reveal(flagged);
}

/// What the new ids hold after the classes below `c`: a class flagged on
/// both sides has a new id; the new ids are the classes from `n0` up to
/// `n1`, each given to one class below `c`; the rest are 0.
#[verifier::opaque]
spec fn renaming(renamed: Seq<u8>, has_in: Seq<bool>, has_out: Seq<bool>, n0: int, c: int, n1: int) -> bool {
    &&& 1 <= n0 <= n1
    &&& forall|d: int| 0 <= d < 256 && #[trigger] renamed[d] != 0 ==> d < c && n0 <= renamed[d] < n1
    &&& forall|d: int| 0 <= d < c && has_in[d] && has_out[d] ==> #[trigger] renamed[d] != 0
    &&& forall|d: int, e: int|
        0 <= d < 256 && 0 <= e < 256 && #[trigger] renamed[d] != 0 && renamed[d] == #[trigger] renamed[e] ==> d == e
}

/// Before the first class, no class has a new id.
proof fn lemma_rename_start(renamed: Seq<u8>, has_in: Seq<bool>, has_out: Seq<bool>, n0: int)
    requires
        1 <= n0,
        forall|d: int| 0 <= d < 256 ==> renamed[d] == 0,
    ensures
        renaming(renamed, has_in, has_out, n0, 0, n0),
{
    reveal(renaming);
}

/// One class more keeps [`renaming`]: class `c`, given the next id, `n`,
/// if it is flagged on both sides.
proof fn lemma_rename_step(
    renamed: Seq<u8>,
    has_in: Seq<bool>,
    has_out: Seq<bool>,
    n0: int,
    c: int,
    n: int,
    renamed2: Seq<u8>,
    n2: int,
)
    requires
        renaming(renamed, has_in, has_out, n0, c, n),
        0 <= c < 256,
        has_in[c] && has_out[c] ==> n < 256 && n2 == n + 1 && renamed2[c] == n && (forall|d: int|
            0 <= d < 256 && d != c ==> renamed2[d] == renamed[d]),
        !(has_in[c] && has_out[c]) ==> n2 == n && (forall|d: int| 0 <= d < 256 ==> renamed2[d] == renamed[d]),
    ensures
        renaming(renamed2, has_in, has_out, n0, c + 1, n2),
{
    reveal(renaming);
    assert forall|d: int, e: int|
        0 <= d < 256 && 0 <= e < 256 && #[trigger] renamed2[d] != 0 && renamed2[d] == #[trigger] renamed2[e]
        implies d == e by {
        if d != c && e != c {
            assert(renamed[d] != 0 && renamed[d] == renamed[e]);
        } else if d != c {
            assert(renamed[d] != 0);
        } else if e != c {
            assert(renamed[e] != 0);
        }
    }
}

/// The class a piece of class `c` takes: the class's new id if it has one
/// and the piece lies in the set, else `c`.
spec fn new_class(c: u8, inn: bool, renamed: Seq<u8>) -> u8 {
    if inn && renamed[c as int] != 0 {
        renamed[c as int]
    } else {
        c
    }
}

/// What joining has made of the code point `u`: the class of its piece
/// in the joined partition is the class its merged piece takes.
spec fn joined_at(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    renamed: Seq<u8>,
    out_cuts: Seq<u32>,
    out_cls: Seq<u8>,
    u: u32,
) -> bool {
    let m = piece(cuts, u);
    class_at(out_cuts, out_cls, u) == new_class(cls[m], inside[m], renamed)
}

/// The merged pieces renamed, and neighbours of one class joined, after
/// the first `k` pieces: the joined cuts are in order from 0 and below the
/// next piece, the last class is the last piece's, every class is below
/// `n1`, and every code point below the next piece is joined
/// ([`joined_at`]).
#[verifier::opaque]
spec fn joined(
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    renamed: Seq<u8>,
    k: int,
    out_cuts: Seq<u32>,
    out_cls: Seq<u8>,
    n1: int,
) -> bool {
    let bound = if k < cuts.len() { cuts[k] as int } else { 0x11_0000 };
    &&& 0 <= k <= cuts.len()
    &&& out_cuts.len() == out_cls.len()
    &&& out_cuts.len() <= k
    &&& k > 0 ==> out_cuts.len() > 0 && out_cuts[0] == 0 && out_cls.last() == new_class(
        cls[k - 1],
        inside[k - 1],
        renamed,
    )
    &&& ascending(out_cuts)
    &&& forall|q: int| 0 <= q < out_cuts.len() ==> (#[trigger] out_cuts[q] as int) < bound
    &&& forall|q: int| 0 <= q < out_cls.len() ==> (#[trigger] out_cls[q] as int) < n1
    &&& forall|u: u32|
        (u as int) < bound ==> #[trigger] joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, u)
}

/// Before the first piece, nothing is joined.
proof fn lemma_join_start(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    cur_cls: u8,
    cur_in: bool,
    renamed: Seq<u8>,
    out_cuts: Seq<u32>,
    out_cls: Seq<u8>,
    n1: int,
)
    requires
        refining(cuts0, cls0, n0, set),
        merged(
            cuts0,
            cls0,
            n0,
            points,
            set,
            cuts0.len() as int,
            points.len() as int,
            cuts,
            cls,
            inside,
            cur_cls,
            cur_in,
        ),
        out_cuts.len() == 0,
        out_cls.len() == 0,
    ensures
        joined(cuts, cls, inside, renamed, 0, out_cuts, out_cls, n1),
{
    reveal(refining);
    reveal(parted);
    reveal(merged);
    reveal(joined);
}

/// One piece more keeps [`joined`]: piece `k`, pushed with the class `c`
/// it takes unless the last joined piece has that class.
proof fn lemma_join_step(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    cur_cls: u8,
    cur_in: bool,
    has_in: Seq<bool>,
    has_out: Seq<bool>,
    renamed: Seq<u8>,
    k: int,
    out_cuts: Seq<u32>,
    out_cls: Seq<u8>,
    n1: int,
    c: u8,
    out_cuts2: Seq<u32>,
    out_cls2: Seq<u8>,
)
    requires
        merged(
            cuts0,
            cls0,
            n0,
            points,
            set,
            cuts0.len() as int,
            points.len() as int,
            cuts,
            cls,
            inside,
            cur_cls,
            cur_in,
        ),
        renaming(renamed, has_in, has_out, n0, n0, n1),
        joined(cuts, cls, inside, renamed, k, out_cuts, out_cls, n1),
        0 <= k < cuts.len(),
        c == new_class(cls[k], inside[k], renamed),
        out_cls.len() == 0 || out_cls.last() != c ==> out_cuts2 == out_cuts.push(cuts[k]) && out_cls2
            == out_cls.push(c),
        !(out_cls.len() == 0 || out_cls.last() != c) ==> out_cuts2 == out_cuts && out_cls2 == out_cls,
    ensures
        joined(cuts, cls, inside, renamed, k + 1, out_cuts2, out_cls2, n1),
{
    reveal(merged);
    reveal(renaming);
    reveal(joined);
    assert(next_cut(cuts0, cuts0.len() as int, points, points.len() as int) == 0x11_0000);
    let bound2 = if k + 1 < cuts.len() { cuts[k + 1] as int } else { 0x11_0000 };
    if k + 1 < cuts.len() {
        assert(cuts[k] < cuts[k + 1]);
    }
    assert((cuts[k] as int) < 0x11_0000);
    assert((cls[k] as int) < n0);
    assert((c as int) < n1);
    if out_cls.len() == 0 || out_cls.last() != c {
        if out_cuts.len() > 0 {
            assert((out_cuts.last() as int) < cuts[k]);
        }
        assert(ascending(out_cuts2));
        assert(out_cuts2[0] == 0);
        assert forall|u: u32| (u as int) < bound2 implies #[trigger] joined_at(
            cuts,
            cls,
            inside,
            renamed,
            out_cuts2,
            out_cls2,
            u,
        ) by {
            lemma_piece_push(out_cuts, cuts[k], u);
            if u < cuts[k] {
                assert(joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, u));
                lemma_piece(out_cuts, u);
            } else {
                lemma_piece_is(out_cuts2, out_cuts.len() as int, u);
                lemma_piece_is(cuts, k, u);
            }
        }
    } else {
        assert((out_cuts.last() as int) < cuts[k]);
        assert forall|u: u32| (u as int) < bound2 implies #[trigger] joined_at(
            cuts,
            cls,
            inside,
            renamed,
            out_cuts,
            out_cls,
            u,
        ) by {
            if u < cuts[k] {
                assert(joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, u));
            } else {
                lemma_piece_is(out_cuts, out_cuts.len() - 1, u);
                lemma_piece_is(cuts, k, u);
            }
        }
    }
}

/// Two scalar values of one class of the refined partition had one class
/// before, and are on one side of the set: a class's new id is taken by
/// its pieces in the set only, and a class without one has no two pieces
/// that hold scalar values on different sides.
proof fn lemma_same_class(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    set: Seq<(u32, u32)>,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    has_in: Seq<bool>,
    has_out: Seq<bool>,
    renamed: Seq<u8>,
    n1: int,
    out_cuts: Seq<u32>,
    out_cls: Seq<u8>,
    u: u32,
    v: u32,
)
    requires
        ascending(cuts),
        cuts.len() > 0,
        cuts[0] == 0,
        cls.len() == cuts.len(),
        inside.len() == cuts.len(),
        forall|m: int| 0 <= m < cls.len() ==> (#[trigger] cls[m] as int) < n0,
        merged_at(cuts0, cls0, set, cuts, cls, inside, u),
        merged_at(cuts0, cls0, set, cuts, cls, inside, v),
        flagged(cuts, cls, inside, has_in, has_out, cuts.len() as int),
        renaming(renamed, has_in, has_out, n0, n0, n1),
        joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, u),
        joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, v),
        scalar(u),
        scalar(v),
        class_at(out_cuts, out_cls, u) == class_at(out_cuts, out_cls, v),
    ensures
        class_at(cuts0, cls0, u) == class_at(cuts0, cls0, v),
        in_set(set, u) <==> in_set(set, v),
{
    reveal(flagged);
    reveal(renaming);
    lemma_piece(cuts, u);
    lemma_piece(cuts, v);
    let mu = piece(cuts, u);
    let mv = piece(cuts, v);
    let cu = cls[mu];
    let cv = cls[mv];
    assert((cu as int) < n0 && (cv as int) < n0);
    // Neither piece is of surrogates only: each holds a scalar value.
    assert(!(cuts[mu] >= SURROGATE_FIRST && spec_end(cuts, mu) <= SURROGATE_LAST));
    assert(!(cuts[mv] >= SURROGATE_FIRST && spec_end(cuts, mv) <= SURROGATE_LAST));
    assert(if inside[mu] { has_in[cu as int] } else { has_out[cu as int] });
    assert(if inside[mv] { has_in[cv as int] } else { has_out[cv as int] });
    let ru = renamed[cu as int];
    let rv = renamed[cv as int];
    if inside[mu] && ru != 0 {
        assert(inside[mv] && rv != 0);
        assert(cu == cv);
    } else {
        assert(!(inside[mv] && rv != 0));
        assert(cu == cv);
        if inside[mu] != inside[mv] {
            assert(has_in[cu as int] && has_out[cu as int]);
            assert(ru != 0);
        }
    }
}

/// **A refinement refines.** The partition `Refiner::refine` leaves, the
/// merged pieces renamed and joined, is a partition; two scalar values of
/// one of its classes had one class before ([`refines`]); and the set is a
/// union of its classes ([`uniform`]).
proof fn lemma_refined(
    cuts0: Seq<u32>,
    cls0: Seq<u8>,
    n0: int,
    points: Seq<u32>,
    set: Seq<(u32, u32)>,
    cuts: Seq<u32>,
    cls: Seq<u8>,
    inside: Seq<bool>,
    cur_cls: u8,
    cur_in: bool,
    has_in: Seq<bool>,
    has_out: Seq<bool>,
    renamed: Seq<u8>,
    n1: int,
    out_cuts: Seq<u32>,
    out_cls: Seq<u8>,
)
    requires
        refining(cuts0, cls0, n0, set),
        merged(
            cuts0,
            cls0,
            n0,
            points,
            set,
            cuts0.len() as int,
            points.len() as int,
            cuts,
            cls,
            inside,
            cur_cls,
            cur_in,
        ),
        flagged(cuts, cls, inside, has_in, has_out, cuts.len() as int),
        renaming(renamed, has_in, has_out, n0, n0, n1),
        joined(cuts, cls, inside, renamed, cuts.len() as int, out_cuts, out_cls, n1),
    ensures
        parted(out_cuts, out_cls, n1),
        refines(out_cuts, out_cls, cuts0, cls0),
        uniform(out_cuts, out_cls, set),
{
    reveal(refining);
    reveal(parted);
    reveal(merged);
    reveal(joined);
    assert(next_cut(cuts0, cuts0.len() as int, points, points.len() as int) == 0x11_0000);
    assert forall|k: int| 0 <= k < out_cuts.len() implies #[trigger] out_cuts[k] <= MAX by {
        assert((out_cuts[k] as int) < 0x11_0000);
    }
    assert forall|u: u32, v: u32|
        scalar(u) && scalar(v) && #[trigger] class_at(out_cuts, out_cls, u) == #[trigger] class_at(
            out_cuts,
            out_cls,
            v,
        ) implies class_at(cuts0, cls0, u) == class_at(cuts0, cls0, v) && (in_set(set, u) <==> in_set(set, v)) by {
        assert(merged_at(cuts0, cls0, set, cuts, cls, inside, u));
        assert(merged_at(cuts0, cls0, set, cuts, cls, inside, v));
        assert(joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, u));
        assert(joined_at(cuts, cls, inside, renamed, out_cuts, out_cls, v));
        lemma_same_class(
            cuts0, cls0, n0, set, cuts, cls, inside, has_in, has_out, renamed, n1, out_cuts, out_cls, u, v,
        );
    }
    reveal(refines);
    reveal(uniform);
}

} // verus!

// ---------------------------------------------------------------------------
// Kinds of neighbours, and the assertions.

/// The input's start, as the previous neighbour.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_START: u8 = 0;
/// A word character (IsWordChar, the 63 ASCII ones without `i`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_WORD: u8 = 1;
/// A LineTerminator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_LT: u8 = 2;
/// Any other code point.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_OTHER: u8 = 3;
/// The input's end, as the next neighbour.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_END: u8 = 4;
/// A word character under `i` only: U+017F or U+212A
/// (`set::WORD_IGNORE_CASE`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_WORD_I: u8 = 5;

/// Which kinds the pattern's assertions tell apart.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Needs {
    /// `^` (with or without `m`): the start apart.
    start: bool,
    /// `\b`, `\B`: word characters apart.
    word: bool,
    /// `\b`, `\B` under `i`: word characters apart, and U+017F and U+212A
    /// apart from both them and the rest.
    word_i: bool,
    /// `^` under `m`: line terminators apart, before a boundary.
    line_before: bool,
    /// `$` under `m`: line terminators apart, after a boundary.
    line_after: bool,
}

impl Needs {
    /// The previous neighbour's kind, as the assertions see it.
    // Verus (P4): its specification's (`Needs::spec_before`), as `after`,
    // `is_word_i` and `holds` are theirs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_before(k)))]
    fn before(self, k: u8) -> u8 {
        match k {
            K_START if self.start => K_START,
            K_WORD if self.word || self.word_i => K_WORD,
            K_WORD_I if self.word_i => K_WORD_I,
            K_LT if self.line_before => K_LT,
            _ => K_OTHER,
        }
    }

    /// The next neighbour's kind, as the assertions see it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_after(k)))]
    fn after(self, k: u8) -> u8 {
        match k {
            K_END => K_END,
            K_WORD if self.word || self.word_i => K_WORD,
            K_WORD_I if self.word_i => K_WORD_I,
            K_LT if self.line_after => K_LT,
            _ => K_OTHER,
        }
    }
}

/// Whether a neighbour of kind `k` is a word character under `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (k == K_WORD || k == K_WORD_I)))]
fn is_word_i(k: u8) -> bool {
    k == K_WORD || k == K_WORD_I
}

/// Whether assertion `a` holds between neighbours of kinds `before` and
/// `after` (§22.2.2.4, as `pikevm.rs` decides it from the code points).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_holds(a, before, after)))]
fn holds(a: Assertion, before: u8, after: u8) -> bool {
    match a {
        Assertion::InputStart => before == K_START,
        Assertion::InputEnd => after == K_END,
        Assertion::LineStart => before == K_START || before == K_LT,
        Assertion::LineEnd => after == K_END || after == K_LT,
        Assertion::WordBoundary => (before == K_WORD) != (after == K_WORD),
        Assertion::NotWordBoundary => (before == K_WORD) == (after == K_WORD),
        Assertion::WordBoundaryIgnoreCase => is_word_i(before) != is_word_i(after),
        Assertion::NotWordBoundaryIgnoreCase => is_word_i(before) == is_word_i(after),
    }
}

// ---------------------------------------------------------------------------
// The DFA.

/// What a DFA computes: the search of a pattern (the default), or a
/// lookaround's pass (`look.rs`), and which way it reads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Mode {
    /// Read right to left: a lookahead's pass, on its body's reversed NFA.
    pub(crate) reverse: bool,
    /// A pass: never stop, and give, at every boundary, whether a closure
    /// there reaches `Match`, as the output of the transition read there
    /// (bit [`OUT`] of the table's entry) and, at the last boundary, as
    /// the end-of-input verdict.
    pub(crate) pass: bool,
    /// A search from the first boundary only (no `Σ*` before the
    /// pattern): whether some prefix matches, read left to right; a
    /// lookahead consulted only at boundary 0 (`look.rs`).
    pub(crate) anchored: bool,
}

/// A DFA over an [`Alphabet`]: L1.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Dfa {
    alphabet: Alphabet,
    /// The row length of `table`: the number of symbols, classes times
    /// 2^`bits`.
    stride: usize,
    /// The transitions, `table[state * stride + symbol]`; for a pass, bit
    /// [`OUT`] of an entry is the output, the rest the next state.
    table: Vec<u16>,
    /// The verdict at the end of the input, `eoi[state << bits | b]` for
    /// the lookaround bits `b` there.
    eoi: Vec<bool>,
    /// The start state.
    start: u16,
    /// The number of lookaround bits in a symbol, at most
    /// [`MAX_LOOK_BITS`]: a symbol is `class << bits | b`.
    bits: usize,
    /// The lookarounds whose rows give those bits, bit j from `looks[j]`.
    looks: Vec<u32>,
    mode: Mode,
}

impl Dfa {
    /// Builds and minimises the DFA of `nfa` within the budget of `opts`.
    // Verus (P3b): within the budget of `opts`, as `build`.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(d) ==> {
                &&& d.wf()
                &&& d.n_states() <= opts.max_dfa_states
                &&& d.n_states() <= 0x1_0000
                &&& d.size() <= opts.max_dfa_bytes
                &&& 1 <= d.n_classes() <= MAX_CLASSES
            },
            // (P4): the DFA against its NFA, as `build`.
            r matches Ok(d) ==> (nfa.wf() ==> d.recognises(*nfa)),
    ))]
    pub(crate) fn new(nfa: &Nfa, opts: &Options) -> Result<Self, Refusal> {
        Self::build(nfa, opts, true)
    }

    /// Builds the DFA of `nfa` within the budget of `opts`, minimised or
    /// not. An NFA that reads lookarounds is refused here: its DFA reads
    /// their rows ([`Dfa::with_mode`], `look.rs`).
    // Verus (P3b): within the budget of `opts`, as `with_mode` (at most
    // 2^16 states, `MAX_STATE_IDS`, written out as the constant is private).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(d) ==> {
                &&& d.wf()
                &&& d.n_states() <= opts.max_dfa_states
                &&& d.n_states() <= 0x1_0000
                &&& d.size() <= opts.max_dfa_bytes
                &&& 1 <= d.n_classes() <= MAX_CLASSES
            },
            // (P4): the DFA against its NFA: for an NFA that passed its
            // validator, the DFA's verdict on every string is the NFA's
            // (`Dfa::recognises`), as `with_mode` gives it for a search.
            r matches Ok(d) ==> (nfa.wf() ==> d.recognises(*nfa)),
    ))]
    pub(crate) fn build(nfa: &Nfa, opts: &Options, minimise: bool) -> Result<Self, Refusal> {
        if nfa.has_looks() {
            return Err(Refusal::Lookarounds);
        }
        let mut work = Work::one(opts);
        // Verus (P4): the search's mode written out, where it was
        // `Mode::default()`: the derived `Default` has no specification.
        let mode = Mode {
            reverse: false,
            pass: false,
            anchored: false,
        };
        Self::with_mode(nfa, opts, mode, &mut work, minimise)
    }

    /// Builds the DFA of `nfa` for `mode` within the budget of `opts`, one
    /// DFA's work limits ([`Work::one`]), and `work`, the work still
    /// allowed (shared by the automata of one pattern), from which the work
    /// spent is taken.
    // Verus (P3b): the DFA is within the budget of `opts`: at most
    // `max_dfa_states` states, and the ids' limit of its mode (2^15 for a
    // pass, 2^16 for a search: `MAX_PASS_STATE_IDS`, `MAX_STATE_IDS`), as
    // `Dfa::states` counts them; at most `max_dfa_bytes` bytes, as
    // `Dfa::bytes` counts them; 1 to `MAX_CLASSES` classes. The work taken
    // from `work` is within one DFA's limits. The minimisation keeps the
    // construction's bounds, as it makes no more rows than it was given.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(d) ==> {
                &&& d.wf()
                &&& d.n_states() <= opts.max_dfa_states
                &&& d.n_states() <= if mode.pass { 0x8000usize } else { 0x1_0000usize }
                &&& d.size() <= opts.max_dfa_bytes
                &&& 1 <= d.n_classes() <= MAX_CLASSES
            },
            final(work).alphabet <= old(work).alphabet,
            final(work).construction <= old(work).construction,
            r is Ok ==> old(work).alphabet - final(work).alphabet <= ALPHABET_WORK,
            r is Ok ==> old(work).construction - final(work).construction
                <= opts.max_dfa_states * WORK_PER_STATE,
            // (P4): the DFA against its NFA, for a search read left to
            // right of an NFA that passed its validator and reads no
            // lookaround: the construction's tables decide the NFA's search
            // (`construct`), the minimisation keeps the table's verdict on
            // every string (its contract, OPEN), and the DFA's verdict is
            // its table's.
            r matches Ok(d) ==> (!mode.reverse && !mode.pass && !mode.anchored && nfa.wf()
                && nfa.no_looks() ==> d.recognises(*nfa)),
    ))]
    pub(crate) fn with_mode(
        nfa: &Nfa,
        opts: &Options,
        mode: Mode,
        work: &mut Work,
        minimise: bool,
    ) -> Result<Self, Refusal> {
        let raw = construct(nfa, opts, mode, work)?;
        let width = 1usize << raw.bits;
        // Verus (P4): the construction's tables, kept for the proof.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost search = !mode.reverse && !mode.pass && !mode.anchored && nfa.wf()
                && nfa.no_looks();
            let ghost raw0 = raw;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if search {
                assert(1usize << 0usize == 1) by (bit_vector);
                reveal(minimised);
            }
        }
        // Verus (P3b): `q`, the construction's states, within the budget.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost q: nat = choose|q: nat|
                {
                    &&& raw.table@.len() == q * raw.stride
                    &&& raw.eoi@.len() == #[trigger] (q * (1usize << raw.bits))
                    &&& q <= opts.max_dfa_states
                    &&& q <= if mode.pass { MAX_PASS_STATE_IDS } else { MAX_STATE_IDS }
                };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_consts();
            lemma_width_le(raw.bits);
            assert(raw.eoi@.len() <= MAX_STATE_IDS * width) by (nonlinear_arith)
                requires
                    raw.eoi@.len() == q * width,
                    q <= MAX_STATE_IDS;
            assert(raw.stride <= MAX_CLASSES * 64) by (nonlinear_arith)
                requires
                    raw.stride == raw.alphabet.n_classes() * width,
                    raw.alphabet.n_classes() <= MAX_CLASSES,
                    width <= 64;
        }
        let (table, eoi, start) = if minimise {
            minimise_table(
                &raw.table, &raw.eoi, raw.stride, width, raw.start, mode.pass,
            )
            .ok_or(Refusal::Invalid)?
        } else {
            (raw.table, raw.eoi, raw.start)
        };
        // Verus (P3b): `q2`, the states kept, at most `q`.
        #[cfg(verus_keep_ghost)]
        proof! {
            if !minimise {
                assert(table@.len() == q * raw.stride && eoi@.len() == q * width);
            }
            assert(exists|q2: nat| table@.len() == q2 * raw.stride
                && eoi@.len() == #[trigger] (q2 * width) && q2 * width <= raw.eoi@.len());
            let q2 = choose|q2: nat| table@.len() == q2 * raw.stride
                && eoi@.len() == #[trigger] (q2 * width) && q2 * width <= raw.eoi@.len();
            lemma_fewer_rows(q2, q, width as nat, raw.stride as nat);
            lemma_rows_shift(eoi@.len() as usize, q2 as usize, raw.bits);
        }
        let dfa = Self {
            alphabet: raw.alphabet,
            stride: raw.stride,
            table,
            eoi,
            start,
            bits: raw.bits,
            looks: raw.looks,
            mode,
        };
        // Verus (P4): the DFA's verdict on a string is its table's on the
        // string's classes, which the minimisation kept.
        #[cfg(verus_keep_ghost)]
        proof! {
            if search {
                assert forall|text: Seq<char>| #[trigger] dfa.spec_run(text)
                    == nfa.matches(text, no_rows()) by {
                    let syms = raw0.alphabet.spec_classes(text);
                    assert(symbols(syms, raw0.stride as int));
                    assert(table_run(
                        raw0.table@,
                        raw0.eoi@,
                        raw0.stride as int,
                        raw0.start,
                        syms,
                        0,
                    ) == nfa.matches(text, no_rows()));
                }
                assert(dfa.recognises(*nfa));
            }
        }
        if dfa.check() {
            Ok(dfa)
        } else {
            Err(Refusal::Invalid)
        }
    }

    /// The validator: the invariants the matching loops rely on.
    // Verus (P1): proven to hold only of a DFA that has `wf`, what the
    // matching loops require; it cannot overflow or panic on any DFA, so
    // `row` and `ends` saturate (one DFA's stride is at most 255 · 64, but
    // the validator is what says so).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r ==> self.wf()))]
    pub(crate) fn check(&self) -> bool {
        let a = &self.alphabet;
        let width = 1usize << self.bits.min(MAX_LOOK_BITS);
        #[cfg(verus_keep_ghost)]
        proof! { lemma_width(self.bits); }
        let n = self.eoi.len() / width;
        let classes_ok = (1..=MAX_CLASSES).contains(&a.len)
            && a.len.checked_mul(width) == Some(self.stride)
            && a.ascii.iter().all(|&c| usize::from(c) < a.len)
            && a.starts.first() == Some(&128)
            && increasing(&a.starts)
            && a.starts.last().is_some_and(|&s| s <= MAX)
            && a.classes.len() == a.starts.len()
            && a.classes.iter().all(|&c| usize::from(c) < a.len);
        #[cfg(verus_keep_ghost)]
        proof! {
            if classes_ok {
                assert(a.len * width <= MAX_CLASSES * 64) by (nonlinear_arith)
                    requires a.len <= MAX_CLASSES, width <= 64;
            }
        }
        let looks_ok = self.bits <= MAX_LOOK_BITS && self.looks.len() == self.bits;
        let row = |s: u16| {
            let from = usize::from(s).saturating_mul(self.stride);
            self.table
                .get(from..from.saturating_add(self.stride))
                .unwrap_or(&[])
        };
        let ends = |s: u16| {
            let from = usize::from(s).saturating_mul(width);
            self.eoi
                .get(from..from.saturating_add(width))
                .unwrap_or(&[])
        };
        // A pass's entries carry the output in bit OUT, so its states are
        // numbered below it; the dead state outputs nothing, ever.
        let (ids, mask) = if self.mode.pass {
            (1..=MAX_PASS_STATE_IDS, !OUT)
        } else {
            (2..=MAX_STATE_IDS, u16::MAX)
        };
        let specials_ok = if self.mode.pass {
            true
        } else {
            row(ACCEPT).iter().all(|&t| t == ACCEPT)
                && ends(ACCEPT).len() == width
                && ends(ACCEPT).iter().all(|&e| e)
        };
        classes_ok
            && looks_ok
            && ids.contains(&n)
            && n.checked_mul(width) == Some(self.eoi.len())
            && n.checked_mul(self.stride) == Some(self.table.len())
            && usize::from(self.start) < n
            && self.table.iter().all(|&t| usize::from(t & mask) < n)
            && row(DEAD).len() == self.stride
            && row(DEAD).iter().all(|&t| t == DEAD)
            && ends(DEAD).len() == width
            && ends(DEAD).iter().all(|&e| !e)
            && specials_ok
    }

    /// Whether the pattern matches somewhere in `haystack`: the search of
    /// a DFA that reads no lookaround.
    // Verus (P4): proven to be the DFA's verdict as specified
    // (`Dfa::spec_run`), and so, for a DFA built from an NFA
    // (`Dfa::recognises`), whether that NFA matches somewhere in the
    // string.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.spec_run(haystack@),
            forall|nfa: Nfa| #[trigger] self.recognises(nfa) ==> r == nfa.matches(haystack@, no_rows()),
    ))]
    #[inline]
    pub(crate) fn is_match(&self, haystack: &str) -> bool {
        // Verus (P2): a ghost counter of its own, which nothing reads.
        #[cfg(verus_keep_ghost)]
        proof_decl! { let tracked mut steps: nat = 0nat; }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut steps));
        self.run(haystack, &mut NoCount)
    }

    /// [`Dfa::is_match`], with its table steps (a transition, or the end
    /// step) counted by `count`: at most n + 1 on n code points.
    // Verus (P1): the index cannot overflow, for a state of 16 bits, a
    // stride of at most 255 · 64 and a class below 256 (`lemma_index`).
    // (P2): one step a code point, and the end step: at most n + 1.
    // (P4): the verdict is the table's on the string's classes
    // (`Dfa::spec_run`, `table_run`): the loop keeps the verdict from the
    // state it is in on the code points left.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(steps): Tracked<&mut nat>
        requires
            self.wf(),
        ensures
            *final(steps) <= *old(steps) + haystack@.len() + 1,
            r == self.spec_run(haystack@),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[inline]
    pub(crate) fn run<C: Counter>(&self, haystack: &str, count: &mut C) -> bool {
        let mut s = self.start;
        if s <= ACCEPT {
            return s == ACCEPT;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0: nat = *steps;
            let ghost syms = self.alphabet.spec_classes(haystack@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == haystack@,
                *steps == s0 + it.index(),
                s > ACCEPT,
                self.spec_run(haystack@) == table_run(
                    self.table@,
                    self.eoi@,
                    self.stride as int,
                    s,
                    syms,
                    it.index() as int,
                ),
        ))]
        for c in haystack.chars() {
            let class = self.alphabet.class(c);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost k = it.index() as int;
                let ghost from = s;
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(syms[k] == class); }
            count.step();
            #[cfg(verus_keep_ghost)]
            proof! { *steps = *steps + 1; }
            // In range by the validator: s < n and class < stride, so the
            // index is below n·stride, the table's length.
            #[cfg(verus_keep_ghost)]
            proof! { lemma_index(s, self.stride, class); }
            s = self
                .table
                .get(usize::from(s) * self.stride + class)
                .copied()
                .unwrap_or(DEAD);
            // Verus (P4): one step of the table, which ends the run in
            // the dead or the accepting state.
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(s == cell(self.table@, self.stride as int, from as int, syms[k]));
                assert(table_run(self.table@, self.eoi@, self.stride as int, from, syms, k)
                    == table_run(self.table@, self.eoi@, self.stride as int, s, syms, k + 1));
                assert(s <= ACCEPT ==> table_run(
                    self.table@,
                    self.eoi@,
                    self.stride as int,
                    s,
                    syms,
                    k + 1,
                ) == (s == ACCEPT));
            }
            if s <= ACCEPT {
                return s == ACCEPT;
            }
        }
        count.step();
        #[cfg(verus_keep_ghost)]
        proof! { *steps = *steps + 1; }
        self.eoi.get(usize::from(s)).copied().unwrap_or(false)
    }

    /// The lookaround bits at boundary `at`, from the rows.
    // Verus (P1): `j` counted by hand, where it was `enumerate`, which this
    // Verus's vstd does not specify (METRICS.md, P1). Below
    // 2^bits, so below 64.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.looks@.len() <= MAX_LOOK_BITS,
        ensures
            r < 64,
    ))]
    #[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[inline]
    fn bits_at<R: Rows>(&self, rows: &R, at: usize) -> usize {
        let mut b = 0;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                j == it.index(),
                it.seq().len() == self.looks@.len(),
                b < 64,
        ))]
        for &index in self.looks.iter() {
            if rows.holds(index, at) {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_bit(b, j); }
                b |= 1 << j;
            }
            j += 1;
        }
        b
    }

    /// The search of a pattern whose lookarounds' rows are `rows`, each
    /// symbol a class and the bits at the boundary before its code point:
    /// at most n + 1 table steps.
    // Verus (P1): as `run`, a symbol below 2^14 (`lemma_symbol`); the
    // boundary's index counts the code points read. (P2): as `run`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(steps): Tracked<&mut nat>
        requires
            self.wf(),
        ensures
            *final(steps) <= *old(steps) + haystack@.len() + 1,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn run_rows<C: Counter, R: Rows>(
        &self,
        haystack: &str,
        rows: &R,
        count: &mut C,
    ) -> bool {
        let mut s = self.start;
        if s <= ACCEPT {
            return s == ACCEPT;
        }
        let mut at = 0usize;
        #[cfg(verus_keep_ghost)]
        proof! { crate::trusted::axiom_str_len(haystack); lemma_symbols(); }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0: nat = *steps; }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                at == it.index(),
                it.seq() == haystack@,
                *steps == s0 + it.index(),
        ))]
        for c in haystack.chars() {
            let symbol = self.alphabet.class(c) << self.bits | self.bits_at(rows, at);
            count.step();
            #[cfg(verus_keep_ghost)]
            proof! { *steps = *steps + 1; }
            #[cfg(verus_keep_ghost)]
            proof! { lemma_index(s, self.stride, symbol); }
            s = self
                .table
                .get(usize::from(s) * self.stride + symbol)
                .copied()
                .unwrap_or(DEAD);
            if s <= ACCEPT {
                return s == ACCEPT;
            }
            at += 1;
        }
        count.step();
        #[cfg(verus_keep_ghost)]
        proof! { *steps = *steps + 1; }
        let end = usize::from(s) << self.bits | self.bits_at(rows, at);
        self.eoi.get(end).copied().unwrap_or(false)
    }

    /// A lookaround's pass on L1 over the `n` code points of `haystack`,
    /// in the DFA's direction, reading the inner lookarounds' `rows`: bit
    /// `at` of `out` is set at every boundary where the body matches, or,
    /// if `negative`, where it does not (`out` is clear on entry and holds
    /// at least n + 1 bits). One table step per code point and the end
    /// step, at most n + 1; once in the dead state, which outputs nothing,
    /// the rest of the row is filled at once.
    // Verus (P2): at most n + 1 steps, as `run`.
    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        with Tracked(steps): Tracked<&mut nat>
        requires
            self.wf(),
        ensures
            *final(steps) <= *old(steps) + haystack@.len() + 1,
    ))]
    pub(crate) fn pass<C: Counter, R: Rows>(
        &self,
        haystack: &str,
        n: usize,
        negative: bool,
        rows: &R,
        out: &mut [u64],
        count: &mut C,
    ) {
        if self.mode.reverse {
            #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(haystack@), Tracked(&mut *steps)))]
            self.pass_over::<C, R, true>(haystack.chars(), n, negative, rows, out, count);
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(haystack@), Tracked(&mut *steps)))]
            self.pass_over::<C, R, false>(haystack.chars(), n, negative, rows, out, count);
        }
    }

    /// [`Dfa::pass`] over the code points in the order it reads them:
    /// right to left with `REV` (as the DFA's mode says).
    // Verus (P1): `Chars` read through `pikevm::read`, where it was
    // `chars.rev()` (METRICS.md, P1), over `text`, the code points
    // of `chars`; the boundary's index saturates.
    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        with Ghost(text): Ghost<Seq<char>>, Tracked(steps): Tracked<&mut nat>
        requires
            self.wf(),
            self.mode.reverse == REV,
            chars.remaining() == text,
        ensures
            *final(steps) <= *old(steps) + text.len() + 1,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn pass_over<C: Counter, R: Rows, const REV: bool>(
        &self,
        mut chars: Chars<'_>,
        n: usize,
        negative: bool,
        rows: &R,
        out: &mut [u64],
        count: &mut C,
    ) {
        let reverse = self.mode.reverse;
        let mut s = self.start;
        let mut at = if reverse { n } else { 0 };
        #[cfg(verus_keep_ghost)]
        proof! { lemma_symbols(); }
        // Verus (P1): the code points read so far.
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost mut done: int = 0; let ghost s0: nat = *steps; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= done,
                done + chars.remaining().len() == text.len(),
                *steps == s0 + done,
            decreases text.len() - done,
        ))]
        while let Some(c) = read::<REV>(&mut chars) {
            if s == DEAD {
                // Nothing matches at this boundary or any after it.
                if negative {
                    if reverse {
                        set_range(out, 0, at);
                    } else {
                        set_range(out, at, n);
                    }
                }
                return;
            }
            let symbol = self.alphabet.class(c) << self.bits | self.bits_at(rows, at);
            count.step();
            #[cfg(verus_keep_ghost)]
            proof! { *steps = *steps + 1; lemma_index(s, self.stride, symbol); }
            let t = self
                .table
                .get(usize::from(s) * self.stride + symbol)
                .copied()
                .unwrap_or(DEAD);
            if (t & OUT != 0) != negative {
                set_bit(out, at);
            }
            s = t & !OUT;
            at = if reverse {
                at.saturating_sub(1)
            } else {
                at.saturating_add(1)
            };
            #[cfg(verus_keep_ghost)]
            proof! { done = done + 1; }
        }
        count.step();
        #[cfg(verus_keep_ghost)]
        proof! { *steps = *steps + 1; }
        let end = usize::from(s) << self.bits | self.bits_at(rows, at);
        if self.eoi.get(end).copied().unwrap_or(false) != negative {
            set_bit(out, at);
        }
    }

    /// The number of states, the dead and accept states included.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.n_states(),
    ))]
    pub(crate) fn states(&self) -> usize {
        self.eoi.len() >> self.bits
    }

    /// The number of classes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.n_classes()))]
    pub(crate) fn classes(&self) -> usize {
        self.alphabet.len()
    }

    /// The number of lookaround bits in a symbol.
    pub(crate) fn look_bits(&self) -> usize {
        self.bits
    }

    /// The bytes of the tables: transitions, end-of-input flags, alphabet.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.size()))]
    pub(crate) fn bytes(&self) -> usize {
        self.table
            .len()
            .saturating_mul(2)
            .saturating_add(self.eoi.len())
            .saturating_add(self.alphabet.bytes())
            .saturating_add(self.looks.len().saturating_mul(4))
    }

    /// The alphabet.
    #[cfg(test)]
    pub(crate) fn alphabet(&self) -> &Alphabet {
        &self.alphabet
    }

    /// The bytes the DFA holds on the heap.
    #[cfg(test)]
    pub(crate) fn heap_bytes(&self) -> usize {
        self.alphabet.starts.capacity() * 4
            + self.alphabet.classes.capacity()
            + self.table.capacity() * 2
            + self.eoi.capacity()
            + self.looks.capacity() * 4
    }
}

/// Whether `v` is strictly increasing.
// Verus (P1): the validator's test of the alphabet's starts, a loop where
// it was `windows(2).all(..)`, which this Verus's vstd does not specify.
// (P4): proven to say yes only of a slice that is.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> forall|a: int, b: int| 0 <= a < b < v@.len() ==> v@[a] < v@[b],
))]
fn increasing(v: &[u32]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            forall|a: int, b: int| 0 <= a < b < i && b < v@.len() ==> v@[a] < v@[b],
        decreases v@.len() - i,
    ))]
    while i < v.len() {
        if v[i - 1] >= v[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Sets bits `lo..=hi` of a row of words.
// Verus (P1): `at + 63` is computed only at a multiple of 64, which is at
// most `usize::MAX - 63`, so it cannot overflow, whatever `hi` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn set_range(row: &mut [u64], lo: usize, hi: usize) {
    for at in lo..=hi {
        if at % 64 == 0 && at + 63 <= hi {
            if let Some(w) = row.get_mut(at / 64) {
                *w = u64::MAX;
            }
        } else {
            set_bit(row, at);
        }
    }
}

// Verus only (P1): what the matching loops require of a DFA, which its
// validator establishes, and the arithmetic of its indices; erased by plain
// rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Dfa {
    /// What the matching loops need of a DFA: at most `MAX_LOOK_BITS`
    /// lookaround bits, one lookaround for each, and rows of at most
    /// 255 · 64 symbols. [`Dfa::check`] proves it.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.bits <= MAX_LOOK_BITS
        &&& self.looks@.len() == self.bits
        &&& self.stride <= MAX_CLASSES * 64
        // (P4): the alphabet's starts in order, for the lookup's meaning.
        &&& self.alphabet.sorted()
    }
}

/// `1 << min(bits, MAX_LOOK_BITS)` is 1 to 64.
proof fn lemma_width(bits: usize)
    ensures
        1 <= (1usize << (if bits < MAX_LOOK_BITS { bits } else { MAX_LOOK_BITS })) <= 64,
{
    let k = if bits < MAX_LOOK_BITS { bits } else { MAX_LOOK_BITS };
    assert(1 <= (1usize << k) <= 64) by (bit_vector)
        requires k <= 6;
}

/// Setting bit `j < 6` of a value below 64 keeps it below 64.
proof fn lemma_bit(b: usize, j: usize)
    requires
        b < 64,
        j < 6,
    ensures
        (b | (1usize << j)) < 64,
{
    assert((b | (1usize << j)) < 64) by (bit_vector)
        requires b < 64, j < 6;
}

/// A symbol, a class below 256 shifted by at most `MAX_LOOK_BITS` bits
/// and or-ed with the bits below 64, is below 2^14.
proof fn lemma_symbol(class: usize, bits: usize, b: usize)
    requires
        class < 256,
        bits <= 6,
        b < 64,
    ensures
        (class << bits | b) < 16384,
{
    assert((class << bits | b) < 16384) by (bit_vector)
        requires class < 256, bits <= 6, b < 64;
}

/// [`lemma_symbol`] for every class, shift and bits.
proof fn lemma_symbols()
    ensures
        forall|class: usize, bits: usize, b: usize|
            class < 256 && bits <= 6 && b < 64 ==> #[trigger] (class << bits | b) < 16384,
{
    assert forall|class: usize, bits: usize, b: usize|
        class < 256 && bits <= 6 && b < 64 implies #[trigger] (class << bits | b) < 16384 by {
        lemma_symbol(class, bits, b);
    }
}

/// A table index, a state of 16 bits times a stride of at most 255 · 64
/// plus a symbol below 2^14, is below 2^31: no overflow on any target of
/// 32 bits or more.
proof fn lemma_index(s: u16, stride: usize, symbol: usize)
    requires
        stride <= MAX_CLASSES * 64,
        symbol < 16384,
    ensures
        (s as int) * (stride as int) + symbol < 0x8000_0000,
{
    assert((s as int) * (stride as int) <= 65535 * 16320) by (nonlinear_arith)
        requires s <= 65535, stride <= 16320;
}
} // verus!

// Verus only (P4): the DFA against its NFA (`docs/VERIFICATION.md`, P4):
// what a table computes on a string, what the alphabet and the
// construction's tables are to the NFA (`lang.rs`), and the contracts
// between the construction's parts; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// How many of `s` are at most `u`: for starts in order, the partition
/// point that [`Alphabet::class`] reads.
pub(crate) open spec fn count_le(s: Seq<u32>, u: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_le(s.drop_last(), u) + if s.last() <= u {
            1nat
        } else {
            0nat
        }
    }
}

/// Starts in order are partitioned at [`count_le`].
pub(crate) proof fn lemma_count_le(s: Seq<u32>, u: u32)
    requires
        forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j],
    ensures
        count_le(s, u) <= s.len(),
        forall|i: int| 0 <= i < count_le(s, u) ==> s[i] <= u,
        forall|i: int| count_le(s, u) <= i < s.len() ==> s[i] > u,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert(forall|i: int| 0 <= i < t.len() ==> t[i] == s[i]);
        lemma_count_le(t, u);
    }
}

impl Alphabet {
    /// The starts above ASCII come in order (they may repeat), so that
    /// the lookup's partition point is the last start at most the code
    /// point.
    pub(crate) closed spec fn sorted(&self) -> bool {
        forall|i: int, j: int|
            0 <= i < j < self.starts@.len() ==> self.starts@[i] <= self.starts@[j]
    }

    /// The class of `c`, as [`Alphabet::class`] reads it from the tables.
    pub(crate) closed spec fn spec_class(&self, c: char) -> int {
        let u = c as u32;
        if u < 128 {
            self.ascii@[u as int] as int
        } else {
            let i = count_le(self.starts@, u);
            if 1 <= i <= self.classes@.len() {
                self.classes@[i - 1] as int
            } else {
                0
            }
        }
    }

    /// The classes of a string's code points.
    pub(crate) closed spec fn spec_classes(&self, text: Seq<char>) -> Seq<int> {
        Seq::new(text.len(), |i: int| self.spec_class(text[i]))
    }
}

/// The entry of `table`, rows of `stride` symbols, for state `s` and
/// symbol `sym`, as the matching loop reads it: the dead state where the
/// table has none.
pub(crate) open spec fn cell(table: Seq<u16>, stride: int, s: int, sym: int) -> u16 {
    let i = s * stride + sym;
    if 0 <= i < table.len() {
        table[i]
    } else {
        0
    }
}

/// **What a table computes** on the symbols `syms` from `k` on, in state
/// `s`: the verdict of [`Dfa::run`]'s loop. The dead state (0) and the
/// accepting state (1) end it at once; else a step on each symbol, and at
/// the end the state's end-of-input verdict.
pub(crate) open spec fn table_run(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    s: u16,
    syms: Seq<int>,
    k: int,
) -> bool
    decreases syms.len() - k,
{
    if s <= 1 {
        s == 1
    } else if k >= syms.len() {
        if (s as int) < eoi.len() {
            eoi[s as int]
        } else {
            false
        }
    } else {
        table_run(table, eoi, stride, cell(table, stride, s as int, syms[k]), syms, k + 1)
    }
}

/// Tables of a search that reads no lookaround, as the minimisation is
/// given them: rows of `stride` symbols for some q states, every entry one
/// of them, the dead state's row all dead and its end-of-input verdict
/// false, the accepting state's row all accepting and its verdict true.
pub(crate) open spec fn tables_closed(table: Seq<u16>, eoi: Seq<bool>, stride: int, start: u16) -> bool {
    &&& stride >= 1
    &&& 2 <= eoi.len() <= 0x1_0000
    &&& table.len() == eoi.len() * stride
    &&& (start as int) < eoi.len()
    &&& forall|i: int| 0 <= i < table.len() ==> (#[trigger] table[i] as int) < eoi.len()
    &&& forall|c: int| 0 <= c < stride ==> #[trigger] cell(table, stride, 0, c) == 0
    &&& forall|c: int| 0 <= c < stride ==> #[trigger] cell(table, stride, 1, c) == 1
    &&& !eoi[0]
    &&& eoi[1]
}

/// What the minimisation is to keep (OPEN, `docs/VERIFICATION.md`, P4): of
/// the tables of a search that reads no lookaround, closed
/// ([`tables_closed`]), the minimised tables compute, on every string of
/// symbols, the verdict of the tables given.
#[verifier::opaque]
pub(crate) open spec fn minimised(
    pass: bool,
    width: usize,
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    start: u16,
    table2: Seq<u16>,
    eoi2: Seq<bool>,
    start2: u16,
) -> bool {
    !pass && width == 1 && tables_closed(table, eoi, stride, start) ==> forall|syms: Seq<int>|
        symbols(syms, stride) ==> #[trigger] table_run(table2, eoi2, stride, start2, syms, 0)
            == table_run(table, eoi, stride, start, syms, 0)
}

/// Symbols of rows of `stride`.
pub(crate) open spec fn symbols(syms: Seq<int>, stride: int) -> bool {
    forall|i: int| 0 <= i < syms.len() ==> 0 <= #[trigger] syms[i] < stride
}

impl Dfa {
    /// **The DFA's verdict** on a string, as [`Dfa::run`] computes it: its
    /// table's on the classes of the code points, from the start state.
    pub(crate) closed spec fn spec_run(&self, text: Seq<char>) -> bool {
        table_run(
            self.table@,
            self.eoi@,
            self.stride as int,
            self.start,
            self.alphabet.spec_classes(text),
            0,
        )
    }

    /// **The DFA against its NFA**: on every string, the DFA's verdict is
    /// whether `nfa` matches somewhere in it (`Nfa::matches`, `lang.rs`),
    /// for an NFA that reads no lookaround.
    pub(crate) closed spec fn recognises(&self, nfa: Nfa) -> bool {
        forall|text: Seq<char>| #[trigger] self.spec_run(text) == nfa.matches(text, no_rows())
    }
}

impl Needs {
    /// [`Needs::before`], as a specification.
    spec fn spec_before(self, k: u8) -> u8 {
        if k == K_START && self.start {
            K_START
        } else if k == K_WORD && (self.word || self.word_i) {
            K_WORD
        } else if k == K_WORD_I && self.word_i {
            K_WORD_I
        } else if k == K_LT && self.line_before {
            K_LT
        } else {
            K_OTHER
        }
    }

    /// [`Needs::after`], as a specification.
    spec fn spec_after(self, k: u8) -> u8 {
        if k == K_END {
            K_END
        } else if k == K_WORD && (self.word || self.word_i) {
            K_WORD
        } else if k == K_WORD_I && self.word_i {
            K_WORD_I
        } else if k == K_LT && self.line_after {
            K_LT
        } else {
            K_OTHER
        }
    }

    /// Whether these needs tell apart what assertion `a` reads: what the
    /// construction sets for every assertion of the NFA.
    spec fn covers(self, a: Assertion) -> bool {
        match a {
            Assertion::InputStart => self.start,
            Assertion::InputEnd => true,
            Assertion::LineStart => self.start && self.line_before,
            Assertion::LineEnd => self.line_after,
            Assertion::WordBoundary | Assertion::NotWordBoundary => self.word,
            Assertion::WordBoundaryIgnoreCase | Assertion::NotWordBoundaryIgnoreCase => self.word_i,
        }
    }
}

/// [`holds`], as a specification.
spec fn spec_holds(a: Assertion, before: u8, after: u8) -> bool {
    match a {
        Assertion::InputStart => before == K_START,
        Assertion::InputEnd => after == K_END,
        Assertion::LineStart => before == K_START || before == K_LT,
        Assertion::LineEnd => after == K_END || after == K_LT,
        Assertion::WordBoundary => (before == K_WORD) != (after == K_WORD),
        Assertion::NotWordBoundary => (before == K_WORD) == (after == K_WORD),
        Assertion::WordBoundaryIgnoreCase => (before == K_WORD || before == K_WORD_I) != (after
            == K_WORD || after == K_WORD_I),
        Assertion::NotWordBoundaryIgnoreCase => (before == K_WORD || before == K_WORD_I) == (after
            == K_WORD || after == K_WORD_I),
    }
}

/// The assertions that hold between neighbours of kinds `before` and
/// `after`, as the construction decides them.
spec fn ahk(before: u8, after: u8) -> ISet<Assertion> {
    ISet::new(|a: Assertion| spec_holds(a, before, after))
}

/// Whether `k` is a kind the alphabet may give the class of the code point
/// `ch`, for these needs: one of the four kinds of a code point, the word
/// kind exactly for a word character where the needs tell those apart,
/// and so for the two word characters under `i` and for the line
/// terminators.
spec fn kind_ok(needs: Needs, k: u8, ch: char) -> bool {
    &&& k == K_WORD || k == K_WORD_I || k == K_LT || k == K_OTHER
    &&& needs.word || needs.word_i ==> (k == K_WORD <==> is_word(ch))
    &&& needs.word_i ==> (k == K_WORD_I <==> is_extra_word(ch))
    &&& needs.line_before || needs.line_after ==> (k == K_LT <==> is_line_terminator(ch))
}

/// **The kinds decide the assertions.** An assertion the needs cover holds
/// between two neighbours, as ECMA-262 decides it from the code points
/// (`lang::assertion_holds`), exactly when the construction's `holds` says
/// so of their kinds as the needs project them: the start's and the end's
/// kinds where there is no neighbour, else a kind the alphabet may give
/// the neighbour's class.
proof fn lemma_kinds(needs: Needs, a: Assertion, before: Option<char>, after: Option<char>, kb: u8, ka: u8)
    requires
        needs.covers(a),
        before matches Some(x) ==> kind_ok(needs, kb, x),
        after matches Some(y) ==> kind_ok(needs, ka, y),
    ensures
        spec_holds(
            a,
            needs.spec_before(if before is None { K_START } else { kb }),
            needs.spec_after(if after is None { K_END } else { ka }),
        ) == assertion_holds(a, before, after),
{
}

/// Whether bit `c` of a set's bitmap of classes is set, as the
/// construction reads it.
spec fn class_bit(h: [u64; 4], c: int) -> bool {
    0 <= c < 256 && (h@[c / 64] & (1u64 << ((c % 64) as u64))) != 0
}

/// The intervals of each of a list of sets.
spec fn views(sets: Seq<&[(u32, u32)]>) -> Seq<Seq<(u32, u32)>> {
    Seq::new(sets.len(), |i: int| sets[i]@)
}

/// Every set of the list is as the NFA's validator checks one.
spec fn all_ordered(sets: Seq<Seq<(u32, u32)>>) -> bool {
    forall|i: int| 0 <= i < sets.len() ==> ordered(#[trigger] sets[i])
}

impl Classes {
    /// **The alphabet against the sets**: every code point has a class;
    /// a set's bitmap holds a class exactly when the set holds the class's
    /// code points, all of them or none; and each class's kind is one its
    /// code points may have for these needs ([`kind_ok`]).
    spec fn models(&self, sets: Seq<Seq<(u32, u32)>>, needs: Needs) -> bool {
        &&& self.alphabet.sorted()
        &&& 1 <= self.alphabet.n_classes() <= MAX_CLASSES
        &&& self.kind@.len() == self.alphabet.n_classes()
        &&& self.holds@.len() == sets.len()
        &&& forall|ch: char|
            0 <= #[trigger] self.alphabet.spec_class(ch) < self.alphabet.n_classes()
        &&& forall|i: int, ch: char|
            0 <= i < sets.len() ==> (class_bit(self.holds@[i], self.alphabet.spec_class(ch))
                <==> #[trigger] in_set(sets[i], ch as u32))
        &&& forall|ch: char|
            kind_ok(needs, self.kind@[#[trigger] self.alphabet.spec_class(ch)], ch)
    }
}

/// Each `Set` instruction's entry of `set_of` is the index, in `sets`, of
/// its intervals.
spec fn set_of_ok(nfa: Nfa, set_of: Seq<u32>, sets: Seq<Seq<(u32, u32)>>) -> bool {
    &&& set_of.len() == nfa.insts@.len()
    &&& forall|p: Pc|
        nfa.has(p) ==> match #[trigger] nfa.insts@[p as int] {
            Inst::Set { first, len, .. } => (set_of[p as int] as int) < sets.len()
                && sets[set_of[p as int] as int] == nfa.spec_set(first, len),
            _ => true,
        }
}

/// The needs cover every assertion of the NFA.
spec fn needs_cover(nfa: Nfa, needs: Needs) -> bool {
    forall|p: Pc|
        nfa.has(p) ==> match #[trigger] nfa.insts@[p as int] {
            Inst::Assert(a, _) => needs.covers(a),
            _ => true,
        }
}

/// The subset construction of a search read left to right that reads no
/// lookaround, as a specification: what [`subsets`] computes, over sets
/// of instructions.
ghost struct Abs {
    nfa: Nfa,
    /// Each instruction's set, among the distinct sets.
    set_of: Seq<u32>,
    /// Each distinct set's classes, as a bitmap.
    holds: Seq<[u64; 4]>,
    /// Each class's kind as the neighbour after a boundary.
    input_kind: Seq<u8>,
    /// Each class's kind as the neighbour before the next boundary.
    kept_kind: Seq<u8>,
    /// The kind kept in the first state: the input's start.
    first_kind: u8,
    /// The kind read at the last boundary: the input's end.
    end_kind: u8,
    /// What every state also holds the closure of: the start instruction,
    /// or nothing for an NFA anchored at the input's start.
    extra: ISet<Pc>,
}

impl Abs {
    /// The classes.
    spec fn classes(&self) -> int {
        self.input_kind.len() as int
    }

    /// Whether the `Set` instruction `p` holds class `c`, as the
    /// construction reads it from the bitmaps.
    spec fn holds_class(&self, p: Pc, c: int) -> bool {
        &&& (p as int) < self.set_of.len()
        &&& (self.set_of[p as int] as int) < self.holds.len()
        &&& class_bit(self.holds[self.set_of[p as int] as int], c)
    }

    /// The closure of a state's instructions `s` at a boundary between
    /// neighbours of kinds `kept` and `read`.
    spec fn boundary(&self, s: ISet<Pc>, kept: u8, read: u8) -> ISet<Pc> {
        self.nfa.closure(ahk(kept, read), ISet::empty(), s)
    }

    /// Where the `Set` instructions of `c` that hold class `class` step
    /// to.
    spec fn moved(&self, c: ISet<Pc>, class: int) -> ISet<Pc> {
        ISet::new(
            |q: Pc|
                exists|p: Pc|
                    c.contains(p) && self.nfa.has(p) && (#[trigger] self.nfa.insts@[p as int]
                        matches Inst::Set { next, .. } && next == q) && self.holds_class(
                        p,
                        class,
                    ),
        )
    }

    /// The instructions of the state after a state of instructions `s`
    /// and kept kind `kept` reads class `class`: those moved to and the
    /// extra, closed over splits, the splits left out.
    spec fn next(&self, s: ISet<Pc>, kept: u8, class: int) -> ISet<Pc> {
        self.nfa.kept(
            self.nfa.closure(
                ISet::empty(),
                ISet::empty(),
                self.moved(self.boundary(s, kept, self.input_kind[class]), class).union(self.extra),
            ),
        )
    }

    /// The instructions of the first state.
    spec fn first(&self) -> ISet<Pc> {
        self.nfa.kept(self.nfa.closure(ISet::empty(), ISet::empty(), iset![self.nfa.start]))
    }

    /// Whether `t` is the state of kind `k` and instructions `x`, among
    /// states whose kinds and instructions are `sem` (state 2 + i has
    /// `sem[i]`): the accepting state (1) if `x` holds `Match`, the dead
    /// state (0) if `x` is empty, else a state of that kind and those
    /// instructions.
    spec fn target(&self, t: u16, k: u8, x: ISet<Pc>, sem: Seq<(u8, ISet<Pc>)>) -> bool {
        if self.nfa.matched(x) {
            t == 1
        } else if x =~= ISet::empty() {
            t == 0
        } else {
            &&& 2 <= t < 2 + sem.len()
            &&& sem[t - 2].0 == k
            &&& sem[t - 2].1 =~= x
        }
    }

    /// **The construction's tables**: `table`, `eoi` and `start` are those
    /// of the subset construction, for states whose kinds and instructions
    /// are `sem`. The dead and the accepting state's rows are their own;
    /// the start state is the first state's; a state's entry for a class
    /// is the accepting state if the closure at the boundary before a code
    /// point of that class holds `Match`, else the state of what that
    /// closure moves to; and its end-of-input verdict is whether the
    /// closure at the input's end holds `Match`.
    spec fn tables(&self, table: Seq<u16>, eoi: Seq<bool>, start: u16, sem: Seq<(u8, ISet<Pc>)>) -> bool {
        let n = self.classes();
        &&& n >= 1
        &&& self.kept_kind.len() == n
        &&& 2 + sem.len() <= 0x1_0000
        &&& table.len() == (2 + sem.len()) * n
        &&& eoi.len() == 2 + sem.len()
        &&& forall|c: int| 0 <= c < n ==> #[trigger] cell(table, n, 0, c) == 0
        &&& forall|c: int| 0 <= c < n ==> #[trigger] cell(table, n, 1, c) == 1
        &&& !eoi[0]
        &&& eoi[1]
        &&& self.target(start, self.first_kind, self.first(), sem)
        &&& forall|s: int, c: int|
            2 <= s < 2 + sem.len() && 0 <= c < n ==> {
                let t = #[trigger] cell(table, n, s, c);
                if self.nfa.matched(self.boundary(sem[s - 2].1, sem[s - 2].0, self.input_kind[c])) {
                    t == 1
                } else {
                    self.target(t, self.kept_kind[c], self.next(sem[s - 2].1, sem[s - 2].0, c), sem)
                }
            }
        &&& forall|s: int|
            2 <= s < 2 + sem.len() ==> #[trigger] eoi[s] == self.nfa.matched(
                self.boundary(sem[s - 2].1, sem[s - 2].0, self.end_kind),
            )
    }
}

/// The subset construction's specification for an NFA, its sets' indices
/// and the alphabet's classes, read left to right: each class's kinds as
/// the needs project them, and the start instruction in every state
/// unless the search is anchored (`unanchored`).
spec fn abs_of(nfa: Nfa, set_of: Seq<u32>, classes: Classes, needs: Needs, unanchored: bool) -> Abs {
    Abs {
        nfa,
        set_of,
        holds: classes.holds@,
        input_kind: Seq::new(classes.kind@.len(), |c: int| needs.spec_after(classes.kind@[c])),
        kept_kind: Seq::new(classes.kind@.len(), |c: int| needs.spec_before(classes.kind@[c])),
        first_kind: needs.spec_before(K_START),
        end_kind: K_END,
        extra: if unanchored {
            iset![nfa.start]
        } else {
            ISet::empty()
        },
    }
}

/// **The simulation.** Tables that are the subset construction's
/// ([`Abs::tables`]), over an alphabet that models the NFA's sets
/// ([`Classes::models`]), with needs that cover its assertions, decide the
/// NFA's search on every string: the table's verdict on the classes of
/// `text` is whether the NFA matches somewhere in it. The start
/// instruction is in every state (`unanchored`) unless the NFA is anchored
/// at the input's start.
proof fn lemma_tables_decide(
    nfa: Nfa,
    set_of: Seq<u32>,
    classes: Classes,
    sets: Seq<Seq<(u32, u32)>>,
    needs: Needs,
    unanchored: bool,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    text: Seq<char>,
)
    requires
        nfa.wf(),
        nfa.no_looks(),
        classes.models(sets, needs),
        set_of_ok(nfa, set_of, sets),
        needs_cover(nfa, needs),
        unanchored || nfa.start_anchored(),
        abs_of(nfa, set_of, classes, needs, unanchored).tables(table, eoi, start, sem),
    ensures
        table_run(
            table,
            eoi,
            classes.alphabet.n_classes() as int,
            start,
            classes.alphabet.spec_classes(text),
            0,
        ) == nfa.matches(text, no_rows()),
{
    // The simulation of this search (`dfa/sim.rs`), on the classes of the
    // text's code points.
    let sim = sim::Sim { nfa, set_of, classes, sets, needs, unanchored, text };
    let syms = classes.alphabet.spec_classes(text);
    assert(syms.len() == text.len());
    assert(forall|i: int| 0 <= i < syms.len() ==> syms[i] == sim.class(i));
    sim::lemma_sim_decide(sim, table, eoi, start, sem, syms);
}

/// The construction's tables are closed ([`tables_closed`]).
proof fn lemma_tables_closed(abs: Abs, table: Seq<u16>, eoi: Seq<bool>, start: u16, sem: Seq<(u8, ISet<Pc>)>)
    requires
        abs.tables(table, eoi, start, sem),
    ensures
        tables_closed(table, eoi, abs.classes(), start),
{
    sim::lemma_sim_closed(abs, table, eoi, start, sem);
}

impl Raw {
    /// **The construction against its NFA**: the alphabet's lookup is in
    /// order and gives every code point a symbol of the tables, the tables
    /// are closed, and on every string their verdict is whether `nfa`
    /// matches somewhere in it.
    spec fn decides(&self, nfa: Nfa) -> bool {
        &&& self.bits == 0
        &&& self.alphabet.sorted()
        &&& forall|ch: char| 0 <= #[trigger] self.alphabet.spec_class(ch) < self.stride
        &&& tables_closed(self.table@, self.eoi@, self.stride as int, self.start)
        &&& forall|text: Seq<char>|
            table_run(
                self.table@,
                self.eoi@,
                self.stride as int,
                self.start,
                #[trigger] self.alphabet.spec_classes(text),
                0,
            ) == nfa.matches(text, no_rows())
    }
}

impl Closer<'_> {
    /// The lookarounds that hold at a boundary whose bits are `bits`: those
    /// whose bit is set.
    spec fn spec_lh(&self, bits: usize) -> ISet<u32> {
        ISet::new(
            |x: u32|
                (x as int) < self.bit_of@.len() && self.bit_of@[x as int] != NO_BIT && (bits
                    >> (self.bit_of@[x as int] as usize)) & 1 != 0,
        )
    }

    /// What [`Closer::splits`] leaves in `out`: the closure of `seeds`
    /// over splits only, the splits left out.
    #[verifier::opaque]
    spec fn splits_ok(&self, seeds: Seq<Pc>, out: Seq<Pc>) -> bool {
        pcs(out) =~= self.nfa.kept(self.nfa.closure(ISet::empty(), ISet::empty(), pcs(seeds)))
    }

    /// What [`Closer::boundary`] gives for the closure of `state` at a
    /// boundary between neighbours of kinds `before` and `after` with the
    /// lookaround bits `bits`: `m`, whether it holds `Match`, and in
    /// `sets` its set instructions (for a search that found `Match`, which
    /// stops there, `sets` is not all of them, and nothing is said of it).
    #[verifier::opaque]
    spec fn boundary_ok(&self, state: Seq<Pc>, before: u8, after: u8, bits: usize, m: bool, sets: Seq<Pc>) -> bool {
        let c = self.nfa.closure(ahk(before, after), self.spec_lh(bits), pcs(state));
        &&& m == self.nfa.matched(c)
        &&& self.go_on || !m ==> pcs(sets) =~= self.nfa.sets_of(c)
    }
}

/// What [`subsets`] returns for a search read left to right that reads no
/// lookaround: the subset construction's tables ([`Abs::tables`]) for some
/// states, with the start instruction in every state unless the NFA is
/// anchored at the input's start.
#[verifier::opaque]
spec fn subsets_ok(
    nfa: Nfa,
    set_of: Seq<u32>,
    classes: Classes,
    needs: Needs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
) -> bool {
    exists|sem: Seq<(u8, ISet<Pc>)>, unanchored: bool|
        {
            &&& unanchored || nfa.start_anchored()
            &&& #[trigger] abs_of(nfa, set_of, classes, needs, unanchored).tables(
                table,
                eoi,
                start,
                sem,
            )
        }
}

impl Refiner {
    /// A new refiner: one class of every code point.
    spec fn is_new(&self) -> bool {
        &&& self.cuts@ =~= seq![0u32]
        &&& self.cls@ =~= seq![0u8]
        &&& self.classes == 1
    }

    /// Whether the partition is refined by every set of `sets` and by what
    /// the assertions of `needs` read, so that the alphabet finished from
    /// it models them ([`Classes::models`]).
    spec fn done(&self, sets: Seq<Seq<(u32, u32)>>, needs: Needs) -> bool {
        &&& parted(self.cuts@, self.cls@, self.classes as int)
        &&& all_ordered(sets)
        &&& forall|i: int| 0 <= i < sets.len() ==> uniform(self.cuts@, self.cls@, #[trigger] sets[i])
        &&& needs.word || needs.word_i ==> uniform(self.cuts@, self.cls@, set::spec_word())
        &&& needs.word_i ==> uniform(self.cuts@, self.cls@, set::spec_word_ignore_case())
        &&& needs.line_before || needs.line_after ==> uniform(
            self.cuts@,
            self.cls@,
            set::spec_line_terminator(),
        )
    }
}

} // verus!

// ---------------------------------------------------------------------------
// Subset construction.

/// The tables before minimisation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Raw {
    alphabet: Alphabet,
    stride: usize,
    table: Vec<u16>,
    eoi: Vec<bool>,
    start: u16,
    bits: usize,
    looks: Vec<u32>,
}

/// The closures' scratch: an epoch-stamped visited mark per instruction and
/// a stack, with the work spent so far.
// Verus (P3b): what the proof keeps of it is `Closer::wf`: a stamp per
// instruction, at most `isize::MAX` of them, the work within its limit,
// and every lookaround's bit below `MAX_LOOK_BITS` (or `NO_BIT`). A
// closure ends because each instruction it pushes was not stamped in the
// current epoch, and is stamped as it is pushed: the unstamped
// instructions plus the stack decrease at every pop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Closer<'a> {
    nfa: &'a Nfa,
    stamp: Vec<u32>,
    epoch: u32,
    stack: Vec<Pc>,
    work: u64,
    cap: u64,
    /// The bit of each lookaround in a symbol, by index ([`NO_BIT`] for
    /// one the NFA does not read).
    bit_of: Vec<u8>,
    /// A pass: a closure goes on past `Match`, which it records.
    go_on: bool,
}

/// The bit of a lookaround the NFA does not read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const NO_BIT: u8 = u8::MAX;

impl Closer<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).kept(old(self)),
            final(self).stamp == old(self).stamp,
            final(self).epoch == old(self).epoch,
            final(self).stack == old(self).stack,
            final(self).work >= old(self).work,
            r is Ok ==> final(self).wf(),
    ))]
    fn spend(&mut self, n: usize) -> Result<(), Refusal> {
        self.work = self.work.saturating_add(n as u64);
        if self.work > self.cap {
            Err(Refusal::Work)
        } else {
            Ok(())
        }
    }

    /// Starts a new closure: nothing visited.
    // Verus (P4): no instruction is stamped in the new epoch
    // (`Closer::seen` is empty): no stamp was above the old one
    // (`Closer::wf`), and when the epoch wraps every stamp is 0 and the
    // epoch 1.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kept(old(self)),
            final(self).work == old(self).work,
            final(self).stack@.len() == 0,
            final(self).seen() =~= ISet::<Pc>::empty(),
    ))]
    fn fresh(&mut self) {
        #[cfg(verus_keep_ghost)]
        proof! { reveal(stamps_le); }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamp.fill(0);
            self.epoch = 1;
        }
        self.stack.clear();
    }

    /// Marks `pc` visited and pushes it, if it was not.
    // Verus (P3b): a push only of an instruction not stamped yet, which it
    // stamps: the unstamped ones plus the stack stay as they were.
    // (P4): an instruction joins the visited (`Closer::seen`), and the
    // stack if it was not among them; a `pc` out of range changes nothing.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kept(old(self)),
            final(self).work == old(self).work,
            final(self).epoch == old(self).epoch,
            final(self).open() == old(self).open(),
            final(self).seen() =~= (if old(self).nfa.has(pc) {
                old(self).seen().insert(pc)
            } else {
                old(self).seen()
            }),
            final(self).stack@ =~= (if old(self).nfa.has(pc) && !old(self).seen().contains(pc) {
                old(self).stack@.push(pc)
            } else {
                old(self).stack@
            }),
    ))]
    fn visit(&mut self, pc: Pc) {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = self.stamp@; let ghost k0 = self.stack@.len(); }
        #[cfg(verus_keep_ghost)]
        proof! { reveal(stamps_le); }
        if let Some(s) = self.stamp.get_mut(pc as usize) {
            if *s != self.epoch {
                *s = self.epoch;
                self.stack.push(pc);
                #[cfg(verus_keep_ghost)]
                proof! { lemma_count_ne_update(s0, self.epoch, pc as int, self.epoch); }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { if self.stack@.len() == k0 { assert(self.stamp@ =~= s0); } }
    }

    /// The closure of `seeds` over splits only: the set, assertion,
    /// lookaround and `Match` instructions reached, sorted, into `out`.
    // Verus (P3b): each pop takes one off the unstamped instructions plus
    // the stack, which the pushes leave as they were; `out` grows by at
    // most one a pop, so `pops + out.len()` is at most twice the
    // instructions.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).kept(old(self)),
            final(self).work >= old(self).work,
            r is Ok ==> final(self).wf(),
            final(out)@.len() <= old(self).stamp@.len(),
            // (P4): the closure of the seeds over splits, the splits left
            // out (`Closer::splits_ok`).
            r is Ok ==> old(self).splits_ok(seeds@, final(out)@),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn splits(&mut self, seeds: &[Pc], out: &mut Vec<Pc>) -> Result<(), Refusal> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost c0 = *self; }
        self.fresh();
        out.clear();
        // Verus (P4): the closure in progress (`closing`), over splits
        // only: no assertion and no lookaround holds. `done` are the
        // instructions expanded, `st` the stack at the loop's head.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost nfa = *self.nfa;
            let ghost ah = ISet::<Assertion>::empty();
            let ghost lh = ISet::<u32>::empty();
            let ghost sd = pcs(seeds@);
            let ghost mut done = ISet::<Pc>::empty();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_count_ne_le(self.stamp@, self.epoch);
            lemma_closing_start(nfa, ah, lh, sd);
            assert(self.stack@ =~= Seq::<Pc>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                self.wf(),
                self.kept(&c0),
                self.work == c0.work,
                self.open() <= self.stamp@.len(),
                out@.len() == 0,
                it.seq() == seeds@.as_ref(),
                seeded(nfa, seeds@, it.index() as int, self.seen()),
                closing(nfa, ah, lh, sd, self.seen(), self.stack@, done, None),
        ))]
        for &pc in seeds {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pc == seeds@[it.index() as int]);
                lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, None, pc);
            }
            self.visit(pc);
        }
        let mut pops = 0usize;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost mut st = self.stack@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.kept(&c0),
                self.work == c0.work,
                pops + self.open() <= self.stamp@.len(),
                out@.len() <= pops,
                st == self.stack@,
                seeded(nfa, seeds@, seeds@.len() as int, self.seen()),
                closing(nfa, ah, lh, sd, self.seen(), self.stack@, done, None),
                pcs(out@) =~= nfa.kept(done),
            decreases self.open(),
        ))]
        while let Some(pc) = self.stack.pop() {
            pops += 1;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost o0 = out@; }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_closing_pop(nfa, ah, lh, sd, self.seen(), st, done);
                assert(self.stack@ =~= st.drop_last());
            }
            match self.nfa.insts.get(pc as usize) {
                Some(&Inst::Split(x, y)) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, Some(pc), x);
                    }
                    self.visit(x);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, Some(pc), y);
                    }
                    self.visit(y);
                }
                Some(_) => out.push(pc),
                None => return Err(Refusal::Invalid),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_closing_done(nfa, ah, lh, sd, self.seen(), self.stack@, done, pc);
                if !(nfa.insts@[pc as int] is Split) {
                    lemma_pcs_push(o0, pc);
                }
                done = done.insert(pc);
                st = self.stack@;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost o1 = out@; }
        out.sort_unstable();
        // Verus (P4): the instructions expanded are the closure
        // (`lemma_closing_end`), of which `out` held those other than
        // splits before the sort, and so after it, a permutation.
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_seeded(nfa, seeds@, self.seen());
            lemma_closing_end(nfa, ah, lh, sd, self.seen(), self.stack@, done);
            lemma_pcs_permuted(o1, out@);
            reveal(Closer::splits_ok);
        }
        self.spend(pops + out.len())
    }

    /// The closure of a state's instructions at a boundary between
    /// neighbours of kinds `before` and `after`, with the lookaround bits
    /// `bits`, through the assertions and lookarounds that hold there:
    /// whether it reaches `Match`, and the set instructions reached, into
    /// `sets` (all of them for a pass; for a search, which stops at
    /// `Match`, those found before it).
    // Verus (P3b): ends as `splits`; a lookaround's bit, below
    // `MAX_LOOK_BITS` by `Closer::wf`, shifts `bits` by less than its width.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).kept(old(self)),
            final(self).work >= old(self).work,
            r is Ok ==> final(self).wf(),
            final(sets)@.len() <= old(self).stamp@.len(),
            // (P4): whether the closure at the boundary holds `Match`, and
            // its set instructions (`Closer::boundary_ok`).
            r matches Ok(m) ==> old(self).boundary_ok(state@, before, after, bits, m, final(sets)@),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn boundary(
        &mut self,
        state: &[Pc],
        before: u8,
        after: u8,
        bits: usize,
        sets: &mut Vec<Pc>,
    ) -> Result<bool, Refusal> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost c0 = *self; }
        self.fresh();
        sets.clear();
        // Verus (P4): the closure in progress (`closing`), through the
        // assertions that hold between the two kinds and the lookarounds
        // whose bit is set. `done` are the instructions expanded, `st` the
        // stack at the loop's head.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost nfa = *self.nfa;
            let ghost ah = ahk(before, after);
            let ghost lh = c0.spec_lh(bits);
            let ghost sd = pcs(state@);
            let ghost mut done = ISet::<Pc>::empty();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_count_ne_le(self.stamp@, self.epoch);
            lemma_closing_start(nfa, ah, lh, sd);
            assert(self.stack@ =~= Seq::<Pc>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                self.wf(),
                self.kept(&c0),
                self.work == c0.work,
                self.open() <= self.stamp@.len(),
                sets@.len() == 0,
                it.seq() == state@.as_ref(),
                seeded(nfa, state@, it.index() as int, self.seen()),
                closing(nfa, ah, lh, sd, self.seen(), self.stack@, done, None),
        ))]
        for &pc in state {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pc == state@[it.index() as int]);
                lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, None, pc);
            }
            self.visit(pc);
        }
        let mut pops = 0usize;
        let mut matched = false;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost mut st = self.stack@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.kept(&c0),
                self.work == c0.work,
                pops + self.open() <= self.stamp@.len(),
                sets@.len() <= pops,
                st == self.stack@,
                seeded(nfa, state@, state@.len() as int, self.seen()),
                closing(nfa, ah, lh, sd, self.seen(), self.stack@, done, None),
                pcs(sets@) =~= nfa.sets_of(done),
                matched == nfa.matched(done),
            decreases self.open(),
        ))]
        while let Some(pc) = self.stack.pop() {
            pops += 1;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost o0 = sets@; }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_closing_pop(nfa, ah, lh, sd, self.seen(), st, done);
                assert(self.stack@ =~= st.drop_last());
            }
            match self.nfa.insts.get(pc as usize) {
                Some(&Inst::Split(x, y)) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, Some(pc), x);
                    }
                    self.visit(x);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, Some(pc), y);
                    }
                    self.visit(y);
                }
                Some(&Inst::Assert(a, next)) => {
                    if holds(a, before, after) {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, Some(pc), next);
                        }
                        self.visit(next);
                    }
                }
                Some(&Inst::Look { index, next }) => {
                    let bit = self.bit_of.get(index as usize).copied().unwrap_or(NO_BIT);
                    if bit == NO_BIT {
                        return Err(Refusal::Invalid);
                    }
                    if bits >> bit & 1 != 0 {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_closing_visit(nfa, ah, lh, sd, self.seen(), self.stack@, done, Some(pc), next);
                        }
                        self.visit(next);
                    }
                }
                Some(Inst::Set { .. }) => sets.push(pc),
                Some(Inst::Match) => {
                    if !self.go_on {
                        self.spend(pops)?;
                        // Verus (P4): the `Match` popped is an instruction
                        // of the closure.
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(nfa.is_match(pc));
                            reveal(Closer::boundary_ok);
                        }
                        return Ok(true);
                    }
                    matched = true;
                }
                None => return Err(Refusal::Invalid),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_closing_done(nfa, ah, lh, sd, self.seen(), self.stack@, done, pc);
                if nfa.insts@[pc as int] is Set {
                    lemma_pcs_push(o0, pc);
                }
                lemma_matched_insert(nfa, done, pc);
                done = done.insert(pc);
                st = self.stack@;
            }
        }
        self.spend(pops)?;
        // Verus (P4): the instructions expanded are the closure
        // (`lemma_closing_end`).
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_seeded(nfa, state@, self.seen());
            lemma_closing_end(nfa, ah, lh, sd, self.seen(), self.stack@, done);
            reveal(Closer::boundary_ok);
        }
        Ok(matched)
    }
}

// Verus only (P3b): what the closures keep, and the count of a sequence's
// entries other than a value (the instructions not stamped in an epoch,
// the minimisation's blocks given an id); erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Closer<'_> {
    /// A stamp per instruction, at most `isize::MAX` of them, the work
    /// within its limit, and every lookaround's bit below
    /// `MAX_LOOK_BITS`, or `NO_BIT`. (P4): and no stamp above the epoch
    /// (`stamps_le`), so that the next epoch is no instruction's stamp.
    spec fn wf(&self) -> bool {
        &&& stamps_le(self.stamp@, self.epoch)
        &&& self.stamp@.len() == self.nfa.insts@.len()
        &&& self.stamp@.len() <= isize::MAX
        &&& self.work <= self.cap
        &&& forall|i: int| 0 <= i < self.bit_of@.len()
            ==> #[trigger] self.bit_of@[i] == NO_BIT || self.bit_of@[i] < MAX_LOOK_BITS
    }

    /// What a closure leaves as it was: the NFA, the lookarounds' bits,
    /// the mode, the limit, and the number of stamps.
    spec fn kept(&self, before: &Self) -> bool {
        &&& self.nfa == before.nfa
        &&& self.bit_of == before.bit_of
        &&& self.go_on == before.go_on
        &&& self.cap == before.cap
        &&& self.stamp@.len() == before.stamp@.len()
    }

    /// The instructions not stamped in this epoch, plus the stack: what a
    /// closure may still pop.
    spec fn open(&self) -> nat {
        count_ne(self.stamp@, self.epoch) + self.stack@.len()
    }
}

/// The entries of `s` other than `v`.
spec fn count_ne<T>(s: Seq<T>, v: T) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_ne(s.drop_last(), v) + if s.last() == v { 0nat } else { 1nat }
    }
}

proof fn lemma_count_ne_le<T>(s: Seq<T>, v: T)
    ensures
        count_ne(s, v) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_ne_le(s.drop_last(), v);
    }
}

/// An entry equal to `v`: fewer than all are other.
proof fn lemma_count_ne_lt<T>(s: Seq<T>, v: T, i: int)
    requires
        0 <= i < s.len(),
        s[i] == v,
    ensures
        count_ne(s, v) < s.len(),
    decreases s.len(),
{
    lemma_count_ne_le(s.drop_last(), v);
    if i < s.len() - 1 {
        lemma_count_ne_lt(s.drop_last(), v, i);
    }
}

/// Writing `x` at `i`: one more other than `v` if `x` is and `s[i]` was
/// not, one fewer if the reverse.
proof fn lemma_count_ne_update<T>(s: Seq<T>, v: T, i: int, x: T)
    requires
        0 <= i < s.len(),
    ensures
        count_ne(s.update(i, x), v) + (if s[i] == v { 0nat } else { 1nat })
            == count_ne(s, v) + (if x == v { 0nat } else { 1nat }),
    decreases s.len(),
{
    let t = s.update(i, x);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().update(i, x));
        lemma_count_ne_update(s.drop_last(), v, i, x);
    }
}

/// None other than `v` while every entry is `v`.
proof fn lemma_count_ne_none<T>(s: Seq<T>, v: T)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == v,
    ensures
        count_ne(s, v) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_ne_none(s.drop_last(), v);
    }
}
} // verus!

// Verus only (P4): the closures against their specification
// (`Nfa::closure`, `lang.rs`); erased by plain rustc. A closure in progress
// is `closing`: the instructions stamped in the epoch (`Closer::seen`) are
// instructions of the specification's closure, each of them on the stack or
// expanded (`done`), and every step in place from an expanded one leads to
// one seen. Once the stack is empty the seen are closed under a step in
// place and hold the seeds, so they hold the closure, the least such set
// (`Nfa::lemma_closure_least`). `anchored`'s traversal is `anchoring`, in
// the same way, over the steps it follows (`follows`), among which is
// every step in place of a boundary where the anchor does not hold.
#[cfg(verus_keep_ghost)]
verus! {

/// No stamp is above the epoch: the next epoch is no instruction's stamp,
/// so a new closure starts with nothing visited. Opaque, so that the
/// construction, which only hands `Closer::wf` on, does not read it.
#[verifier::opaque]
spec fn stamps_le(stamp: Seq<u32>, epoch: u32) -> bool {
    forall|i: int| 0 <= i < stamp.len() ==> #[trigger] stamp[i] <= epoch
}

impl Closer<'_> {
    /// The instructions the closure in progress has visited: those stamped
    /// in this epoch.
    spec fn seen(&self) -> ISet<Pc> {
        ISet::new(|p: Pc| (p as int) < self.stamp@.len() && self.stamp@[p as int] == self.epoch)
    }
}

/// Whether the first `n` of `seeds` that are instructions are in `seen`.
spec fn seeded(nfa: Nfa, seeds: Seq<Pc>, n: int, seen: ISet<Pc>) -> bool {
    forall|k: int| 0 <= k < n && nfa.has(#[trigger] seeds[k]) ==> seen.contains(seeds[k])
}

/// A closure in progress, of `seeds` at a boundary where the assertions
/// `ah` and the lookarounds `lh` hold: every instruction of `seen` is in
/// the specification's closure, and is on the stack, expanded (`done`) or
/// the one being expanded (`at`); the stack and `done` hold only
/// instructions seen; and every step in place from an instruction of
/// `done` leads to one seen.
#[verifier::opaque]
pub(crate) open spec fn closing(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    seen: ISet<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    at: Option<Pc>,
) -> bool {
    let c = nfa.closure(ah, lh, seeds);
    &&& forall|p: Pc| #[trigger]
        seen.contains(p) ==> c.contains(p) && (done.contains(p) || stack.contains(p) || at == Some(p))
    &&& forall|p: Pc| #[trigger] done.contains(p) ==> seen.contains(p)
    &&& forall|i: int| 0 <= i < stack.len() ==> seen.contains(#[trigger] stack[i])
    &&& at matches Some(p) ==> seen.contains(p)
    &&& forall|p: Pc, q: Pc| done.contains(p) && #[trigger] nfa.eps(ah, lh, p, q) ==> seen.contains(q)
}

/// A closure starts with nothing seen.
proof fn lemma_closing_start(nfa: Nfa, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>)
    ensures
        closing(nfa, ah, lh, seeds, ISet::empty(), Seq::empty(), ISet::empty(), None),
{
    reveal(closing);
}

/// A visit (`Closer::visit`) of `q`, a seed or a step in place from the
/// instruction being expanded: if it is an instruction it joins the seen,
/// and the stack if it is new; one out of range is left out, as the
/// closure holds instructions only.
pub(crate) proof fn lemma_closing_visit(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    seen: ISet<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    at: Option<Pc>,
    q: Pc,
)
    requires
        closing(nfa, ah, lh, seeds, seen, stack, done, at),
        nfa.has(q) ==> seeds.contains(q) || (at matches Some(p) && nfa.eps(ah, lh, p, q)),
    ensures
        closing(
            nfa,
            ah,
            lh,
            seeds,
            if nfa.has(q) {
                seen.insert(q)
            } else {
                seen
            },
            if nfa.has(q) && !seen.contains(q) {
                stack.push(q)
            } else {
                stack
            },
            done,
            at,
        ),
{
    reveal(closing);
    if nfa.has(q) {
        if seeds.contains(q) {
            nfa.lemma_closure_seed(ah, lh, seeds, q);
        } else {
            nfa.lemma_closure_step(ah, lh, seeds, at->Some_0, q);
        }
        let seen2 = seen.insert(q);
        let stack2 = if !seen.contains(q) {
            stack.push(q)
        } else {
            stack
        };
        assert forall|p: Pc| #[trigger] seen2.contains(p) implies done.contains(p) || stack2.contains(p) || at
            == Some(p) by {
            if seen.contains(p) {
                if stack.contains(p) {
                    let i = choose|i: int| 0 <= i < stack.len() && stack[i] == p;
                    assert(stack2[i] == p);
                }
            } else {
                assert(stack2[stack.len() as int] == q);
            }
        }
    }
}

/// A pop: the instruction popped is the one being expanded, an
/// instruction of the closure.
pub(crate) proof fn lemma_closing_pop(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    seen: ISet<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
)
    requires
        closing(nfa, ah, lh, seeds, seen, stack, done, None),
        stack.len() > 0,
    ensures
        closing(nfa, ah, lh, seeds, seen, stack.drop_last(), done, Some(stack.last())),
        nfa.closure(ah, lh, seeds).contains(stack.last()),
        nfa.has(stack.last()),
{
    reveal(closing);
    let rest = stack.drop_last();
    assert(seen.contains(stack[stack.len() - 1]));
    assert forall|p: Pc| #[trigger] seen.contains(p) implies done.contains(p) || rest.contains(p) || Some(
        stack.last(),
    ) == Some(p) by {
        if stack.contains(p) {
            let i = choose|i: int| 0 <= i < stack.len() && stack[i] == p;
            if i < stack.len() - 1 {
                assert(rest[i] == p);
            }
        }
    }
}

/// The instruction being expanded is done once every step in place from
/// it leads to an instruction seen.
pub(crate) proof fn lemma_closing_done(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    seen: ISet<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
    pc: Pc,
)
    requires
        closing(nfa, ah, lh, seeds, seen, stack, done, Some(pc)),
        forall|q: Pc| #[trigger] nfa.eps(ah, lh, pc, q) ==> seen.contains(q),
    ensures
        closing(nfa, ah, lh, seeds, seen, stack, done.insert(pc), None),
{
    reveal(closing);
}

/// With the stack empty, and the seeds that are instructions seen, the
/// instructions seen, all of them expanded, are the closure: they are
/// within it, and they hold it, as they hold the seeds and are closed
/// under a step in place (`Nfa::lemma_closure_least`).
pub(crate) proof fn lemma_closing_end(
    nfa: Nfa,
    ah: ISet<Assertion>,
    lh: ISet<u32>,
    seeds: ISet<Pc>,
    seen: ISet<Pc>,
    stack: Seq<Pc>,
    done: ISet<Pc>,
)
    requires
        closing(nfa, ah, lh, seeds, seen, stack, done, None),
        stack.len() == 0,
        forall|p: Pc| seeds.contains(p) && nfa.has(p) ==> seen.contains(p),
    ensures
        done =~= nfa.closure(ah, lh, seeds),
{
    reveal(closing);
    assert forall|p: Pc, q: Pc| seen.contains(p) && #[trigger] nfa.eps(ah, lh, p, q) implies seen.contains(q) by {
        assert(done.contains(p));
    }
    nfa.lemma_closure_least(ah, lh, seeds, seen);
    assert forall|p: Pc| nfa.closure(ah, lh, seeds).contains(p) implies done.contains(p) by {
        assert(seen.contains(p));
    }
}

/// The seeds of a sequence that are instructions are seen, once each has
/// been visited.
proof fn lemma_seeded(nfa: Nfa, seeds: Seq<Pc>, seen: ISet<Pc>)
    requires
        seeded(nfa, seeds, seeds.len() as int, seen),
    ensures
        forall|p: Pc| pcs(seeds).contains(p) && nfa.has(p) ==> seen.contains(p),
{
    assert forall|p: Pc| pcs(seeds).contains(p) && nfa.has(p) implies seen.contains(p) by {
        let k = choose|k: int| 0 <= k < seeds.len() && seeds[k] == p;
        assert(nfa.has(seeds[k]));
    }
}

/// The instructions of a sequence with one more pushed.
pub(crate) proof fn lemma_pcs_push(s: Seq<Pc>, p: Pc)
    ensures
        pcs(s.push(p)) =~= pcs(s).insert(p),
{
    let t = s.push(p);
    assert forall|q: Pc| pcs(t).contains(q) <==> pcs(s).insert(p).contains(q) by {
        if s.contains(q) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == q;
            assert(t[i] == q);
        }
        if q == p {
            assert(t[s.len() as int] == p);
        }
        if t.contains(q) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == q;
            if i < s.len() {
                assert(s[i] == q);
            }
        }
    }
}

/// A set of instructions with one more holds `Match` if it did or if the
/// one more is `Match`.
proof fn lemma_matched_insert(nfa: Nfa, s: ISet<Pc>, p: Pc)
    ensures
        nfa.matched(s.insert(p)) == (nfa.matched(s) || nfa.is_match(p)),
{
    if nfa.matched(s) {
        let q = choose|q: Pc| s.contains(q) && #[trigger] nfa.is_match(q);
        assert(s.insert(p).contains(q));
    }
    if nfa.is_match(p) {
        assert(s.insert(p).contains(p));
    }
}

/// Two sequences that are permutations of each other, as a sort's input
/// and output are, hold the same instructions.
proof fn lemma_pcs_permuted(a: Seq<Pc>, b: Seq<Pc>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        pcs(a) =~= pcs(b),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert forall|x: Pc| a.contains(x) <==> b.contains(x) by {
        assert(a.contains(x) <==> a.to_multiset().count(x) > 0);
        assert(b.contains(x) <==> b.to_multiset().count(x) > 0);
    }
}

/// Whether `p` is marked in `anchored`'s table `seen`.
spec fn marked(seen: Seq<bool>, p: Pc) -> bool {
    (p as int) < seen.len() && seen[p as int]
}

/// The steps `anchored` follows from an instruction: either way of a
/// split, past an assertion other than the anchor, and past a lookaround.
/// They are the steps in place of every boundary where the anchor does not
/// hold, whatever else holds there, and more.
spec fn follows(nfa: Nfa, anchor: Assertion, p: Pc, q: Pc) -> bool {
    nfa.has(p) && match nfa.insts@[p as int] {
        Inst::Split(x, y) => q == x || q == y,
        Inst::Assert(a, next) => q == next && a != anchor,
        Inst::Look { index, next } => q == next,
        _ => false,
    }
}

/// `anchored`'s traversal in progress: a mark per instruction; the start
/// instruction is marked or on the stack; a marked instruction is neither
/// a set nor `Match`; and every step followed from a marked instruction
/// leads to one marked or on the stack.
#[verifier::opaque]
spec fn anchoring(nfa: Nfa, anchor: Assertion, seen: Seq<bool>, stack: Seq<Pc>) -> bool {
    &&& seen.len() == nfa.insts@.len()
    &&& marked(seen, nfa.start) || stack.contains(nfa.start)
    &&& forall|p: Pc| #[trigger]
        marked(seen, p) ==> !(nfa.insts@[p as int] is Set) && !(nfa.insts@[p as int] is Match)
    &&& forall|p: Pc, q: Pc|
        marked(seen, p) && #[trigger] follows(nfa, anchor, p, q) ==> marked(seen, q) || stack.contains(q)
}

/// The traversal starts with the start instruction on the stack and none
/// marked.
proof fn lemma_anchoring_start(nfa: Nfa, anchor: Assertion, seen: Seq<bool>, stack: Seq<Pc>)
    requires
        seen.len() == nfa.insts@.len(),
        forall|i: int| 0 <= i < seen.len() ==> !#[trigger] seen[i],
        stack =~= seq![nfa.start],
    ensures
        anchoring(nfa, anchor, seen, stack),
{
    reveal(anchoring);
    assert(stack[0] == nfa.start);
}

/// The stack `rest` with what `anchored` pushes as it expands the
/// instruction `pc`: where the steps it follows from `pc` lead.
spec fn pushed(nfa: Nfa, anchor: Assertion, pc: Pc, rest: Seq<Pc>) -> Seq<Pc> {
    match nfa.insts@[pc as int] {
        Inst::Split(x, y) => rest.push(x).push(y),
        Inst::Assert(a, next) => if a != anchor {
            rest.push(next)
        } else {
            rest
        },
        Inst::Look { index, next } => rest.push(next),
        _ => rest,
    }
}

/// One pop of `anchored`: an instruction marked already is dropped; one
/// that is not, and is neither a set nor `Match`, is marked, and the steps
/// followed from it pushed.
proof fn lemma_anchoring_step(nfa: Nfa, anchor: Assertion, seen: Seq<bool>, stack: Seq<Pc>)
    requires
        anchoring(nfa, anchor, seen, stack),
        stack.len() > 0,
        nfa.has(stack.last()),
    ensures
        ({
            let pc = stack.last();
            let rest = stack.drop_last();
            if seen[pc as int] {
                anchoring(nfa, anchor, seen, rest)
            } else {
                !(nfa.insts@[pc as int] is Set) && !(nfa.insts@[pc as int] is Match) ==> anchoring(
                    nfa,
                    anchor,
                    seen.update(pc as int, true),
                    pushed(nfa, anchor, pc, rest),
                )
            }
        }),
{
    reveal(anchoring);
    let pc = stack.last();
    let rest = stack.drop_last();
    // What was on the stack is the instruction popped or on the rest.
    assert forall|q: Pc| stack.contains(q) implies q == pc || rest.contains(q) by {
        let i = choose|i: int| 0 <= i < stack.len() && stack[i] == q;
        if i < stack.len() - 1 {
            assert(rest[i] == q);
        }
    }
    if !seen[pc as int] && !(nfa.insts@[pc as int] is Set) && !(nfa.insts@[pc as int] is Match) {
        let seen2 = seen.update(pc as int, true);
        let stack2 = pushed(nfa, anchor, pc, rest);
        // What is on the rest stays on the stack.
        assert forall|q: Pc| rest.contains(q) implies stack2.contains(q) by {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == q;
            assert(stack2[i] == q);
        }
        // The steps followed from the instruction popped are pushed.
        assert forall|q: Pc| #[trigger] follows(nfa, anchor, pc, q) implies stack2.contains(q) by {
            match nfa.insts@[pc as int] {
                Inst::Split(x, y) => {
                    assert(stack2[rest.len() as int] == x);
                    assert(stack2[rest.len() as int + 1] == y);
                },
                _ => {
                    assert(stack2[rest.len() as int] == q);
                },
            }
        }
        assert forall|p: Pc, q: Pc| marked(seen2, p) && #[trigger] follows(nfa, anchor, p, q) implies marked(seen2, q)
            || stack2.contains(q) by {
            if p != pc {
                assert(marked(seen, p));
            }
        }
        assert forall|p: Pc| #[trigger] marked(seen2, p) implies !(nfa.insts@[p as int] is Set) && !(nfa.insts@[p as int] is Match) by {
            if p != pc {
                assert(marked(seen, p));
            }
        }
    }
}

/// `anchored` read left to right, at its end: the marked instructions
/// hold the start instruction and are closed under a step in place of any
/// boundary where `^` does not hold, so they hold the closure of the start
/// instruction there (`Nfa::lemma_closure_least`), and none of them is a
/// set or `Match`.
proof fn lemma_anchoring_end(nfa: Nfa, seen: Seq<bool>, stack: Seq<Pc>)
    requires
        anchoring(nfa, Assertion::InputStart, seen, stack),
        stack.len() == 0,
    ensures
        nfa.start_anchored(),
{
    reveal(anchoring);
    let x = ISet::new(|p: Pc| marked(seen, p));
    assert forall|ah: ISet<Assertion>, lh: ISet<u32>, q: Pc|
        !ah.contains(Assertion::InputStart) && #[trigger] nfa.closure(ah, lh, iset![nfa.start]).contains(
            q,
        ) implies !(nfa.insts@[q as int] is Set) && !(nfa.insts@[q as int] is Match) by {
        assert forall|p: Pc, r: Pc| x.contains(p) && #[trigger] nfa.eps(ah, lh, p, r) implies x.contains(r) by {
            assert(follows(nfa, Assertion::InputStart, p, r));
        }
        nfa.lemma_closure_least(ah, lh, iset![nfa.start], x);
        assert(x.contains(q));
        assert(marked(seen, q));
    }
}

} // verus!

/// Whether every path from the NFA's start meets `^` (the input's start;
/// `$`, the input's end, for a DFA reading right to left) before it
/// consumes a code point or reaches `Match`: then a match can start only
/// at the first boundary read, and the search needs no `Σ*` prefix.
/// Lookarounds are zero-width, and are passed through.
// Verus (P3b): ends because an instruction is expanded once, when first
// marked seen, and pushes at most two: twice the instructions not yet seen,
// plus the stack, decreases at every pop.
// (P4): read left to right, it says yes only of an NFA anchored at the
// input's start (`Nfa::start_anchored`, `lang.rs`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r && !reverse ==> nfa.start_anchored(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn anchored(nfa: &Nfa, reverse: bool) -> bool {
    // Verus (P4): the anchor, for the proof; the code tells it by its
    // variant (below).
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost anchor = if reverse { Assertion::InputEnd } else { Assertion::InputStart };
    }
    let mut seen = vec![false; nfa.insts.len()];
    let mut stack = vec![nfa.start];
    // Verus (P4): the traversal in progress (`anchoring`); `st` is the
    // stack at the loop's head.
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut st = stack@; }
    #[cfg(verus_keep_ghost)]
    proof! { lemma_anchoring_start(*nfa, anchor, seen@, stack@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            st == stack@,
            seen@.len() == nfa.insts@.len(),
            anchoring(*nfa, anchor, seen@, stack@),
        decreases 2 * count_ne(seen@, true) + stack@.len(),
    ))]
    while let Some(pc) = stack.pop() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost s0 = seen@; }
        let Some(s) = seen.get_mut(pc as usize) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_anchoring_step(*nfa, anchor, s0, st);
            assert(stack@ =~= st.drop_last());
        }
        if *s {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(seen@ =~= s0);
                st = stack@;
            }
            continue;
        }
        *s = true;
        #[cfg(verus_keep_ghost)]
        proof! { lemma_count_ne_update(s0, true, pc as int, true); }
        match nfa.insts.get(pc as usize) {
            Some(&Inst::Split(x, y)) => {
                stack.push(x);
                stack.push(y);
            }
            Some(&Inst::Assert(a, next)) => {
                // Verus (P4): the anchor told by its variant, where it was
                // `a != anchor`, with `anchor` the assertion chosen before
                // the loop (`InputEnd` if `reverse`, else `InputStart`):
                // this Verus gives the derived `PartialEq` of `Assertion`
                // no specification, so the proof could not tell which
                // assertions the traversal passes.
                let is_anchor = if reverse {
                    matches!(a, Assertion::InputEnd)
                } else {
                    matches!(a, Assertion::InputStart)
                };
                if !is_anchor {
                    stack.push(next);
                }
            }
            Some(&Inst::Look { next, .. }) => stack.push(next),
            Some(Inst::Set { .. } | Inst::Match) | None => return false,
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seen@ =~= s0.update(pc as int, true));
            st = stack@;
        }
    }
    // Verus (P4): read left to right, the marked instructions hold the
    // closure of the start instruction at every boundary where `^` does
    // not hold, and none is a set or `Match` (`lemma_anchoring_end`).
    #[cfg(verus_keep_ghost)]
    proof! {
        if !reverse {
            lemma_anchoring_end(*nfa, seen@, stack@);
        }
    }
    true
}

/// Subset construction within the budget, its work (the alphabet's and the
/// construction's) also within `work`, from which the work spent is taken,
/// whether the construction succeeds or not.
// Verus (P3b): the tables it returns are within the budget (`Raw::within`:
// at most `max_dfa_states` states and the ids' limit, at most
// `max_dfa_bytes` bytes as `Dfa::bytes` counts them, 1 to `MAX_CLASSES`
// classes, at most `MAX_LOOK_BITS` lookaround bits), and the work it
// takes from `work` is within one DFA's limits.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(work).alphabet <= old(work).alphabet,
        final(work).construction <= old(work).construction,
        r matches Ok(raw) ==> {
            &&& raw.within(*opts, mode)
            &&& old(work).alphabet - final(work).alphabet <= ALPHABET_WORK
            &&& old(work).construction - final(work).construction
                <= opts.max_dfa_states * WORK_PER_STATE
        },
        // (P4): the construction against its NFA, for a search read left
        // to right of an NFA that passed its validator and reads no
        // lookaround (`Raw::decides`): the alphabet models the NFA's sets
        // (`Classes::models`), the tables are the subset construction's
        // (`Abs::tables`), and such tables decide the NFA's search
        // (`lemma_tables_decide`).
        r matches Ok(raw) ==> (!mode.reverse && !mode.pass && !mode.anchored && nfa.wf()
            && nfa.no_looks() ==> raw.decides(*nfa)),
))]
#[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn construct(nfa: &Nfa, opts: &Options, mode: Mode, work: &mut Work) -> Result<Raw, Refusal> {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::trusted::axiom_insts_len(&nfa.insts);
        lemma_consts();
    }
    // The lookarounds the NFA reads, in the order of their bits.
    // Verus (P3b): a loop, where it was `iter().filter_map(..).collect()`,
    // which this Verus's vstd does not specify.
    // (P4): an NFA that reads no lookaround gives none.
    let mut looks: Vec<u32> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == nfa.insts@.as_ref(),
            nfa.no_looks() ==> looks@.len() == 0,
    ))]
    for inst in nfa.insts.iter() {
        if let Inst::Look { index, .. } = *inst {
            looks.push(index);
        }
    }
    looks.sort_unstable();
    looks.dedup();
    if looks.len() > MAX_LOOK_BITS {
        return Err(Refusal::Lookarounds);
    }
    let mut bit_of = vec![NO_BIT; nfa.looks as usize];
    // Verus (P3b): the index counted by hand, where it was `enumerate`
    // (here and for the instructions below), which this Verus's vstd does
    // not specify.
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            j == it.index(),
            it.seq().len() == looks@.len(),
            looks@.len() <= MAX_LOOK_BITS,
            forall|i: int| 0 <= i < bit_of@.len()
                ==> #[trigger] bit_of@[i] == NO_BIT || bit_of@[i] < j,
    ))]
    for &index in looks.iter() {
        let slot = bit_of.get_mut(index as usize).ok_or(Refusal::Invalid)?;
        *slot = u8::try_from(j).map_err(|_| Refusal::Invalid)?;
        j += 1;
    }
    // What the assertions need, and the distinct sets, each instruction's
    // index among them.
    let mut needs = Needs::default();
    let mut set_ids: BTreeMap<&[(u32, u32)], u32> = BTreeMap::new();
    let mut sets: Vec<&[(u32, u32)]> = Vec::new();
    let mut set_of: Vec<u32> = vec![u32::MAX; nfa.insts.len()];
    // (P4): after `pc` instructions, each set instruction's entry of
    // `set_of` is the index in `sets` of its intervals, the needs cover
    // each assertion, each key of `set_ids` is the set at its index, and
    // every set gathered is in order (`gathered`).
    let mut pc = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            pc == it.index(),
            it.seq() == nfa.insts@.as_ref(),
            set_of@.len() == nfa.insts@.len(),
            gathered(*nfa, pc as int, set_of@, sets@, set_ids@, needs),
    ))]
    for inst in nfa.insts.iter() {
        match *inst {
            Inst::Assert(a, _) => match a {
                Assertion::InputStart => needs.start = true,
                Assertion::InputEnd => {}
                Assertion::LineStart => {
                    needs.start = true;
                    needs.line_before = true;
                }
                Assertion::LineEnd => needs.line_after = true,
                Assertion::WordBoundary | Assertion::NotWordBoundary => needs.word = true,
                Assertion::WordBoundaryIgnoreCase | Assertion::NotWordBoundaryIgnoreCase => {
                    needs.word_i = true;
                }
            },
            Inst::Set { first, len, .. } => {
                let s = nfa.set(first, len);
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::trusted::axiom_slice_key_ordering();
                    crate::trusted::axiom_intervals_ord();
                    crate::trusted::axiom_slice_key_lookup(set_ids@, s);
                    // (Every set is in order, by index: `Nfa::wf`.)
                    if nfa.wf() {
                        assert(nfa.set_ordered(pc as int));
                        assert(ordered(nfa.spec_set(first, len)));
                    }
                }
                let id = match set_ids.get(s) {
                    Some(&id) => id,
                    None => {
                        let id = u32::try_from(sets.len()).map_err(|_| Refusal::Invalid)?;
                        set_ids.insert(s, id);
                        sets.push(s);
                        id
                    }
                };
                if let Some(slot) = set_of.get_mut(pc) {
                    *slot = id;
                }
            }
            Inst::Split(..) | Inst::Match | Inst::Look { .. } => {}
        }
        pc += 1;
    }
    // The alphabet: the pattern's sets, then what the assertions read,
    // within one alphabet's limit and the work left, from which the work
    // spent is taken.
    #[cfg(verus_keep_ghost)]
    proof! {
        if nfa.wf() {
            lemma_gathered(*nfa, set_of@, sets@, set_ids@, needs);
        }
    }
    let mut refiner = Refiner::new(ALPHABET_WORK.min(work.alphabet));
    // Verus (P3b): a method, where it was a closure called in place,
    // which captured the refiner mutably (not supported by this Verus).
    let refined = refiner.refine_all(&sets, needs);
    work.alphabet = work.alphabet.saturating_sub(refiner.work);
    refined?;
    let classes = refiner.finish(&sets)?;
    let mut closer = Closer {
        nfa,
        stamp: vec![0; nfa.insts.len()],
        epoch: 0,
        stack: Vec::new(),
        work: 0,
        cap: 0,
        bit_of,
        go_on: mode.pass,
    };
    // Verus (P4): no stamp, each 0, is above the first epoch, 0
    // (`Closer::wf`).
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(stamps_le(closer.stamp@, closer.epoch)) by {
            reveal(stamps_le);
        }
    }
    // Verus (P3b): the lookarounds' count passed, where `subsets` counted
    // them again from `bit_of` by `filter(..).count()`, which this
    // Verus's vstd does not specify; it is that count, as the indices are
    // distinct, each given its bit above.
    let raw = subsets(
        &mut closer,
        &classes,
        &set_of,
        needs,
        opts,
        mode,
        work.construction,
        looks.len(),
    );
    work.construction = work.construction.saturating_sub(closer.work);
    let (table, eoi, start, stride) = raw?;
    // Verus (P4): the tables decide the NFA's search on every string.
    #[cfg(verus_keep_ghost)]
    proof! {
        if !mode.reverse && !mode.pass && !mode.anchored && nfa.wf() && nfa.no_looks() {
            reveal(subsets_ok);
            let (sem, unanchored) = choose|sem: Seq<(u8, ISet<Pc>)>, unanchored: bool|
                (unanchored || nfa.start_anchored()) && #[trigger] abs_of(
                    *nfa,
                    set_of@,
                    classes,
                    needs,
                    unanchored,
                ).tables(table@, eoi@, start, sem);
            let abs = abs_of(*nfa, set_of@, classes, needs, unanchored);
            lemma_tables_closed(abs, table@, eoi@, start, sem);
            assert forall|text: Seq<char>|
                table_run(
                    table@,
                    eoi@,
                    stride as int,
                    start,
                    #[trigger] classes.alphabet.spec_classes(text),
                    0,
                ) == nfa.matches(text, no_rows()) by {
                lemma_tables_decide(
                    *nfa,
                    set_of@,
                    classes,
                    views(sets@),
                    needs,
                    unanchored,
                    table@,
                    eoi@,
                    start,
                    sem,
                    text,
                );
            }
        }
    }
    Ok(Raw {
        alphabet: classes.alphabet,
        stride,
        table,
        eoi,
        start,
        bits: looks.len(),
        looks,
    })
}

impl Refiner {
    /// The alphabet's refinements: the pattern's sets, then what the
    /// assertions read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).work >= old(self).work,
            final(self).cap == old(self).cap,
            r is Ok ==> final(self).wf(),
            // (P4): from a new refiner and sets as the validator checks
            // them, the partition is refined by all of them and by what
            // the needs' assertions read.
            r is Ok && old(self).is_new() && all_ordered(views(sets@)) ==> final(self).done(
                views(sets@),
                needs,
            ),
    ))]
    fn refine_all(&mut self, sets: &[&[(u32, u32)]], needs: Needs) -> Result<(), Refusal> {
        // Verus (P4): whether the refinements are those the proof speaks
        // of; each one keeps the partition uniform for the sets before it
        // (`lemma_refines_keeps`) and makes it uniform for its own.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ok = self.is_new() && all_ordered(views(sets@));
            let ghost all = views(sets@);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_fixed_sets();
            if ok {
                lemma_new_parted(*self);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                self.wf(),
                self.work >= old(self).work,
                self.cap == old(self).cap,
                it.seq().len() == sets@.len(),
                forall|q: int| 0 <= q < it.seq().len() ==> *(#[trigger] it.seq()[q]) == sets@[q],
                all == views(sets@),
                ok ==> all_ordered(all),
                ok ==> self.parts(),
                ok ==> forall|q: int| 0 <= q < it.index() ==> uniform(self.cuts@, self.cls@, #[trigger] all[q]),
        ))]
        for s in sets {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost cuts1 = self.cuts@;
                let ghost cls1 = self.cls@;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(all[it.index() as int] == s@);
                if ok {
                    assert(ordered(all[it.index() as int]));
                }
            }
            self.refine(s)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_refines_keeps_all(self.cuts@, self.cls@, cuts1, cls1, all, it.index() as int);
                }
            }
        }
        if needs.word || needs.word_i {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost cuts1 = self.cuts@;
                let ghost cls1 = self.cls@;
            }
            self.refine(set::WORD)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_refines_keeps_all(self.cuts@, self.cls@, cuts1, cls1, all, all.len() as int);
                }
            }
        }
        if needs.word_i {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost cuts1 = self.cuts@;
                let ghost cls1 = self.cls@;
            }
            self.refine(set::WORD_IGNORE_CASE)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_refines_keeps_all(self.cuts@, self.cls@, cuts1, cls1, all, all.len() as int);
                    lemma_refines_keeps(self.cuts@, self.cls@, cuts1, cls1, set::spec_word());
                }
            }
        }
        if needs.line_before || needs.line_after {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost cuts1 = self.cuts@;
                let ghost cls1 = self.cls@;
            }
            self.refine(set::LINE_TERMINATOR)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_refines_keeps_all(self.cuts@, self.cls@, cuts1, cls1, all, all.len() as int);
                    if needs.word || needs.word_i {
                        lemma_refines_keeps(self.cuts@, self.cls@, cuts1, cls1, set::spec_word());
                    }
                    if needs.word_i {
                        lemma_refines_keeps(self.cuts@, self.cls@, cuts1, cls1, set::spec_word_ignore_case());
                    }
                }
            }
        }
        Ok(())
    }
}

/// The tables of [`construct`]: the transitions, the end-of-input
/// verdicts, the start state and the stride.
type Tables = (Vec<u16>, Vec<bool>, u16, usize);

/// The budget of a subset construction, as [`Budget::intern`] reads it:
/// the mode, the states fixed (dead, and accept for a search) and
/// allowed, and what the tables' bytes are counted from.
// Verus (P3b): a struct with methods, where these were captured by the
// closures `intern` and `bytes_for` in `subsets`: `intern` captured the
// map of ids mutably, which this Verus does not support, and both need a
// specification, which a closure bound by `let` cannot carry (an
// attribute there is unstable Rust).
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Budget {
    pass: bool,
    fixed: usize,
    max_states: usize,
    max_bytes: usize,
    stride: usize,
    width: usize,
    fixed_bytes: usize,
}

impl Budget {
    /// The bytes of the tables of `states` states, with the alphabet's
    /// tables and the lookarounds' indices, as [`Dfa::bytes`] counts them;
    /// `None` past `usize::MAX`.
    // Verus (P3b): the closures' types written out, where they were
    // `|t| ..`, for their postconditions.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(b) ==> b == self.bytes_of(states as int),
    ))]
    fn bytes_for(&self, states: usize) -> Option<usize> {
        states
            .checked_mul(self.stride)
            .and_then(
                #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == t.checked_mul(2)))]
                |t: usize| -> Option<usize> { t.checked_mul(2) },
            )
            .and_then(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    ensures r matches Some(x) ==> x == t + states * self.width
                ))]
                |t: usize| -> Option<usize> { t.checked_add(states.checked_mul(self.width)?) },
            )
            .and_then(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    ensures r == t.checked_add(self.fixed_bytes)
                ))]
                |t: usize| -> Option<usize> { t.checked_add(self.fixed_bytes) },
            )
    }

    /// A state by its kind and its instructions: for a search, accept if
    /// `Match` (the instruction `match_pc`) is among them (it holds at
    /// every next neighbour); dead if none is left; else the state of that
    /// content, made if new and within the budget.
    // Verus (P3b): a method, where it was a closure in `subsets` (see
    // `Budget`). A state is made only below the budget's states and
    // bytes, so the states made stay within both.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(closer).wf(),
            state@.len() <= old(closer).stamp@.len(),
            old(found)@.len() + self.fixed <= self.max_states,
            self.bytes_of(old(found)@.len() + self.fixed) <= self.max_bytes,
        ensures
            final(closer).kept(old(closer)),
            final(closer).work >= old(closer).work,
            final(closer).stamp == old(closer).stamp,
            r is Ok ==> final(closer).wf(),
            final(found)@.len() >= old(found)@.len(),
            final(found)@.len() + self.fixed <= self.max_states,
            self.bytes_of(final(found)@.len() + self.fixed) <= self.max_bytes,
            // (P4): for a search, the state returned is the one of that
            // kind and those instructions (`interned`): accept if they
            // hold `match_pc`, dead if there is none, else a state found,
            // of that content; the states found only grow, and the map
            // stays that of their ids (`ids_ok`).
            r matches Ok(t) ==> (!self.pass && self.fixed == 2 && ids_ok(old(ids)@, old(found)@)
                ==> {
                &&& ids_ok(final(ids)@, final(found)@)
                &&& grown(old(found)@, final(found)@)
                &&& interned(t, kept, state@, final(found)@, match_pc)
            }),
    ))]
    fn intern(
        &self,
        kept: u8,
        state: &[Pc],
        found: &mut Vec<(u8, Vec<Pc>)>,
        ids: &mut BTreeMap<(u8, Vec<Pc>), u16>,
        closer: &mut Closer<'_>,
        match_pc: Option<usize>,
    ) -> Result<u16, Refusal> {
        #[cfg(verus_keep_ghost)]
        proof! { reveal(interned); }
        // Verus (P4): the closure's types written out, where it was
        // `|&pc| ..`, for its postcondition.
        if !self.pass
            && state.iter().any(
                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                    ensures r == (Some(*pc as usize) == match_pc)
                ))]
                |pc: &Pc| -> bool { Some(*pc as usize) == match_pc },
            )
        {
            return Ok(ACCEPT);
        }
        if state.is_empty() {
            return Ok(DEAD);
        }
        let key = (kept, state.to_vec());
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_key_ordering();
            lemma_state_keys();
            reveal(ids_ok);
            reveal(interned);
            assert(key.1@ =~= state@);
        }
        if let Some(&id) = ids.get(&key) {
            return Ok(id);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost found0 = found@;
            let ghost ids0 = ids@;
        }
        let count = found.len() + self.fixed;
        if count >= self.max_states {
            return Err(Refusal::States);
        }
        if self.bytes_for(count + 1).is_none_or(
            #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (b > self.max_bytes)))]
            |b: usize| -> bool { b > self.max_bytes },
        ) {
            return Err(Refusal::Bytes);
        }
        // Stored twice: in the list and as the map's key.
        closer.spend(2 * state.len())?;
        let id = u16::try_from(count).map_err(|_| Refusal::States)?;
        // Verus (P3b): the key's fields cloned, where it was `key.clone()`:
        // this Verus does not support the built-in `Clone` of a tuple.
        found.push((key.0, key.1.clone()));
        ids.insert(key, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            if !self.pass && self.fixed == 2 && ids_ok(ids0, found0) {
                reveal(interned);
                assert(found@[id - 2].1@ =~= state@);
                lemma_ids_insert(ids0, found0, key, id, found@);
            }
        }
        Ok(id)
    }
}

/// The states of subset construction, from the alphabet, within the
/// budget of `opts` and the work `work`.
// Verus (P3b): the states are made by `Budget::intern`, within the budget; each
// state's row is `stride` symbols and its verdicts `width`, so the tables
// are as many rows as states. The loop over the states ends because each
// takes the next state found, and at most `max_states` are.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(closer).wf(),
        old(closer).work == 0,
        bits <= MAX_LOOK_BITS,
        1 <= classes.alphabet.n_classes() <= MAX_CLASSES,
        classes.kind@.len() == classes.alphabet.n_classes(),
        classes.alphabet.starts@.len() <= ALPHABET_WORK + 1,
    ensures
        r matches Ok(t) ==> {
            &&& final(closer).work <= final(closer).cap
            &&& final(closer).cap <= work
            &&& final(closer).cap <= opts.max_dfa_states * WORK_PER_STATE
            &&& within(t.0@.len(), t.1@.len(), t.3, bits, classes.alphabet, *opts, mode)
        },
        // (P4): for a search read left to right of an NFA that passed its
        // validator and reads no lookaround, the tables are the subset
        // construction's (`subsets_ok`, `Abs::tables`).
        r matches Ok(t) ==> (bits == 0 && !mode.reverse && !mode.pass && !mode.anchored
            && !old(closer).go_on && old(closer).nfa.wf() && old(closer).nfa.no_looks() ==> {
            &&& t.3 == classes.alphabet.n_classes()
            &&& subsets_ok(*old(closer).nfa, set_of@, *classes, needs, t.0@, t.1@, t.2)
        }),
))]
// Verus (P3b): proven in a solver of its own, as the merged crate's other
// facts slowed it past the default resource limit.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[allow(clippy::too_many_arguments)] // `bits`, for the verifier
#[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn subsets(
    closer: &mut Closer<'_>,
    classes: &Classes,
    set_of: &[u32],
    needs: Needs,
    opts: &Options,
    mode: Mode,
    work: u64,
    bits: usize,
) -> Result<Tables, Refusal> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_consts();
        lemma_width_le(bits);
    }
    // (P4): the hypothesis of the claim: a search read left to right, of
    // an NFA that passed its validator and reads no lookaround.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost h = bits == 0 && !mode.reverse && !mode.pass && !mode.anchored && !closer.go_on
            && closer.nfa.wf() && closer.nfa.no_looks();
    }
    let nfa = closer.nfa;
    let Classes {
        alphabet,
        kind,
        holds: set_classes,
    } = classes;
    let reverse = mode.reverse;
    let width = 1usize << bits;
    let stride = alphabet.len().checked_mul(width).ok_or(Refusal::Bytes)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bits == 0 ==> (1usize << bits) == 1) by (bit_vector);
        assert(width == 1 ==> stride == alphabet.n_classes()) by (nonlinear_arith)
            requires
                stride == alphabet.n_classes() * width;
    }
    // Each class's kind as the boundary's neighbour on the side read next
    // (after it when reading left to right, before it when reading right
    // to left), and as the neighbour kept in the next state (the other
    // side); the kind kept in the first state, and the kind at the last
    // boundary read, on the side read next.
    // Verus (P3b): a loop, where it was `kind.iter().map(..).unzip()`,
    // which this Verus's vstd does not specify.
    let mut input_kind: Vec<u8> = Vec::with_capacity(kind.len());
    let mut kept_kind: Vec<u8> = Vec::with_capacity(kind.len());
    // (P4): read left to right, each class's kinds are as the needs
    // project its kind: after the boundary, and before the next.
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == kind@.as_ref(),
            input_kind@.len() == it.index(),
            kept_kind@.len() == it.index(),
            !reverse ==> forall|j: int|
                0 <= j < it.index() ==> #[trigger] input_kind@[j] == needs.spec_after(kind@[j]),
            !reverse ==> forall|j: int|
                0 <= j < it.index() ==> #[trigger] kept_kind@[j] == needs.spec_before(kind@[j]),
    ))]
    for &k in kind.iter() {
        let (i, o) = if reverse {
            (needs.before(k), needs.after(k))
        } else {
            (needs.after(k), needs.before(k))
        };
        input_kind.push(i);
        kept_kind.push(o);
    }
    let (first_kind, end_kind) = if reverse {
        (K_END, needs.before(K_START))
    } else {
        (needs.before(K_START), K_END)
    };
    // The boundary's (before, after) from the kind kept and the kind read.
    // Verus (P4): the closure's result type written out, and the closure
    // made the tail of a block, where it was bound as it is written, for
    // its postcondition.
    let roles = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures r == (if reverse { (read, kept) } else { (kept, read) })
        ))]
        |kept: u8, read: u8| -> (u8, u8) {
            if reverse {
                (read, kept)
            } else {
                (kept, read)
            }
        }
    };
    let mut groups: Vec<u8> = input_kind.clone();
    groups.sort_unstable();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sorted = groups@; }
    groups.dedup();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(groups@.len() * width <= MAX_CLASSES * 64) by (nonlinear_arith)
            requires
                groups@.len() <= MAX_CLASSES,
                width <= 64;
        // (P4): every kind read is among the groups.
        lemma_same_u8(input_kind@, sorted, groups@);
    }
    // Verus (P3b): loops, where it was
    // `input_kind.iter().map(|k| groups.iter().position(..).unwrap_or(0))
    // .collect()`, which this Verus's vstd does not specify: the first
    // group equal to the kind, or 0.
    // (P4): each class's group is its kind's: the search finds it, as
    // every kind read is among the groups.
    let mut group_of: Vec<usize> = Vec::with_capacity(input_kind.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == input_kind@.as_ref(),
            group_of@.len() == it.index(),
            forall|i: int| 0 <= i < group_of@.len() ==> #[trigger] group_of@[i] <= groups@.len(),
            forall|i: int|
                0 <= i < group_of@.len() ==> (#[trigger] group_of@[i] as int) < groups@.len()
                    && groups@[group_of@[i] as int] == input_kind@[i],
    ))]
    for k in input_kind.iter() {
        let mut p = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                p <= groups@.len(),
                forall|j: int| 0 <= j < p ==> #[trigger] groups@[j] != *k,
            decreases groups@.len() - p,
        ))]
        while p < groups.len() && groups[p] != *k {
            p += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(groups@.contains(input_kind@[group_of@.len() as int]));
        }
        group_of.push(if p < groups.len() { p } else { 0 });
    }

    // The budget. A pass's states are numbered below OUT; a search has the
    // accept state besides the dead one.
    let fixed: usize = if mode.pass { 1 } else { 2 };
    let id_cap = if mode.pass {
        MAX_PASS_STATE_IDS
    } else {
        MAX_STATE_IDS
    };
    let max_states = usize::try_from(opts.max_dfa_states)
        .unwrap_or(usize::MAX)
        .min(id_cap);
    let max_bytes = usize::try_from(opts.max_dfa_bytes).unwrap_or(usize::MAX);
    // The alphabet's tables and the lookarounds' indices, as
    // [`Dfa::bytes`] counts them.
    let fixed_bytes = alphabet.bytes().saturating_add(bits.saturating_mul(4));
    let budget = Budget {
        pass: mode.pass,
        fixed,
        max_states,
        max_bytes,
        stride,
        width,
        fixed_bytes,
    };
    if max_states < fixed {
        return Err(Refusal::States);
    }
    if budget.bytes_for(fixed).is_none_or(
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (b > max_bytes)))]
        |b: usize| -> bool { b > max_bytes },
    ) {
        return Err(Refusal::Bytes);
    }
    closer.cap = (max_states as u64).saturating_mul(WORK_PER_STATE).min(work);
    // Every state also holds the start closure, unless only the first
    // boundary read can begin a match.
    let start_seed = [nfa.start];
    let extra: &[Pc] = if mode.anchored || anchored(nfa, reverse) {
        &[]
    } else {
        &start_seed
    };
    // (P4): the specification of the tables (`abs_of`), with the start
    // instruction in every state unless the NFA is anchored at the
    // input's start.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost unanchored = extra@.len() != 0;
        let ghost abs = abs_of(*nfa, set_of@, *classes, needs, unanchored);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if h {
            assert(unanchored || nfa.start_anchored());
            if unanchored {
                lemma_pcs_one(extra@, nfa.start);
            }
            assert(abs.extra =~= pcs(extra@));
            assert(abs.kept_kind =~= kept_kind@);
            assert(abs.input_kind =~= input_kind@);
        }
    }
    // Verus (P3b): a loop from the last instruction, where it was
    // `rposition(|i| *i == Inst::Match)`, which this Verus's vstd does not
    // specify.
    // Verus (P4): the type written out, where it was inferred: the
    // loop's invariant reads it before rustc infers it. The loop is
    // proven on its own, for an invariant that holds until it breaks:
    // no instruction after `i` is `Match`.
    let mut match_pc: Option<usize> = None;
    let mut i = nfa.insts.len();
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= nfa.insts@.len(),
        invariant_except_break
            match_pc is None,
            forall|j: int| i <= j < nfa.insts@.len() ==> !(#[trigger] nfa.insts@[j] is Match),
        ensures
            match_scanned(*nfa, match_pc),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        if matches!(nfa.insts[i], Inst::Match) {
            match_pc = Some(i);
            break;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if h {
            lemma_match_pc(*nfa, match_pc);
        }
    }

    // Verus (P3b): `resize`, where it was `extend(repeat_n(..))`, which
    // this Verus's vstd does not specify.
    let mut table: Vec<u16> = vec![DEAD; stride];
    let mut eoi: Vec<bool> = vec![false; width];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost dead_row = table@;
        let ghost dead_eoi = eoi@;
    }
    if !mode.pass {
        table.resize(2 * stride, ACCEPT);
        eoi.resize(2 * width, true);
    }
    // (P4): the dead state's row and verdict, then the accepting state's.
    #[cfg(verus_keep_ghost)]
    proof! {
        if h {
            assert forall|c: int| 0 <= c < stride implies #[trigger] table@[c] == 0 by {
                assert(table@[c] == dead_row[c]);
            }
            assert(eoi@[0] == dead_eoi[0]);
        }
    }
    // The states found, by id from `fixed`, and their ids by content.
    let mut found: Vec<(u8, Vec<Pc>)> = Vec::new();
    let mut ids: BTreeMap<(u8, Vec<Pc>), u16> = BTreeMap::new();

    let mut state: Vec<Pc> = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost c_start = *closer; }
    closer.splits(&[nfa.start], &mut state)?;
    #[cfg(verus_keep_ghost)]
    proof! { lemma_ids_none(found@); }
    let start = budget.intern(first_kind, &state, &mut found, &mut ids, closer, match_pc)?;
    // (P4): the start state is the first state's, and the tables so far
    // are the construction's.
    #[cfg(verus_keep_ghost)]
    proof! {
        if h {
            assert forall|seeds: Seq<Pc>|
                seeds.len() == 1 && seeds[0] == nfa.start && #[trigger] c_start.splits_ok(
                    seeds,
                    state@,
                ) implies abs.target(start, abs.first_kind, abs.first(), sem_of(found@)) by {
                lemma_start(abs, c_start, seeds, state@, start, found@, match_pc);
            }
            lemma_tabled_init(abs, table@, eoi@, start, sem_of(found@));
        }
    }

    // Scratch reused across states: the boundary's closure for each kind
    // read and each pattern of bits, by `group · width + bits`.
    let mut closures: Vec<(bool, Vec<Pc>)> = vec![(false, Vec::new()); groups.len() * width];
    let mut end_sets: Vec<Pc> = Vec::new();
    let mut moved: Vec<Pc> = Vec::new();
    let mut seeds: Vec<Pc> = Vec::new();
    let mut next = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table@.len() == (fixed + next) * stride && eoi@.len() == (fixed + next) * width)
            by (nonlinear_arith)
            requires
                next == 0,
                fixed == 1 ==> table@.len() == stride && eoi@.len() == width,
                fixed == 2 ==> table@.len() == 2 * stride && eoi@.len() == 2 * width,
                fixed == 1 || fixed == 2;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost c0 = *closer; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if h {
            assert(linked(
                abs,
                *nfa,
                set_of@,
                set_classes@,
                kept_kind@,
                groups@,
                group_of@,
                extra@,
                match_pc,
                end_kind,
                alphabet.n_classes() as int,
            ));
            assert(tabled(abs, table@, eoi@, start, sem_of(found@), 0, 0, 0));
            assert(ids_ok(ids@, found@));
        }
    }
    // Verus (P4): this loop is proven on its own, from its invariants
    // alone, so that its body's proof is not charged with the facts of
    // what comes before it. (P4): the tables are the construction's up to
    // the state `next` (`tabled`), and the map of ids is that of the
    // states found (`ids_ok`).
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            closer.wf(),
            closer.kept(&c0),
            next <= found@.len(),
            found@.len() + fixed <= max_states,
            budget.bytes_of(found@.len() + fixed) <= max_bytes,
            table@.len() == (fixed + next) * stride,
            eoi@.len() == (fixed + next) * width,
            closures@.len() == groups@.len() * width,
            budget.fixed == fixed,
            budget.max_states == max_states,
            budget.max_bytes == max_bytes,
            budget.pass == mode.pass,
            1 <= width <= 64,
            stride == alphabet.n_classes() * width,
            groups@.len() * width <= MAX_CLASSES * 64,
            groups@.len() <= MAX_CLASSES,
            forall|i: int| 0 <= i < group_of@.len() ==> #[trigger] group_of@[i] <= groups@.len(),
            forall|k: u8, r: u8| #[trigger] roles.requires((k, r)),
            h ==> forall|k: u8, r: u8, o: (u8, u8)| #[trigger] roles.ensures((k, r), o) ==> o == (k, r),
            h ==> {
                &&& width == 1
                &&& fixed == 2
                &&& !mode.pass
                &&& !c0.go_on
                &&& *c0.nfa == abs.nfa
                &&& linked(
                    abs,
                    *nfa,
                    set_of@,
                    set_classes@,
                    kept_kind@,
                    groups@,
                    group_of@,
                    extra@,
                    match_pc,
                    end_kind,
                    alphabet.n_classes() as int,
                )
                &&& tabled(abs, table@, eoi@, start, sem_of(found@), next as int, 0, next as int)
                &&& ids_ok(ids@, found@)
            },
        ensures
            next == found@.len(),
        decreases max_states - next,
    ))]
    while let Some((kept, current)) = found.get(next).cloned() {
        next += 1;
        #[cfg(verus_keep_ghost)]
        proof! { lemma_consts(); }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost t0 = table@.len();
            let ghost e0 = eoi@.len();
            // (P4): the state of this row is `2 + si`, of kind `kept` and
            // instructions `current`.
            let ghost si = next as int - 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_pair_cloned(found@[si], (kept, current));
            assert(found@[si].0 == kept && found@[si].1@ == current@);
            if h {
                assert(closures@.len() == groups@.len()) by (nonlinear_arith)
                    requires
                        closures@.len() == groups@.len() * width,
                        width == 1;
                lemma_closed_none(abs, current@, kept, groups@, closures@);
            }
        }
        // Verus (P3b): the index counted by hand, where it was
        // `enumerate`.
        // (P4): the closures of the groups before `gi` are computed
        // (`closed`).
        let mut gi = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                gi == it.index(),
                it.seq() == groups@.as_ref(),
                closer.wf(),
                closer.kept(&c0),
                closures@.len() == groups@.len() * width,
                h ==> closed(abs, current@, kept, groups@, closures@, gi as int),
        ))]
        for &g in groups.iter() {
            let (before, after) = roles(kept, g);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    closer.wf(),
                    closer.kept(&c0),
                    closures@.len() == groups@.len() * width,
                    h ==> closed(abs, current@, kept, groups@, closures@, gi + b),
            ))]
            for b in 0..width {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(gi * width + b < groups@.len() * width) by (nonlinear_arith)
                        requires
                            gi < groups@.len(),
                            b < width;
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost c1 = *closer;
                    let ghost closures1 = closures@;
                }
                let slot = closures.get_mut(gi * width + b).ok_or(Refusal::Invalid)?;
                slot.0 = closer.boundary(&current, before, after, b, &mut slot.1)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    if h {
                        assert(gi * width + b == gi) by (nonlinear_arith)
                            requires
                                width == 1,
                                b == 0;
                        lemma_closed_step(
                            abs,
                            c1,
                            current@,
                            kept,
                            groups@,
                            closures1,
                            closures@,
                            gi as int,
                        );
                    }
                }
            }
            gi += 1;
        }
        // (P4): the state's end-of-input verdict.
        let (before, after) = roles(kept, end_kind);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                closer.wf(),
                closer.kept(&c0),
                eoi@.len() == e0 + b,
                h ==> tabled(abs, table@, eoi@, start, sem_of(found@), si, 0, si + b),
        ))]
        for b in 0..width {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost c1 = *closer;
                let ghost eoi1 = eoi@;
            }
            eoi.push(closer.boundary(&current, before, after, b, &mut end_sets)?);
            #[cfg(verus_keep_ghost)]
            proof! {
                if h {
                    lemma_step_verdict(
                        abs,
                        c1,
                        table@,
                        eoi1,
                        start,
                        found@,
                        si,
                        eoi@.last(),
                        end_sets@,
                    );
                    assert(eoi@ =~= eoi1.push(eoi@.last()));
                }
            }
        }
        // The targets of this state's symbols that share a move, by the
        // move: symbols that move the same instructions go to one state.
        let mut by_move: BTreeMap<(u8, Vec<Pc>), u16> = BTreeMap::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(table@.len() == t0 + 0 * width) by (nonlinear_arith)
                requires
                    table@.len() == t0;
            if h {
                lemma_cache_none(abs, sem_of(found@));
            }
        }
        // (P4): the row's entries for the classes before `c` are the
        // construction's (`tabled`), and the targets by move are those of
        // their moves (`cache_ok`).
        // Verus (P4): this loop is proven on its own, as the loop over the
        // states is.
        #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                closer.wf(),
                closer.kept(&c0),
                next <= found@.len(),
                found@.len() + fixed <= max_states,
                budget.bytes_of(found@.len() + fixed) <= max_bytes,
                table@.len() == t0 + c * width,
                closures@.len() == groups@.len() * width,
                budget.fixed == fixed,
                budget.max_states == max_states,
                budget.max_bytes == max_bytes,
                budget.pass == mode.pass,
                1 <= width <= 64,
                groups@.len() * width <= MAX_CLASSES * 64,
                groups@.len() <= MAX_CLASSES,
                forall|i: int| 0 <= i < group_of@.len() ==> #[trigger] group_of@[i] <= groups@.len(),
                si == next - 1,
                1 <= next,
                h ==> {
                    &&& width == 1
                    &&& fixed == 2
                    &&& !mode.pass
                    &&& !c0.go_on
                    &&& *c0.nfa == abs.nfa
                    &&& linked(
                        abs,
                        *nfa,
                        set_of@,
                        set_classes@,
                        kept_kind@,
                        groups@,
                        group_of@,
                        extra@,
                        match_pc,
                        end_kind,
                        alphabet.n_classes() as int,
                    )
                    &&& closed(abs, current@, kept, groups@, closures@, groups@.len() as int)
                    &&& tabled(abs, table@, eoi@, start, sem_of(found@), si, c as int, si + 1)
                    &&& ids_ok(ids@, found@)
                    &&& cache_ok(abs, by_move@, sem_of(found@))
                    &&& found@[si].0 == kept
                    &&& found@[si].1@ == current@
                },
        ))]
        for c in 0..alphabet.len() {
            let gi = group_of.get(c).copied().unwrap_or(0);
            let nk = kept_kind.get(c).copied().unwrap_or(K_OTHER);
            let (word, bit) = (c / 64, 1u64 << (c % 64));
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    closer.wf(),
                    closer.kept(&c0),
                    next <= found@.len(),
                    found@.len() + fixed <= max_states,
                    budget.bytes_of(found@.len() + fixed) <= max_bytes,
                    table@.len() == t0 + c * width + b,
                    h ==> {
                        &&& tabled(abs, table@, eoi@, start, sem_of(found@), si, c + b, si + 1)
                        &&& ids_ok(ids@, found@)
                        &&& cache_ok(abs, by_move@, sem_of(found@))
                        &&& found@[si].0 == kept
                        &&& found@[si].1@ == current@
                    },
            ))]
            for b in 0..width {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(gi * width + b <= MAX_CLASSES * 64 + 64) by (nonlinear_arith)
                        requires
                            gi <= groups@.len(),
                            groups@.len() <= MAX_CLASSES,
                            b < width,
                            width <= 64;
                    if h {
                        assert(gi * width + b == gi) by (nonlinear_arith)
                            requires
                                width == 1,
                                b == 0;
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost table1 = table@;
                    let ghost found1 = found@;
                    let ghost by_move1 = by_move@;
                }
                let (matched, sets) = closures.get(gi * width + b).ok_or(Refusal::Invalid)?;
                // Verus (P3b): the rest under `else`, where it followed
                // `continue` (here and below), which this Verus does not
                // support in a `for` loop.
                if *matched && !mode.pass {
                    table.push(ACCEPT);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if h {
                            lemma_step_accept(
                                abs,
                                table1,
                                eoi@,
                                start,
                                found@,
                                si,
                                c as int,
                                groups@,
                                closures@,
                                gi as int,
                            );
                        }
                    }
                } else {
                    let out = if *matched { OUT } else { 0 };
                    closer.spend(sets.len())?;
                    moved.clear();
                    // (P4): `moved` holds where the set instructions read
                    // so far step to over the class (`moved_upto`).
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost mut k: int = 0; }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if h {
                            lemma_moved_none(abs, sets@, c as int, moved@);
                        }
                    }
                    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                        invariant
                            it.seq() == sets@.as_ref(),
                            k == it.index(),
                            h ==> moved_upto(abs, sets@, c as int, moved@, k),
                    ))]
                    for &pc in sets {
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost moved1 = moved@; }
                        // Verus (P4): the closures' types written out,
                        // where they were `|&s| ..`, `|b| ..` and
                        // `|&w| ..`, for their postconditions.
                        let holds_c = set_of
                            .get(pc as usize)
                            .and_then(
                                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                                    ensures
                                        r matches Some(x) ==> (*s as int) < set_classes@.len()
                                            && *x == set_classes@[*s as int],
                                        r is None ==> (*s as int) >= set_classes@.len(),
                                ))]
                                |s: &u32| -> Option<&[u64; 4]> { set_classes.get(*s as usize) },
                            )
                            .and_then(
                                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                                    ensures
                                        r matches Some(x) ==> word < 4 && *x == b@[word as int],
                                        r is None ==> word >= 4,
                                ))]
                                |b: &[u64; 4]| -> Option<&u64> { b.get(word) },
                            )
                            // Verus (P3b): `|&w|`, where it was `|w|`: this Verus
                            // has no `&` of a `&u64` and a `u64`.
                            .is_some_and(
                                #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                                    ensures r == (*w & bit != 0)
                                ))]
                                |w: &u64| -> bool { *w & bit != 0 },
                            );
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if h {
                                assert(sets@[k] == pc);
                                assert(holds_c == abs.holds_class(pc, c as int));
                            }
                        }
                        if holds_c {
                            if let Some(&Inst::Set { next, .. }) = nfa.insts.get(pc as usize) {
                                moved.push(next);
                            }
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if h {
                                if moved@.len() == moved1.len() {
                                    assert(moved@ =~= moved1);
                                    lemma_moved_skip(abs, sets@, c as int, moved1, k);
                                } else {
                                    assert(moved@ =~= moved1.push(moved@.last()));
                                    lemma_moved_push(abs, sets@, c as int, moved1, k, moved@.last());
                                }
                            }
                            k = k + 1;
                        }
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost moved1 = moved@; }
                    moved.sort_unstable();
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost moved2 = moved@; }
                    moved.dedup();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if h {
                            lemma_moved_sorted(abs, sets@, c as int, moved1, moved2, moved@);
                        }
                    }
                    let key = (nk, moved.clone());
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_key_ordering();
                        lemma_state_keys();
                    }
                    if let Some(&id) = by_move.get(&key) {
                        table.push(id | out);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if h {
                                assert(id | 0u16 == id) by (bit_vector);
                                lemma_step_hit(
                                    abs,
                                    table1,
                                    eoi@,
                                    start,
                                    found@,
                                    si,
                                    c as int,
                                    groups@,
                                    closures@,
                                    gi as int,
                                    moved@,
                                    by_move@,
                                    key,
                                );
                            }
                        }
                    } else {
                        seeds.clear();
                        seeds.extend_from_slice(&moved);
                        seeds.extend_from_slice(extra);
                        #[cfg(verus_keep_ghost)]
                        proof_decl! { let ghost c1 = *closer; }
                        closer.splits(&seeds, &mut state)?;
                        let id =
                            budget.intern(nk, &state, &mut found, &mut ids, closer, match_pc)?;
                        closer.spend(moved.len())?;
                        by_move.insert(key, id);
                        table.push(id | out);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if h {
                                assert(id | 0u16 == id) by (bit_vector);
                                assert(seeds@ =~= moved@ + extra@);
                                lemma_step_miss(
                                    abs,
                                    c1,
                                    table1,
                                    eoi@,
                                    start,
                                    found1,
                                    si,
                                    c as int,
                                    groups@,
                                    closures@,
                                    gi as int,
                                    moved@,
                                    by_move1,
                                    key,
                                    extra@,
                                    seeds@,
                                    state@,
                                    id,
                                    found@,
                                    match_pc,
                                );
                            }
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(t0 + c * width + width == t0 + (c + 1) * width) by (nonlinear_arith);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(table@.len() == (fixed + next) * stride) by (nonlinear_arith)
                requires
                    table@.len() == t0 + alphabet.n_classes() * width,
                    t0 == (fixed + next - 1) * stride,
                    stride == alphabet.n_classes() * width;
            assert(eoi@.len() == (fixed + next) * width) by (nonlinear_arith)
                requires
                    eoi@.len() == e0 + width,
                    e0 == (fixed + next - 1) * width;
            // (P4): the state's row is complete.
            if h {
                lemma_tabled_row(abs, table@, eoi@, start, sem_of(found@), si);
            }
        }
    }
    // (P4): every state found has its row and its verdict: the tables are
    // the subset construction's (`Abs::tables`, `subsets_ok`).
    #[cfg(verus_keep_ghost)]
    proof! {
        if h {
            lemma_tabled_done(abs, table@, eoi@, start, sem_of(found@));
            reveal(subsets_ok);
            assert(subsets_ok(*c0.nfa, set_of@, *classes, needs, table@, eoi@, start));
        }
    }
    Ok((table, eoi, start, stride))
}

// Verus only (P3b): the budget of a construction, and what its tables
// keep of it; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Budget {
    /// The bytes of the tables of `states` states, as
    /// [`Budget::bytes_for`] counts them.
    spec fn bytes_of(&self, states: int) -> int {
        states * self.stride * 2 + states * self.width + self.fixed_bytes
    }
}

impl Raw {
    /// A lookaround for each bit, and tables within the budget of `opts`
    /// for `mode` ([`within`]).
    spec fn within(&self, opts: Options, mode: Mode) -> bool {
        &&& self.looks@.len() == self.bits
        &&& within(
            self.table@.len(),
            self.eoi@.len(),
            self.stride,
            self.bits,
            self.alphabet,
            opts,
            mode,
        )
    }
}

/// Tables of `table` transitions and `eoi` end-of-input verdicts within
/// the budget of `opts` for `mode`: at most `MAX_LOOK_BITS` lookaround
/// bits, 1 to `MAX_CLASSES` classes, rows of `stride` symbols (a class and
/// the bits), at most `max_dfa_bytes` bytes as `Dfa::bytes` counts them,
/// and q states, q at most `max_dfa_states` and the ids' limit.
spec fn within(
    table: nat,
    eoi: nat,
    stride: usize,
    bits: usize,
    alphabet: Alphabet,
    opts: Options,
    mode: Mode,
) -> bool {
    &&& bits <= MAX_LOOK_BITS
    &&& 1 <= alphabet.n_classes() <= MAX_CLASSES
    &&& stride == alphabet.n_classes() * (1usize << bits)
    &&& table * 2 + eoi + alphabet.size() + bits * 4 <= opts.max_dfa_bytes
    &&& exists|q: nat|
        {
            &&& table == q * stride
            &&& eoi == #[trigger] (q * (1usize << bits))
            &&& q <= opts.max_dfa_states
            &&& q <= if mode.pass { MAX_PASS_STATE_IDS } else { MAX_STATE_IDS }
        }
}

impl Dfa {
    /// The number of states, as [`Dfa::states`] counts them.
    pub(crate) closed spec fn n_states(&self) -> usize {
        (self.eoi@.len() as usize) >> self.bits
    }

    /// The number of classes, as [`Dfa::classes`] counts them.
    pub(crate) closed spec fn n_classes(&self) -> usize {
        self.alphabet.n_classes()
    }

    /// The bytes of the tables, as [`Dfa::bytes`] counts them.
    pub(crate) closed spec fn size(&self) -> usize {
        (self.table@.len() as usize).saturating_mul(2).saturating_add(
            self.eoi@.len() as usize,
        ).saturating_add(self.alphabet.size()).saturating_add(
            (self.looks@.len() as usize).saturating_mul(4),
        )
    }
}

/// Fewer rows of `w` verdicts: `q2 <= q`, and so fewer rows of `s`.
proof fn lemma_fewer_rows(q2: nat, q: nat, w: nat, s: nat)
    requires
        w >= 1,
        q2 * w <= q * w,
    ensures
        q2 <= q,
        q2 * s <= q * s,
{
    assert(q2 <= q) by (nonlinear_arith)
        requires
            w >= 1,
            q2 * w <= q * w;
    assert(q2 * s <= q * s) by (nonlinear_arith)
        requires
            q2 <= q;
}

/// `q` rows of `1 << bits` verdicts, shifted right by `bits`, are `q`.
proof fn lemma_rows_shift(x: usize, q: usize, bits: usize)
    requires
        bits <= MAX_LOOK_BITS,
        q <= MAX_STATE_IDS,
        x == q * (1usize << bits),
    ensures
        x >> bits == q,
{
    lemma_consts();
    assert(x >> bits == q) by (bit_vector)
        requires
            bits <= 6,
            q <= 0x10000,
            x == q * (1usize << bits);
}

/// `1 << bits` is 1 to 64 for at most `MAX_LOOK_BITS` bits.
proof fn lemma_width_le(bits: usize)
    requires
        bits <= MAX_LOOK_BITS,
    ensures
        1 <= (1usize << bits) <= 64,
{
    assert(1 <= (1usize << bits) <= 64) by (bit_vector)
        requires
            bits <= 6;
}

/// The construction's maps of states are looked up by their own key type.
proof fn lemma_key_ordering()
    ensures
        vstd::std_specs::btree::borrowed_key_ordering_matches::<(u8, Vec<Pc>), (u8, Vec<Pc>)>(),
{
    broadcast use vstd::std_specs::btree::axiom_deref_key_ordering_matches;

}
} // verus!

// Verus only (P4): the subset construction against its specification
// (`docs/VERIFICATION.md`, P4, link 5): what `construct` gathers from the
// instructions, what `Budget::intern` returns, and the invariants of
// `subsets`' loops with the lemmas of their steps; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// The order of the keys of the construction's maps of states, a kind and
/// a state's instructions, obeys the laws vstd's model of a map asks: the
/// order of `Vec<u32>` does (trusted, `axiom_vec_u32_ord`), and so a
/// tuple's with a `u8`, by vstd's laws.
proof fn lemma_state_keys()
    ensures
        vstd::laws_cmp::obeys_cmp::<(u8, Vec<Pc>)>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;

    crate::trusted::axiom_vec_u32_ord();
}

/// The states found only grow: `a` is the start of `b`.
spec fn grown<T>(a: Seq<T>, b: Seq<T>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

/// The map of ids is that of the states found: each key's id is that of a
/// state found (state `2 + i` is `found[i]`) of the key's kind and
/// instructions. Stated of the instructions, not of the vectors that hold
/// them.
#[verifier::opaque]
spec fn ids_ok(ids: Map<(u8, Vec<Pc>), u16>, found: Seq<(u8, Vec<Pc>)>) -> bool {
    forall|k: (u8, Vec<Pc>)|
        #[trigger] ids.contains_key(k) ==> {
            &&& 2 <= ids[k] < 2 + found.len()
            &&& found[ids[k] - 2].0 == k.0
            &&& found[ids[k] - 2].1@ == k.1@
        }
}

/// What [`Budget::intern`] returns for a search, of the kind `kept` and
/// the instructions `state`: the accepting state if they hold the
/// instruction `match_pc`, the dead state if there is none, else a state
/// found of that kind and those instructions.
#[verifier::opaque]
spec fn interned(
    t: u16,
    kept: u8,
    state: Seq<Pc>,
    found: Seq<(u8, Vec<Pc>)>,
    match_pc: Option<usize>,
) -> bool {
    if exists|i: int| 0 <= i < state.len() && Some(#[trigger] state[i] as usize) == match_pc {
        t == ACCEPT
    } else if state.len() == 0 {
        t == DEAD
    } else {
        &&& 2 <= t < 2 + found.len()
        &&& found[t - 2].0 == kept
        &&& found[t - 2].1@ == state
    }
}

/// No state found yet, and no id.
proof fn lemma_ids_none(found: Seq<(u8, Vec<Pc>)>)
    ensures
        ids_ok(Map::<(u8, Vec<Pc>), u16>::empty(), found),
{
    reveal(ids_ok);
}

/// The instructions of a list of one.
proof fn lemma_pcs_one(s: Seq<Pc>, p: Pc)
    requires
        s.len() == 1,
        s[0] == p,
    ensures
        pcs(s) =~= iset![p],
{
    assert(s.contains(p));
}

/// A state made: the map with its key and the states found with it are
/// still a map of ids and its states.
proof fn lemma_ids_insert(
    ids: Map<(u8, Vec<Pc>), u16>,
    found: Seq<(u8, Vec<Pc>)>,
    key: (u8, Vec<Pc>),
    id: u16,
    found2: Seq<(u8, Vec<Pc>)>,
)
    requires
        ids_ok(ids, found),
        found2.len() == found.len() + 1,
        grown(found, found2),
        id == found.len() + 2,
        found2[found.len() as int].0 == key.0,
        found2[found.len() as int].1@ == key.1@,
    ensures
        ids_ok(ids.insert(key, id), found2),
{
    reveal(ids_ok);
    assert forall|k: (u8, Vec<Pc>)| #[trigger] ids.insert(key, id).contains_key(k) implies {
        &&& 2 <= ids.insert(key, id)[k] < 2 + found2.len()
        &&& found2[ids.insert(key, id)[k] - 2].0 == k.0
        &&& found2[ids.insert(key, id)[k] - 2].1@ == k.1@
    } by {
        if k != key {
            assert(ids.contains_key(k));
        }
    }
}

// ---------------------------------------------------------------------
// The states found, and the state a kind and instructions name.

/// The kinds and the instructions of the states found: state `2 + i` has
/// those of `found[i]`.
spec fn sem_of(found: Seq<(u8, Vec<Pc>)>) -> Seq<(u8, ISet<Pc>)> {
    Seq::new(found.len(), |i: int| (found[i].0, pcs(found[i].1@)))
}

/// States found that grow keep the kinds and instructions they had.
proof fn lemma_sem_grown(a: Seq<(u8, Vec<Pc>)>, b: Seq<(u8, Vec<Pc>)>)
    requires
        grown(a, b),
    ensures
        grown(sem_of(a), sem_of(b)),
{
    assert forall|i: int| 0 <= i < sem_of(a).len() implies #[trigger] sem_of(b)[i] == sem_of(a)[i] by {
        assert(b[i] == a[i]);
    }
}

/// `match_pc` is the NFA's `Match` instruction: an instruction is `Match`
/// exactly when it is the one `match_pc` numbers.
spec fn match_ok(nfa: Nfa, match_pc: Option<usize>) -> bool {
    forall|p: Pc| #[trigger] nfa.is_match(p) <==> match_pc == Some(p as usize)
}

/// What the scan from the last instruction leaves in `match_pc`: the last
/// `Match` instruction, or none if no instruction is `Match`.
spec fn match_scanned(nfa: Nfa, match_pc: Option<usize>) -> bool {
    match match_pc {
        Some(m) => {
            &&& m < nfa.insts@.len()
            &&& nfa.insts@[m as int] is Match
            &&& forall|j: int| m < j < nfa.insts@.len() ==> !(#[trigger] nfa.insts@[j] is Match)
        },
        None => forall|j: int| 0 <= j < nfa.insts@.len() ==> !(#[trigger] nfa.insts@[j] is Match),
    }
}

/// In an NFA that passed its validator, where `Match` is the last
/// instruction only, the scan's instruction is the `Match` instruction.
proof fn lemma_match_pc(nfa: Nfa, match_pc: Option<usize>)
    requires
        nfa.wf(),
        match_scanned(nfa, match_pc),
    ensures
        match_ok(nfa, match_pc),
{
    assert forall|p: Pc| #[trigger] nfa.is_match(p) <==> match_pc == Some(p as usize) by {
        if nfa.is_match(p) {
            assert(nfa.inst_wf(p));
            assert(p as int == nfa.insts@.len() - 1);
            assert(nfa.insts@[p as int] is Match);
        }
    }
}

/// A state as [`Budget::intern`] returns it is the specification's state
/// of that kind and those instructions ([`Abs::target`]), among the states
/// found.
proof fn lemma_interned(
    abs: Abs,
    t: u16,
    k: u8,
    state: Seq<Pc>,
    found: Seq<(u8, Vec<Pc>)>,
    match_pc: Option<usize>,
)
    requires
        match_ok(abs.nfa, match_pc),
        interned(t, k, state, found, match_pc),
    ensures
        abs.target(t, k, pcs(state), sem_of(found)),
{
    reveal(interned);
    let x = pcs(state);
    if exists|i: int| 0 <= i < state.len() && Some(#[trigger] state[i] as usize) == match_pc {
        let i = choose|i: int| 0 <= i < state.len() && Some(#[trigger] state[i] as usize) == match_pc;
        assert(abs.nfa.is_match(state[i]));
        assert(state.contains(state[i]));
        assert(x.contains(state[i]));
        assert(abs.nfa.matched(x));
    } else {
        if abs.nfa.matched(x) {
            let p = choose|p: Pc| x.contains(p) && #[trigger] abs.nfa.is_match(p);
            assert(state.contains(p));
            let i = choose|i: int| 0 <= i < state.len() && state[i] == p;
            assert(Some(state[i] as usize) == match_pc);
            assert(false);
        }
        if state.len() == 0 {
            assert(x =~= ISet::empty());
        } else {
            assert(state.contains(state[0]));
            assert(x.contains(state[0]));
            assert(!(x =~= ISet::<Pc>::empty()));
            assert(sem_of(found)[t - 2] == (k, pcs(found[t - 2].1@)));
        }
    }
}

/// A state stays the state of its kind and instructions as the states
/// found grow.
proof fn lemma_target_grown(
    abs: Abs,
    t: u16,
    k: u8,
    x: ISet<Pc>,
    sem: Seq<(u8, ISet<Pc>)>,
    sem2: Seq<(u8, ISet<Pc>)>,
)
    requires
        abs.target(t, k, x, sem),
        grown(sem, sem2),
    ensures
        abs.target(t, k, x, sem2),
{
    if !abs.nfa.matched(x) && !(x =~= ISet::empty()) {
        assert(sem2[t - 2] == sem[t - 2]);
    }
}

/// The instructions two lists hold together are those of either.
proof fn lemma_pcs_add(a: Seq<Pc>, b: Seq<Pc>)
    ensures
        pcs(a + b) =~= pcs(a).union(pcs(b)),
{
    assert forall|q: Pc| pcs(a + b).contains(q) <==> pcs(a).union(pcs(b)).contains(q) by {
        if (a + b).contains(q) {
            let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == q;
            if i < a.len() {
                assert(a[i] == q);
            } else {
                assert(b[i - a.len()] == q);
            }
        }
        if a.contains(q) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == q;
            assert((a + b)[i] == q);
        }
        if b.contains(q) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == q;
            assert((a + b)[a.len() + i] == q);
        }
    }
}

/// The first state: the closure of the start instruction over splits,
/// interned with the kind of the input's start.
proof fn lemma_start(
    abs: Abs,
    cl: Closer<'_>,
    seeds: Seq<Pc>,
    state: Seq<Pc>,
    start: u16,
    found: Seq<(u8, Vec<Pc>)>,
    match_pc: Option<usize>,
)
    requires
        *cl.nfa == abs.nfa,
        seeds =~= seq![abs.nfa.start],
        cl.splits_ok(seeds, state),
        match_ok(abs.nfa, match_pc),
        interned(start, abs.first_kind, state, found, match_pc),
    ensures
        abs.target(start, abs.first_kind, abs.first(), sem_of(found)),
{
    reveal(Closer::splits_ok);
    assert(pcs(seeds) =~= iset![abs.nfa.start]) by {
        assert(seeds[0] == abs.nfa.start);
    }
    lemma_interned(abs, start, abs.first_kind, state, found, match_pc);
}

// ---------------------------------------------------------------------
// The closures at a state's boundaries.

/// What [`Closer::boundary`] gives for a state of kind `kept` and
/// instructions `cur` at the boundary before a neighbour of kind `g`,
/// in the specification's terms: `m`, whether the closure there
/// ([`Abs::boundary`]) holds `Match`, and, if it does not, its set
/// instructions in `sets`.
spec fn bnd(abs: Abs, cur: Seq<Pc>, kept: u8, g: u8, m: bool, sets: Seq<Pc>) -> bool {
    let b = abs.boundary(pcs(cur), kept, g);
    &&& m == abs.nfa.matched(b)
    &&& !m ==> pcs(sets) =~= abs.nfa.sets_of(b)
}

/// [`Closer::boundary`]'s closure is the specification's: for an NFA that
/// reads no lookaround, the lookarounds' bits change nothing
/// (`Nfa::lemma_closure_agree`).
proof fn lemma_boundary(abs: Abs, cl: Closer<'_>, cur: Seq<Pc>, kept: u8, g: u8, m: bool, sets: Seq<Pc>)
    requires
        *cl.nfa == abs.nfa,
        abs.nfa.no_looks(),
        !cl.go_on,
        cl.boundary_ok(cur, kept, g, 0, m, sets),
    ensures
        bnd(abs, cur, kept, g, m, sets),
{
    reveal(Closer::boundary_ok);
    abs.nfa.lemma_closure_agree(ahk(kept, g), cl.spec_lh(0), ahk(kept, g), ISet::empty(), pcs(cur));
}

/// The closures of a state of kind `kept` and instructions `cur` are
/// computed for the first `upto` kinds read (`groups`), one each.
#[verifier::opaque]
spec fn closed(
    abs: Abs,
    cur: Seq<Pc>,
    kept: u8,
    groups: Seq<u8>,
    closures: Seq<(bool, Vec<Pc>)>,
    upto: int,
) -> bool {
    &&& closures.len() == groups.len()
    &&& forall|j: int|
        0 <= j < upto ==> bnd(abs, cur, kept, groups[j], (#[trigger] closures[j]).0, closures[j].1@)
}

/// None computed yet.
proof fn lemma_closed_none(abs: Abs, cur: Seq<Pc>, kept: u8, groups: Seq<u8>, closures: Seq<(bool, Vec<Pc>)>)
    requires
        closures.len() == groups.len(),
    ensures
        closed(abs, cur, kept, groups, closures, 0),
{
    reveal(closed);
}

/// One more computed: the closure for kind `groups[gi]`, written at `gi`.
proof fn lemma_closed_step(
    abs: Abs,
    cl: Closer<'_>,
    cur: Seq<Pc>,
    kept: u8,
    groups: Seq<u8>,
    c1: Seq<(bool, Vec<Pc>)>,
    c2: Seq<(bool, Vec<Pc>)>,
    gi: int,
)
    requires
        closed(abs, cur, kept, groups, c1, gi),
        0 <= gi < groups.len(),
        *cl.nfa == abs.nfa,
        abs.nfa.no_looks(),
        !cl.go_on,
        cl.boundary_ok(cur, kept, groups[gi], 0, c2[gi].0, c2[gi].1@),
        c2.len() == c1.len(),
        forall|j: int| 0 <= j < c1.len() && j != gi ==> #[trigger] c2[j] == c1[j],
    ensures
        closed(abs, cur, kept, groups, c2, gi + 1),
{
    reveal(closed);
    lemma_boundary(abs, cl, cur, kept, groups[gi], c2[gi].0, c2[gi].1@);
    assert forall|j: int| 0 <= j < gi + 1 implies bnd(
        abs,
        cur,
        kept,
        groups[j],
        (#[trigger] c2[j]).0,
        c2[j].1@,
    ) by {
        if j != gi {
            assert(c2[j] == c1[j]);
        }
    }
}

// ---------------------------------------------------------------------
// The instructions a state moves to over a class.

/// Whether the set instruction `p` holds class `c` and steps to `q`.
spec fn steps(abs: Abs, p: Pc, c: int, q: Pc) -> bool {
    &&& abs.nfa.has(p)
    &&& abs.nfa.insts@[p as int] matches Inst::Set { next, .. } && next == q
    &&& abs.holds_class(p, c)
}

/// `moved` holds where the first `k` of the instructions `sets` step to
/// over class `c`, and nothing else.
#[verifier::opaque]
spec fn moved_upto(abs: Abs, sets: Seq<Pc>, c: int, moved: Seq<Pc>, k: int) -> bool {
    forall|q: Pc| moved.contains(q) <==> exists|j: int| 0 <= j < k && steps(abs, #[trigger] sets[j], c, q)
}

/// None moved yet.
proof fn lemma_moved_none(abs: Abs, sets: Seq<Pc>, c: int, moved: Seq<Pc>)
    requires
        moved.len() == 0,
    ensures
        moved_upto(abs, sets, c, moved, 0),
{
    reveal(moved_upto);
}

/// The next instruction steps to `next`, which is pushed.
proof fn lemma_moved_push(abs: Abs, sets: Seq<Pc>, c: int, moved: Seq<Pc>, k: int, next: Pc)
    requires
        moved_upto(abs, sets, c, moved, k),
        0 <= k < sets.len(),
        steps(abs, sets[k], c, next),
    ensures
        moved_upto(abs, sets, c, moved.push(next), k + 1),
{
    reveal(moved_upto);
    let m2 = moved.push(next);
    assert forall|q: Pc| m2.contains(q) <==> exists|j: int|
        0 <= j < k + 1 && steps(abs, #[trigger] sets[j], c, q) by {
        if m2.contains(q) {
            let i = choose|i: int| 0 <= i < m2.len() && m2[i] == q;
            if i < moved.len() {
                assert(moved[i] == q);
                assert(moved.contains(q));
                let j = choose|j: int| 0 <= j < k && steps(abs, #[trigger] sets[j], c, q);
                assert(0 <= j < k + 1 && steps(abs, sets[j], c, q));
            } else {
                assert(q == next);
                assert(0 <= k < k + 1 && steps(abs, sets[k], c, q));
            }
        }
        if exists|j: int| 0 <= j < k + 1 && steps(abs, #[trigger] sets[j], c, q) {
            let j = choose|j: int| 0 <= j < k + 1 && steps(abs, #[trigger] sets[j], c, q);
            if j < k {
                assert(moved.contains(q));
                let i = choose|i: int| 0 <= i < moved.len() && moved[i] == q;
                assert(m2[i] == q);
            } else {
                assert(q == next);
                assert(m2[moved.len() as int] == q);
            }
        }
    }
}

/// The next instruction steps nowhere over the class.
proof fn lemma_moved_skip(abs: Abs, sets: Seq<Pc>, c: int, moved: Seq<Pc>, k: int)
    requires
        moved_upto(abs, sets, c, moved, k),
        0 <= k < sets.len(),
        forall|q: Pc| !steps(abs, sets[k], c, q),
    ensures
        moved_upto(abs, sets, c, moved, k + 1),
{
    reveal(moved_upto);
    assert forall|q: Pc| moved.contains(q) <==> exists|j: int|
        0 <= j < k + 1 && steps(abs, #[trigger] sets[j], c, q) by {
        if moved.contains(q) {
            let j = choose|j: int| 0 <= j < k && steps(abs, #[trigger] sets[j], c, q);
            assert(0 <= j < k + 1 && steps(abs, sets[j], c, q));
        }
        if exists|j: int| 0 <= j < k + 1 && steps(abs, #[trigger] sets[j], c, q) {
            let j = choose|j: int| 0 <= j < k + 1 && steps(abs, #[trigger] sets[j], c, q);
            assert(j < k);
        }
    }
}

/// Sorting and removing the repeats leaves the same instructions.
proof fn lemma_moved_sorted(abs: Abs, sets: Seq<Pc>, c: int, m1: Seq<Pc>, m2: Seq<Pc>, m3: Seq<Pc>)
    requires
        moved_upto(abs, sets, c, m1, sets.len() as int),
        m1.to_multiset() == m2.to_multiset(),
        forall|j: int| 0 <= j < m3.len() ==> m2.contains(#[trigger] m3[j]),
        vstd::laws_eq::obeys_eq::<u32>() ==> forall|i: int|
            0 <= i < m2.len() ==> crate::trusted::has_equal(m3, #[trigger] m2[i]),
    ensures
        moved_upto(abs, sets, c, m3, sets.len() as int),
{
    reveal(moved_upto);
    lemma_same_u32(m1, m2, m3);
}

/// A list of `u32`s sorted, then rid of its repeats, holds what it held.
proof fn lemma_same_u32(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
    requires
        a.to_multiset() == b.to_multiset(),
        forall|j: int| 0 <= j < c.len() ==> b.contains(#[trigger] c[j]),
        vstd::laws_eq::obeys_eq::<u32>() ==> forall|i: int|
            0 <= i < b.len() ==> crate::trusted::has_equal(c, #[trigger] b[i]),
    ensures
        forall|x: u32| c.contains(x) <==> a.contains(x),
{
    broadcast use vstd::laws_eq::group_laws_eq;

    assert(vstd::laws_eq::obeys_eq::<u32>());
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert forall|x: u32| c.contains(x) <==> a.contains(x) by {
        if c.contains(x) {
            let j = choose|j: int| 0 <= j < c.len() && c[j] == x;
            assert(b.contains(c[j]));
            assert(b.to_multiset().count(x) > 0);
            assert(a.to_multiset().count(x) > 0);
        }
        if a.contains(x) {
            assert(a.to_multiset().count(x) > 0);
            assert(b.to_multiset().count(x) > 0);
            assert(b.contains(x));
            let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
            assert(crate::trusted::has_equal(c, b[i]));
            let j = choose|j: int|
                0 <= j < c.len() && vstd::std_specs::cmp::PartialEqSpec::eq_spec(&b[i], &#[trigger] c[j]);
            assert(c[j] == x);
        }
    }
}

/// A list of kinds sorted, then rid of its repeats, holds every kind it
/// held.
proof fn lemma_same_u8(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        a.to_multiset() == b.to_multiset(),
        vstd::laws_eq::obeys_eq::<u8>() ==> forall|i: int|
            0 <= i < b.len() ==> crate::trusted::has_equal(c, #[trigger] b[i]),
    ensures
        forall|i: int| 0 <= i < a.len() ==> c.contains(#[trigger] a[i]),
{
    broadcast use vstd::laws_eq::group_laws_eq;

    assert(vstd::laws_eq::obeys_eq::<u8>());
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert forall|k: int| 0 <= k < a.len() implies c.contains(#[trigger] a[k]) by {
        let x = a[k];
        assert(a.contains(x));
        assert(a.to_multiset().count(x) > 0);
        assert(b.to_multiset().count(x) > 0);
        assert(b.contains(x));
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert(crate::trusted::has_equal(c, b[i]));
        let j = choose|j: int|
            0 <= j < c.len() && vstd::std_specs::cmp::PartialEqSpec::eq_spec(&b[i], &#[trigger] c[j]);
        assert(c[j] == x);
    }
}

/// What a state's instructions that moved lead to: with the extra, closed
/// over splits, the splits left out.
spec fn after_move(abs: Abs, moved: ISet<Pc>) -> ISet<Pc> {
    abs.nfa.kept(abs.nfa.closure(ISet::empty(), ISet::empty(), moved.union(abs.extra)))
}

/// Where a state's set instructions step to over a class, from the set
/// instructions of its closure at the boundary, is the specification's
/// move ([`Abs::moved`]); so what they lead to is its next state's
/// instructions ([`Abs::next`]).
proof fn lemma_next(abs: Abs, cur: Seq<Pc>, kept: u8, c: int, sets: Seq<Pc>, moved: Seq<Pc>)
    requires
        bnd(abs, cur, kept, abs.input_kind[c], false, sets),
        moved_upto(abs, sets, c, moved, sets.len() as int),
    ensures
        !abs.nfa.matched(abs.boundary(pcs(cur), kept, abs.input_kind[c])),
        after_move(abs, pcs(moved)) == abs.next(pcs(cur), kept, c),
{
    reveal(moved_upto);
    let b = abs.boundary(pcs(cur), kept, abs.input_kind[c]);
    assert forall|q: Pc| pcs(moved).contains(q) <==> abs.moved(b, c).contains(q) by {
        if pcs(moved).contains(q) {
            assert(moved.contains(q));
            let j = choose|j: int| 0 <= j < sets.len() && steps(abs, #[trigger] sets[j], c, q);
            let p = sets[j];
            assert(sets.contains(p));
            assert(pcs(sets).contains(p));
            assert(abs.nfa.sets_of(b).contains(p));
            assert(b.contains(p) && abs.nfa.has(p) && (abs.nfa.insts@[p as int] matches Inst::Set {
                next,
                ..
            } && next == q) && abs.holds_class(p, c));
        }
        if abs.moved(b, c).contains(q) {
            let p = choose|p: Pc|
                b.contains(p) && abs.nfa.has(p) && (#[trigger] abs.nfa.insts@[p as int] matches Inst::Set {
                    next,
                    ..
                } && next == q) && abs.holds_class(p, c);
            assert(abs.nfa.sets_of(b).contains(p));
            assert(pcs(sets).contains(p));
            assert(sets.contains(p));
            let j = choose|j: int| 0 <= j < sets.len() && sets[j] == p;
            assert(steps(abs, sets[j], c, q));
        }
    }
    assert(pcs(moved) =~= abs.moved(b, c));
}

// ---------------------------------------------------------------------
// The tables as they are filled.

/// Whether `t` is the entry, for class `c`, of a state of kind and
/// instructions `st`, among the states `sem`: what [`Abs::tables`] asks of
/// each entry.
spec fn cell_ok(abs: Abs, t: u16, st: (u8, ISet<Pc>), c: int, sem: Seq<(u8, ISet<Pc>)>) -> bool {
    if abs.nfa.matched(abs.boundary(st.1, st.0, abs.input_kind[c])) {
        t == 1
    } else {
        abs.target(t, abs.kept_kind[c], abs.next(st.1, st.0, c), sem)
    }
}

/// **The invariant of the tables' construction**: the dead and the
/// accepting state's rows and verdicts, the start state, the rows of the
/// first `rows` states found and the first `cells` entries of the next
/// one's, and the end-of-input verdicts of the first `verdicts` states,
/// are the subset construction's ([`Abs::tables`]), for states whose
/// kinds and instructions are `sem`.
#[verifier::opaque]
spec fn tabled(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    rows: int,
    cells: int,
    verdicts: int,
) -> bool {
    let n = abs.classes();
    &&& 0 <= rows <= verdicts <= sem.len()
    &&& 0 <= cells <= n
    &&& cells > 0 ==> rows < verdicts
    &&& table.len() == (2 + rows) * n + cells
    &&& eoi.len() == 2 + verdicts
    &&& forall|c: int| 0 <= c < n ==> #[trigger] cell(table, n, 0, c) == 0
    &&& forall|c: int| 0 <= c < n ==> #[trigger] cell(table, n, 1, c) == 1
    &&& !eoi[0]
    &&& eoi[1]
    &&& abs.target(start, abs.first_kind, abs.first(), sem)
    &&& forall|s: int, c: int|
        (2 <= s < 2 + rows && 0 <= c < n) || (s == 2 + rows && 0 <= c < cells) ==> cell_ok(
            abs,
            #[trigger] cell(table, n, s, c),
            sem[s - 2],
            c,
            sem,
        )
    &&& forall|s: int|
        2 <= s < 2 + verdicts ==> #[trigger] eoi[s] == abs.nfa.matched(
            abs.boundary(sem[s - 2].1, sem[s - 2].0, abs.end_kind),
        )
}

/// An entry of a row before row `r` lies before that row.
proof fn lemma_row_index(n: int, s: int, c: int, r: int)
    requires
        0 <= s < r,
        0 <= c < n,
    ensures
        0 <= s * n + c < r * n,
{
    assert(s * n + c < r * n) by (nonlinear_arith)
        requires
            0 <= s < r,
            0 <= c < n,
    ;
    assert(0 <= s * n) by (nonlinear_arith)
        requires
            0 <= s,
            0 <= n,
    ;
}

/// The tables before any state's row: the dead and the accepting state's
/// rows and verdicts, and the start state.
proof fn lemma_tabled_init(abs: Abs, table: Seq<u16>, eoi: Seq<bool>, start: u16, sem: Seq<(u8, ISet<Pc>)>)
    requires
        table.len() == 2 * abs.classes(),
        forall|c: int| 0 <= c < abs.classes() ==> #[trigger] table[c] == 0,
        forall|c: int| abs.classes() <= c < 2 * abs.classes() ==> #[trigger] table[c] == 1,
        eoi.len() == 2,
        !eoi[0],
        eoi[1],
        abs.target(start, abs.first_kind, abs.first(), sem),
    ensures
        tabled(abs, table, eoi, start, sem, 0, 0, 0),
{
    reveal(tabled);
    let n = abs.classes();
    assert forall|c: int| 0 <= c < n implies #[trigger] cell(table, n, 0, c) == 0 by {
        assert(0 * n + c == c);
    }
    assert forall|c: int| 0 <= c < n implies #[trigger] cell(table, n, 1, c) == 1 by {
        assert(1 * n + c == n + c);
        assert(table[n + c] == 1);
    }
}

/// The states found grow: the tables stay the construction's.
proof fn lemma_tabled_grown(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    sem2: Seq<(u8, ISet<Pc>)>,
    rows: int,
    cells: int,
    verdicts: int,
)
    requires
        tabled(abs, table, eoi, start, sem, rows, cells, verdicts),
        grown(sem, sem2),
    ensures
        tabled(abs, table, eoi, start, sem2, rows, cells, verdicts),
{
    reveal(tabled);
    let n = abs.classes();
    lemma_target_grown(abs, start, abs.first_kind, abs.first(), sem, sem2);
    assert forall|s: int, c: int|
        (2 <= s < 2 + rows && 0 <= c < n) || (s == 2 + rows && 0 <= c < cells) implies cell_ok(
        abs,
        #[trigger] cell(table, n, s, c),
        sem2[s - 2],
        c,
        sem2,
    ) by {
        let t = cell(table, n, s, c);
        assert(cell_ok(abs, t, sem[s - 2], c, sem));
        assert(sem2[s - 2] == sem[s - 2]);
        if !abs.nfa.matched(abs.boundary(sem[s - 2].1, sem[s - 2].0, abs.input_kind[c])) {
            lemma_target_grown(
                abs,
                t,
                abs.kept_kind[c],
                abs.next(sem[s - 2].1, sem[s - 2].0, c),
                sem,
                sem2,
            );
        }
    }
    assert forall|s: int| 2 <= s < 2 + verdicts implies #[trigger] eoi[s] == abs.nfa.matched(
        abs.boundary(sem2[s - 2].1, sem2[s - 2].0, abs.end_kind),
    ) by {
        assert(sem2[s - 2] == sem[s - 2]);
    }
}

/// A state's end-of-input verdict, pushed.
proof fn lemma_tabled_verdict(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    r: int,
    m: bool,
)
    requires
        tabled(abs, table, eoi, start, sem, r, 0, r),
        r < sem.len(),
        m == abs.nfa.matched(abs.boundary(sem[r].1, sem[r].0, abs.end_kind)),
    ensures
        tabled(abs, table, eoi.push(m), start, sem, r, 0, r + 1),
{
    reveal(tabled);
    let eoi2 = eoi.push(m);
    assert forall|s: int| 2 <= s < 2 + r + 1 implies #[trigger] eoi2[s] == abs.nfa.matched(
        abs.boundary(sem[s - 2].1, sem[s - 2].0, abs.end_kind),
    ) by {
        if s < 2 + r {
            assert(eoi2[s] == eoi[s]);
        }
    }
}

/// An entry of the row of state `2 + r`, pushed.
proof fn lemma_tabled_cell(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    r: int,
    c: int,
    t: u16,
)
    requires
        tabled(abs, table, eoi, start, sem, r, c, r + 1),
        c < abs.classes(),
        cell_ok(abs, t, sem[r], c, sem),
    ensures
        tabled(abs, table.push(t), eoi, start, sem, r, c + 1, r + 1),
{
    reveal(tabled);
    let n = abs.classes();
    let table2 = table.push(t);
    assert(table.len() == (2 + r) * n + c);
    assert forall|s: int, c2: int| 0 <= s < 2 + r && 0 <= c2 < n implies cell(table2, n, s, c2) == cell(
        table,
        n,
        s,
        c2,
    ) by {
        lemma_row_index(n, s, c2, 2 + r);
        assert(table2[s * n + c2] == table[s * n + c2]);
    }
    assert forall|c2: int| 0 <= c2 < n implies #[trigger] cell(table2, n, 0, c2) == 0 by {
        assert(cell(table2, n, 0, c2) == cell(table, n, 0, c2));
    }
    assert forall|c2: int| 0 <= c2 < n implies #[trigger] cell(table2, n, 1, c2) == 1 by {
        assert(cell(table2, n, 1, c2) == cell(table, n, 1, c2));
    }
    assert forall|s: int, c2: int|
        (2 <= s < 2 + r && 0 <= c2 < n) || (s == 2 + r && 0 <= c2 < c + 1) implies cell_ok(
        abs,
        #[trigger] cell(table2, n, s, c2),
        sem[s - 2],
        c2,
        sem,
    ) by {
        if s < 2 + r {
            assert(cell(table2, n, s, c2) == cell(table, n, s, c2));
            assert(cell_ok(abs, cell(table, n, s, c2), sem[s - 2], c2, sem));
        } else if c2 < c {
            assert(0 <= (2 + r) * n) by (nonlinear_arith)
                requires
                    0 <= r,
                    0 <= n,
            ;
            assert(table2[s * n + c2] == table[s * n + c2]);
            assert(cell(table2, n, s, c2) == cell(table, n, s, c2));
            assert(cell_ok(abs, cell(table, n, s, c2), sem[s - 2], c2, sem));
        } else {
            assert(0 <= (2 + r) * n) by (nonlinear_arith)
                requires
                    0 <= r,
                    0 <= n,
            ;
            assert(s * n + c2 == table.len());
            assert(cell(table2, n, s, c2) == t);
        }
    }
}

/// A state's row, complete.
proof fn lemma_tabled_row(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    r: int,
)
    requires
        tabled(abs, table, eoi, start, sem, r, abs.classes(), r + 1),
    ensures
        tabled(abs, table, eoi, start, sem, r + 1, 0, r + 1),
{
    reveal(tabled);
    let n = abs.classes();
    assert((2 + r) * n + n == (2 + (r + 1)) * n) by (nonlinear_arith);
}

/// **The tables, complete**: with every state found given its row and its
/// verdict, they are the subset construction's.
proof fn lemma_tabled_done(abs: Abs, table: Seq<u16>, eoi: Seq<bool>, start: u16, sem: Seq<(u8, ISet<Pc>)>)
    requires
        tabled(abs, table, eoi, start, sem, sem.len() as int, 0, sem.len() as int),
        abs.classes() >= 1,
        abs.kept_kind.len() == abs.classes(),
        2 + sem.len() <= 0x1_0000,
    ensures
        abs.tables(table, eoi, start, sem),
{
    reveal(tabled);
    let n = abs.classes();
    assert forall|s: int, c: int| 2 <= s < 2 + sem.len() && 0 <= c < n implies {
        let t = #[trigger] cell(table, n, s, c);
        if abs.nfa.matched(abs.boundary(sem[s - 2].1, sem[s - 2].0, abs.input_kind[c])) {
            t == 1
        } else {
            abs.target(t, abs.kept_kind[c], abs.next(sem[s - 2].1, sem[s - 2].0, c), sem)
        }
    } by {
        assert(cell_ok(abs, cell(table, n, s, c), sem[s - 2], c, sem));
    }
}

/// The targets of a state's symbols by what they move: each key's state
/// is that of the key's kind and of what the key's instructions lead to.
#[verifier::opaque]
spec fn cache_ok(abs: Abs, by_move: Map<(u8, Vec<Pc>), u16>, sem: Seq<(u8, ISet<Pc>)>) -> bool {
    forall|k: (u8, Vec<Pc>)|
        #[trigger] by_move.contains_key(k) ==> abs.target(by_move[k], k.0, after_move(abs, pcs(k.1@)), sem)
}

/// No target yet.
proof fn lemma_cache_none(abs: Abs, sem: Seq<(u8, ISet<Pc>)>)
    ensures
        cache_ok(abs, Map::<(u8, Vec<Pc>), u16>::empty(), sem),
{
    reveal(cache_ok);
}

// ---------------------------------------------------------------------
// The steps of `subsets`' loops.

/// A state's end-of-input verdict: whether its closure at the input's end
/// holds `Match`.
proof fn lemma_step_verdict(
    abs: Abs,
    cl: Closer<'_>,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    found: Seq<(u8, Vec<Pc>)>,
    i: int,
    m: bool,
    sets: Seq<Pc>,
)
    requires
        tabled(abs, table, eoi, start, sem_of(found), i, 0, i),
        0 <= i < found.len(),
        *cl.nfa == abs.nfa,
        abs.nfa.no_looks(),
        !cl.go_on,
        cl.boundary_ok(found[i].1@, found[i].0, abs.end_kind, 0, m, sets),
    ensures
        tabled(abs, table, eoi.push(m), start, sem_of(found), i, 0, i + 1),
{
    lemma_boundary(abs, cl, found[i].1@, found[i].0, abs.end_kind, m, sets);
    lemma_tabled_verdict(abs, table, eoi, start, sem_of(found), i, m);
}

/// A symbol whose boundary holds `Match`: the accepting state.
proof fn lemma_step_accept(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    found: Seq<(u8, Vec<Pc>)>,
    i: int,
    c: int,
    groups: Seq<u8>,
    closures: Seq<(bool, Vec<Pc>)>,
    g: int,
)
    requires
        tabled(abs, table, eoi, start, sem_of(found), i, c, i + 1),
        0 <= c < abs.classes(),
        0 <= i < found.len(),
        closed(abs, found[i].1@, found[i].0, groups, closures, groups.len() as int),
        0 <= g < groups.len(),
        groups[g] == abs.input_kind[c],
        closures[g].0,
    ensures
        tabled(abs, table.push(ACCEPT), eoi, start, sem_of(found), i, c + 1, i + 1),
{
    reveal(closed);
    assert(bnd(abs, found[i].1@, found[i].0, groups[g], closures[g].0, closures[g].1@));
    lemma_tabled_cell(abs, table, eoi, start, sem_of(found), i, c, ACCEPT);
}

/// A symbol whose move was seen in this row: the state it was given.
proof fn lemma_step_hit(
    abs: Abs,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    found: Seq<(u8, Vec<Pc>)>,
    i: int,
    c: int,
    groups: Seq<u8>,
    closures: Seq<(bool, Vec<Pc>)>,
    g: int,
    moved: Seq<Pc>,
    by_move: Map<(u8, Vec<Pc>), u16>,
    key: (u8, Vec<Pc>),
)
    requires
        tabled(abs, table, eoi, start, sem_of(found), i, c, i + 1),
        0 <= c < abs.classes(),
        0 <= i < found.len(),
        closed(abs, found[i].1@, found[i].0, groups, closures, groups.len() as int),
        0 <= g < groups.len(),
        groups[g] == abs.input_kind[c],
        !closures[g].0,
        moved_upto(abs, closures[g].1@, c, moved, closures[g].1@.len() as int),
        cache_ok(abs, by_move, sem_of(found)),
        by_move.contains_key(key),
        key.0 == abs.kept_kind[c],
        key.1@ == moved,
    ensures
        tabled(abs, table.push(by_move[key]), eoi, start, sem_of(found), i, c + 1, i + 1),
{
    reveal(closed);
    reveal(cache_ok);
    assert(bnd(abs, found[i].1@, found[i].0, groups[g], closures[g].0, closures[g].1@));
    lemma_next(abs, found[i].1@, found[i].0, c, closures[g].1@, moved);
    lemma_tabled_cell(abs, table, eoi, start, sem_of(found), i, c, by_move[key]);
}

/// A symbol whose move is new in this row: the state of what the moved
/// instructions lead to, interned, and remembered for the row.
proof fn lemma_step_miss(
    abs: Abs,
    cl: Closer<'_>,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    found: Seq<(u8, Vec<Pc>)>,
    i: int,
    c: int,
    groups: Seq<u8>,
    closures: Seq<(bool, Vec<Pc>)>,
    g: int,
    moved: Seq<Pc>,
    by_move: Map<(u8, Vec<Pc>), u16>,
    key: (u8, Vec<Pc>),
    extra: Seq<Pc>,
    seeds: Seq<Pc>,
    state: Seq<Pc>,
    id: u16,
    found2: Seq<(u8, Vec<Pc>)>,
    match_pc: Option<usize>,
)
    requires
        tabled(abs, table, eoi, start, sem_of(found), i, c, i + 1),
        0 <= c < abs.classes(),
        0 <= i < found.len(),
        closed(abs, found[i].1@, found[i].0, groups, closures, groups.len() as int),
        0 <= g < groups.len(),
        groups[g] == abs.input_kind[c],
        !closures[g].0,
        moved_upto(abs, closures[g].1@, c, moved, closures[g].1@.len() as int),
        cache_ok(abs, by_move, sem_of(found)),
        key.0 == abs.kept_kind[c],
        key.1@ == moved,
        *cl.nfa == abs.nfa,
        abs.extra == pcs(extra),
        seeds == moved + extra,
        cl.splits_ok(seeds, state),
        match_ok(abs.nfa, match_pc),
        interned(id, key.0, state, found2, match_pc),
        grown(found, found2),
    ensures
        tabled(abs, table.push(id), eoi, start, sem_of(found2), i, c + 1, i + 1),
        cache_ok(abs, by_move.insert(key, id), sem_of(found2)),
{
    reveal(closed);
    reveal(cache_ok);
    reveal(Closer::splits_ok);
    let sem = sem_of(found);
    let sem2 = sem_of(found2);
    lemma_sem_grown(found, found2);
    assert(bnd(abs, found[i].1@, found[i].0, groups[g], closures[g].0, closures[g].1@));
    lemma_next(abs, found[i].1@, found[i].0, c, closures[g].1@, moved);
    lemma_pcs_add(moved, extra);
    lemma_interned(abs, id, key.0, state, found2, match_pc);
    assert(pcs(state) =~= after_move(abs, pcs(moved)));
    // The row so far, among the states as they are now.
    lemma_tabled_grown(abs, table, eoi, start, sem, sem2, i, c, i + 1);
    assert(sem2[i] == sem[i]);
    lemma_tabled_cell(abs, table, eoi, start, sem2, i, c, id);
    // The row's targets by move, with this one.
    assert forall|k: (u8, Vec<Pc>)| #[trigger] by_move.insert(key, id).contains_key(k) implies abs.target(
        by_move.insert(key, id)[k],
        k.0,
        after_move(abs, pcs(k.1@)),
        sem2,
    ) by {
        if k != key {
            assert(by_move.contains_key(k));
            lemma_target_grown(abs, by_move[k], k.0, after_move(abs, pcs(k.1@)), sem, sem2);
        }
    }
}

/// What the construction's tables are made from, against the
/// specification's ([`abs_of`]): the NFA, each instruction's set and each
/// set's classes, each class's kind kept, each class's group among the
/// kinds read (`groups`), the extra seeds, the `Match` instruction, the
/// kind at the input's end, and the number of classes.
spec fn linked(
    abs: Abs,
    nfa: Nfa,
    set_of: Seq<u32>,
    holds: Seq<[u64; 4]>,
    kept_kind: Seq<u8>,
    groups: Seq<u8>,
    group_of: Seq<usize>,
    extra: Seq<Pc>,
    match_pc: Option<usize>,
    end_kind: u8,
    n: int,
) -> bool {
    &&& abs.nfa == nfa
    &&& abs.nfa.no_looks()
    &&& abs.set_of == set_of
    &&& abs.holds == holds
    &&& abs.kept_kind == kept_kind
    &&& abs.end_kind == end_kind
    &&& abs.classes() == n
    &&& 1 <= n <= MAX_CLASSES
    &&& kept_kind.len() == n
    &&& group_of.len() == n
    &&& forall|c: int|
        0 <= c < n ==> (#[trigger] group_of[c] as int) < groups.len() && groups[group_of[c] as int]
            == abs.input_kind[c]
    &&& abs.extra == pcs(extra)
    &&& match_ok(nfa, match_pc)
}

/// What `construct` has gathered from the first `n` instructions: each
/// set instruction's entry of `set_of` is the index in `sets` of its
/// intervals; the needs cover each assertion; each key of the map of sets
/// is the set at its index; and, for an NFA that passed its validator,
/// every set gathered is in order.
spec fn gathered(
    nfa: Nfa,
    n: int,
    set_of: Seq<u32>,
    sets: Seq<&[(u32, u32)]>,
    ids: Map<&[(u32, u32)], u32>,
    needs: Needs,
) -> bool {
    &&& forall|i: int|
        0 <= i < n ==> match #[trigger] nfa.insts@[i] {
            Inst::Set { first, len, .. } => (set_of[i] as int) < sets.len() && sets[set_of[i] as int]@
                == nfa.spec_set(first, len),
            Inst::Assert(a, _) => needs.covers(a),
            _ => true,
        }
    &&& forall|k: &[(u32, u32)]|
        #[trigger] ids.contains_key(k) ==> (ids[k] as int) < sets.len() && sets[ids[k] as int] == k
    &&& nfa.wf() ==> forall|j: int| 0 <= j < sets.len() ==> ordered(#[trigger] sets[j]@)
}

/// What `construct` hands on, once every instruction is read: the sets'
/// indices, needs that cover the assertions, and sets in order.
proof fn lemma_gathered(
    nfa: Nfa,
    set_of: Seq<u32>,
    sets: Seq<&[(u32, u32)]>,
    ids: Map<&[(u32, u32)], u32>,
    needs: Needs,
)
    requires
        nfa.wf(),
        set_of.len() == nfa.insts@.len(),
        gathered(nfa, nfa.insts@.len() as int, set_of, sets, ids, needs),
    ensures
        set_of_ok(nfa, set_of, views(sets)),
        needs_cover(nfa, needs),
        all_ordered(views(sets)),
{
    assert forall|p: Pc| nfa.has(p) implies match #[trigger] nfa.insts@[p as int] {
        Inst::Set { first, len, .. } => (set_of[p as int] as int) < views(sets).len() && views(
            sets,
        )[set_of[p as int] as int] == nfa.spec_set(first, len),
        _ => true,
    } by {}
}

} // verus!

// ---------------------------------------------------------------------------
// Minimisation (Valmari and Lehtinen, 2008).

/// The element at `i` of `v`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some <==> (i as int) < v@.len(),
        r matches Some(x) ==> x == v@[i as int],
))]
fn at(v: &[u32], i: u32) -> Option<u32> {
    v.get(i as usize).copied()
}

/// Sets the element at `i` of `v`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some <==> (i as int) < old(v)@.len(),
        r is Some ==> final(v)@ == old(v)@.update(i as int, x),
        r is None ==> final(v)@ == old(v)@,
))]
fn put(v: &mut [u32], i: u32, x: u32) -> Option<()> {
    *v.get_mut(i as usize)? = x;
    Some(())
}

/// A refinable partition of `0..n`: the elements of set s are
/// `elems[first[s]..past[s]]`, its marked ones first. Every access is
/// checked; a failure (a bug) ends the minimisation, never in a panic.
// Verus (P3b): what the proof keeps of it (`Partition::wf`) is only what
// the arithmetic and the loops need: its sets are numbered below the
// length of `first`, so a loop over the sets ends, and it has at most
// `u32::MAX` elements, so a set's count of marked elements, below its
// position in `elems`, can take one more.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Partition {
    elems: Vec<u32>,
    loc: Vec<u32>,
    set_of: Vec<u32>,
    first: Vec<u32>,
    past: Vec<u32>,
    marked: Vec<u32>,
    touched: Vec<u32>,
    sets: u32,
}

impl Partition {
    /// One set of all `n` elements.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            r.elems@.len() == n,
            r.first@.len() == if n == 0 { 1 } else { n as int },
            r.sets == if n == 0 { 0u32 } else { 1u32 },
            // (P4)
            r@.fresh(n as int),
    ))]
    fn new(n: u32) -> Self {
        let len = n as usize;
        Self {
            elems: (0..n).collect(),
            loc: (0..n).collect(),
            set_of: vec![0; len],
            first: vec![0; len.max(1)],
            past: {
                let mut p = vec![0; len.max(1)];
                if let Some(x) = p.first_mut() {
                    *x = n;
                }
                p
            },
            marked: vec![0; len.max(1)],
            touched: Vec::new(),
            sets: u32::from(n > 0),
        }
    }

    /// Marks element `e` (once; a second mark before a split is ignored).
    // Verus (P3b): `m + 1` cannot overflow: `m` is at most `j`, the index
    // of an element, below their number, at most `u32::MAX`.
    // (P4): of a partition (`Part::inv`) it makes `Part::mark`'s, which is
    // a partition with the same sets, `e` marked and no other mark changed
    // (`lemma_mark`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(self).sets == old(self).sets,
            // (P4)
            old(self)@.inv() && r is Some ==> {
                &&& (e as int) < old(self)@.n()
                &&& final(self)@ == old(self)@.mark(e as int)
                &&& final(self)@.inv()
                &&& final(self)@.set_of == old(self)@.set_of
                &&& final(self)@.marks() == old(self)@.marks().update(e as int, true)
            },
    ))]
    fn mark(&mut self, e: u32) -> Option<()> {
        let s = at(&self.set_of, e)?;
        let i = at(&self.loc, e)?;
        let m = at(&self.marked, s)?;
        let j = at(&self.first, s)?.checked_add(m)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if self@.inv() {
                lemma_bounds(self@);
                lemma_mark(self@, e as int);
            }
        }
        if i < j {
            return Some(());
        }
        let other = at(&self.elems, j)?;
        put(&mut self.elems, i, other)?;
        put(&mut self.loc, other, i)?;
        put(&mut self.elems, j, e)?;
        put(&mut self.loc, e, j)?;
        if m == 0 {
            self.touched.push(s);
        }
        put(&mut self.marked, s, m + 1)
    }

    /// Splits every set with marked elements into its marked and unmarked
    /// parts, the smaller part becoming a new set; clears the marks.
    // Verus (P3b): each iteration takes a set off `touched`, which nothing
    // here pushes to; a new set is numbered `sets` only once `first` has
    // been written at that index, so `sets` stays within its length.
    // (P4): of a partition (`Part::inv`) it makes the partition's split by
    // its marks (`split_of`), with no mark left. Each iteration makes
    // `Part::cut`'s of the partition at its start (`cur`), which keeps
    // where the loop stands against the partition it began with
    // (`split_mid`, `lemma_cut`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(self).sets >= old(self).sets,
            // (P4)
            old(self)@.inv() && r is Some ==> {
                &&& final(self)@.inv()
                &&& final(self)@.unmarked()
                &&& split_of(old(self)@.set_of, old(self)@.marks(), old(self)@.sets, final(self)@.set_of)
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn split(&mut self) -> Option<()> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost mut cur = self@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if before@.inv() {
                lemma_split_start(before@);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.same(&before),
                self.sets >= before.sets,
                cur == self@,
                before@.inv() ==> split_mid(cur, before@),
            decreases self.touched@.len(),
        ))]
        while let Some(s) = self.touched.pop() {
            let (f, p, m) = (
                at(&self.first, s)?,
                at(&self.past, s)?,
                at(&self.marked, s)?,
            );
            let j = f.checked_add(m)?;
            if j == p {
                // Verus (P4): the partition after the `put` below, named
                // before it.
                #[cfg(verus_keep_ghost)]
                proof! {
                    let ghost next = Part { marked: self@.marked.update(s as int, 0), ..self@ };
                    if before@.inv() {
                        lemma_cut(cur, before@);
                        assert(next == cur.pop().cut(s as int));
                    }
                    cur = next;
                }
                put(&mut self.marked, s, 0)?;
                continue;
            }
            let z = self.sets;
            if m <= p.checked_sub(j)? {
                put(&mut self.first, z, f)?;
                put(&mut self.past, z, j)?;
                put(&mut self.first, s, j)?;
            } else {
                put(&mut self.past, z, p)?;
                put(&mut self.first, z, j)?;
                put(&mut self.past, s, j)?;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mid = self@;
                let ghost lo = self.first@[z as int] as int;
                let ghost hi = self.past@[z as int] as int;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if before@.inv() {
                    lemma_cut(cur, before@);
                    assert(lo <= hi);
                    assert(mid.set_of =~= relabel(mid.loc, mid.set_of, lo, lo, z));
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    self.same(&before),
                    self.sets >= before.sets,
                    (z as int) < self.first@.len(),
                    self@ == (Part { set_of: self@.set_of, ..mid }),
                    before@.inv() ==> lo <= i <= hi && self@.set_of == relabel(mid.loc, mid.set_of, lo, i as int, z),
            ))]
            for i in at(&self.first, z)?..at(&self.past, z)? {
                let e = at(&self.elems, i)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    if before@.inv() {
                        lemma_relabel_step(cur, mid.set_of, lo, i as int, z);
                    }
                }
                put(&mut self.set_of, e, z)?;
            }
            put(&mut self.marked, s, 0)?;
            put(&mut self.marked, z, 0)?;
            self.sets = z.checked_add(1)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if before@.inv() {
                    assert(self@ == cur.pop().cut(s as int));
                }
                cur = self@;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if before@.inv() {
                lemma_split_end(cur, before@);
            }
        }
        Some(())
    }
}

/// Minimises a complete DFA (`table[q * stride + s]`, `eoi[q * width + b]`)
/// whose state 0 is the dead state and, for a search, state 1 the accept
/// state, into one whose states 0 (and 1) are their blocks; the other
/// blocks are numbered in the order of their first state. For a pass
/// (`pass`), bit [`OUT`] of an entry is the transition's output, kept, and
/// the rest the target. The first partition puts together the states with
/// the same outputs: the end-of-input verdicts for every pattern of bits
/// and, for a pass, every transition's output (a Mealy machine's
/// minimisation is Moore's from that partition). `None` if an access fails
/// (a bug).
// Verus (P3b): panic-free, overflow-free and terminating, and no larger
// than it was: q blocks, at most the n states, give q rows. The loops of
// the refinement end because a partition's sets are numbered below the
// fixed length of its `first` (`Partition::wf`), every access being
// checked; the blocks given an id are counted (`count_ne`), at most one
// per block, so the rows' lengths cannot overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= 64,
        stride <= MAX_CLASSES * 64,
        eoi@.len() <= MAX_STATE_IDS * width,
    ensures
        r matches Some(x) ==> exists|q: nat| x.0@.len() == q * stride
            && x.1@.len() == #[trigger] (q * width) && q * width <= eoi@.len(),
        // (P4): the minimised tables of a search that reads no lookaround
        // compute, on every string of symbols, the verdict of the tables
        // given (`docs/VERIFICATION.md`, P4): the refinement ends with a
        // congruence (`blocks_refining`, `lemma_blocks_refined`), whose blocks' rows
        // compute the same verdicts (`lemma_quotient_run`). The map that
        // numbers the states' outputs is trusted to be a map
        // (`trusted.rs`, `Entry::or_insert`, `axiom_vec_u64_ord`).
        r matches Some(x) ==> minimised(
            pass,
            width,
            table@,
            eoi@,
            stride as int,
            start,
            x.0@,
            x.1@,
            x.2,
        ),
))]
#[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn minimise_table(
    table: &[u16],
    eoi: &[bool],
    stride: usize,
    width: usize,
    start: u16,
    pass: bool,
) -> Option<(Vec<u16>, Vec<bool>, u16)> {
    let mask: u16 = if pass { !OUT } else { u16::MAX };
    let states = eoi.len().checked_div(width)?;
    let n = u32::try_from(states).ok()?;
    let m = u32::try_from(table.len()).ok()?;
    let k = u32::try_from(stride).ok()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_consts();
        lemma_div_le(eoi@.len() as nat, width as nat);
        lemma_div_bound(eoi@.len() as nat, MAX_STATE_IDS as nat, width as nat);
    }
    if n < 2 - u32::from(pass) || k == 0 || n.checked_mul(k)? != m || states * width != eoi.len() {
        return None;
    }
    // Verus (P4): `live`, the case the claim is of: a search that reads no
    // lookaround, its tables closed. Then every entry is its target (the
    // mask keeps all of it), a state's verdict is one `eoi` (`frame`), and
    // its outputs are that verdict.
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost live = !pass && width == 1 && tables_closed(table@, eoi@, stride as int, start);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_frame(table@, eoi@, stride as int, start, n as int, k as int, width as int);
            crate::trusted::axiom_vec_u64_ord();
        }
    }
    // The states, split by their outputs.
    // Verus (P4): the states numbered alike have one verdict (`outs_ok`):
    // a state's key says its verdict (`key_true`), and the map numbers two
    // keys alike only if they are one key.
    let words = (width + if pass { stride } else { 0 }).div_ceil(64);
    let mut by_outputs: BTreeMap<Vec<u64>, u32> = BTreeMap::new();
    let mut outputs: Vec<u32> = Vec::with_capacity(states);
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_outs_init(by_outputs@, outputs@, eoi@);
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            width <= 64,
            stride <= MAX_CLASSES * 64,
            states == n,
            k == stride,
            states * width == eoi@.len(),
            n * k == table@.len(),
            eoi@.len() <= usize::MAX,
            table@.len() <= usize::MAX,
            it.seq().len() == states,
            q == it.index(),
            // (P4)
            live ==> !pass && width == 1 && vstd::laws_cmp::obeys_cmp::<Vec<u64>>(),
            live ==> outs_ok(by_outputs@, outputs@, eoi@, q as int),
    ))]
    for q in 0..states {
        let mut key = vec![0u64; words];
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_consts();
            lemma_row_within(q as nat, states as nat, width as nat);
            lemma_row_within(q as nat, states as nat, stride as nat);
        }
        let ends = eoi.get(q * width..(q + 1) * width)?;
        let row = table.get(q * stride..(q + 1) * stride)?;
        // Verus (P3b): the index counted by hand, where it was
        // `enumerate().filter(..)`, which this Verus's vstd does not
        // specify (here and for the outputs below).
        let mut i = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                i == it.index(),
                it.seq().len() == ends@.len(),
                // (P4)
                forall|j: int| 0 <= j < it.seq().len() ==> *(#[trigger] it.seq()[j]) == ends@[j],
                key@.len() == words,
                live && i == 0 ==> forall|j: int| 0 <= j < key@.len() ==> key@[j] == 0,
                live && i == 1 ==> key_true(key@) == ends@[0],
        ))]
        for &e in ends {
            if e {
                *key.get_mut(i / 64)? |= 1 << (i % 64);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(0u64 | (1u64 << 0u64) != 0) by (bit_vector);
                }
            }
            i += 1;
        }
        if pass {
            let mut s = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    s == it.index(),
                    it.seq().len() == row@.len(),
                    row@.len() == stride,
            ))]
            for &t in row {
                if t & OUT != 0 {
                    let i = width + s;
                    *key.get_mut(i / 64)? |= 1 << (i % 64);
                }
                s += 1;
            }
        }
        let next = u32::try_from(by_outputs.len()).ok()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m0 = by_outputs@;
            let ghost o0 = outputs@;
            let ghost key0 = key;
        }
        outputs.push(*by_outputs.entry(key).or_insert(next));
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                assert(key_true(key0@) == eoi@[q as int]);
                lemma_outs_step(m0, by_outputs@, o0, outputs@, key0, next, eoi@, q as int);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_outs_end(by_outputs@, outputs@, eoi@);
        }
    }
    // Verus (P4): the first partition's blocks have one verdict each
    // (`same_eoi`): each run of states numbered alike is split off the
    // rest (`runs_ok`), whatever the order of the runs, and every state is
    // in a run, `order` being the states in another order.
    let mut blocks = Partition::new(n);
    let mut order: Vec<u32> = (0..n).collect();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost order0 = order@; }
    order.sort_by_key(|&q| outputs.get(q as usize).copied());
    // Verus (P3b): the runs of equal outputs by a loop, where they were
    // `order.chunk_by(..)`, which this Verus's vstd does not specify.
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost b0 = blocks; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_new(blocks@, n as int);
            lemma_runs_init(order@, blocks.set_of@, eoi@);
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= order@.len(),
            blocks.wf(),
            blocks.same(&b0),
            blocks.sets >= b0.sets,
            // (P4)
            live ==> outputs@.len() == eoi@.len() && eoi@.len() == n,
            live ==> forall|p: int, q: int|
                0 <= p < eoi@.len() && 0 <= q < eoi@.len() && #[trigger] outputs@[p] == #[trigger] outputs@[q]
                    ==> eoi@[p] == eoi@[q],
            live ==> blocks@.inv() && blocks@.unmarked() && blocks@.n() == n,
            live ==> runs_ok(order@, i as int, blocks.set_of@, eoi@),
        decreases order@.len() - i,
    ))]
    while i < order.len() {
        let o = outputs.get(order[i] as usize);
        let mut j = i + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < j <= order@.len(),
                // (P4)
                forall|a: int| i <= a < j ==> same_out(outputs@, (#[trigger] order@[a]) as int, order@[i as int] as int),
            decreases order@.len() - j,
        ))]
        while j < order.len() && outputs.get(order[j] as usize) == o {
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bs0 = blocks.set_of@;
            let ghost sets0 = blocks.sets as int;
            let ghost mut seen = i as int;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_unmarked(blocks@);
                lemma_bounds(blocks@);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                blocks.wf(),
                blocks.same(&b0),
                blocks.sets >= b0.sets,
                // (P4)
                it.seq().len() == j - i,
                forall|a: int| 0 <= a < it.seq().len() ==> *(#[trigger] it.seq()[a]) == order@[i + a],
                live ==> seen == i + it.index(),
                live ==> blocks@.inv() && blocks.set_of@ == bs0 && blocks.sets == sets0 && blocks@.n() == n,
                live ==> forall|a: int| i <= a < seen ==> (#[trigger] order@[a] as int) < n,
                live ==> forall|x: int|
                    0 <= x < n ==> (#[trigger] blocks@.marks()[x] <==> in_run(order@, i as int, seen, x)),
        ))]
        for &q in &order[i..j] {
            blocks.mark(q)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if live {
                    assert forall|x: int| 0 <= x < n implies (#[trigger] blocks@.marks()[x] <==> in_run(
                        order@,
                        i as int,
                        seen + 1,
                        x,
                    )) by {
                        lemma_in_run_step(order@, i as int, seen, x);
                    }
                    seen = seen + 1;
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost marks = blocks@.marks(); }
        blocks.split()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                assert forall|a: int| i <= a < j implies (#[trigger] order@[a] as int) < eoi@.len() && outputs@[order@[a] as int]
                    == outputs@[order@[i as int] as int] by {
                    assert(same_out(outputs@, order@[a] as int, order@[i as int] as int));
                    assert((order@[i as int] as int) < n);
                }
                lemma_runs_step(order@, i as int, j as int, bs0, marks, sets0, blocks.set_of@, eoi@, outputs@);
            }
        }
        i = j;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_runs_end(order@, order0, blocks.set_of@, eoi@);
        }
    }
    // The transitions t = q·k + c ("cords"), grouped by symbol: symbol
    // c's at positions c·n to (c + 1)·n.
    // Verus (P4): which is a partition of the transitions by their symbols
    // (`cords_mid`, `lemma_cords_end`).
    let mut cords = Partition::new(m);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost c0 = cords; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_cords_start(cords@, n as int, k as int);
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            cords.wf(),
            cords.same(&c0),
            cords.sets == c0.sets,
            // (P4)
            it.seq().len() == k,
            c == it.index(),
            live ==> cords_mid(cords@, n as int, k as int, c as int, 0),
    ))]
    for c in 0..k {
        #[cfg_attr(verus_keep_ghost, verus_spec(it2 =>
            invariant
                cords.wf(),
                cords.same(&c0),
                cords.sets == c0.sets,
                // (P4)
                it2.seq().len() == n,
                q == it2.index(),
                live ==> cords_mid(cords@, n as int, k as int, c as int, q as int),
        ))]
        for q in 0..n {
            let t = q.checked_mul(k)?.checked_add(c)?;
            let pos = c.checked_mul(n)?.checked_add(q)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost p0 = cords@; }
            put(&mut cords.elems, pos, t)?;
            put(&mut cords.loc, t, pos)?;
            put(&mut cords.set_of, t, c)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if live {
                    lemma_cords_put(p0, cords@, n as int, k as int, c as int, q as int);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost p0 = cords@; }
        put(&mut cords.first, c, c.checked_mul(n)?)?;
        put(&mut cords.past, c, c.checked_add(1)?.checked_mul(n)?)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_cords_row(p0, cords@, n as int, k as int, c as int);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { lemma_symbols_within(n as nat, k as nat); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost p0 = cords@; }
    cords.sets = k;
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_cords_end(p0, cords@, n as int, k as int);
            assert(cords@.set_of == cords.set_of@);
        }
    }
    // The transitions into each state.
    // Verus (P3b): a transition's target written inline, where it was a
    // closure `target`: its bound, which `+ 1` needs, would have to be
    // stated on it, and an attribute on a closure bound by `let` is
    // unstable Rust.
    // (P4): a counting sort of the transitions by their targets: counted
    // (`counted`), the counts summed (`summed`), each transition placed in
    // its slot (`placed`); so `incoming[offs[q]..offs[q + 1]]` are the
    // transitions into state q, all of them (`incoming_ok`).
    let mut offs = vec![0u32; states + 1];
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_counted_init(table@, n as int, offs@);
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            offs@.len() == states + 1,
            // (P4)
            it.seq().len() == table@.len(),
            forall|j: int| 0 <= j < it.seq().len() ==> *(#[trigger] it.seq()[j]) == table@[j],
            live ==> frame(table@, eoi@, stride as int, n as int, k as int) && mask == u16::MAX,
            live ==> counted(table@, n as int, offs@, it.index() as int),
    ))]
    for &h in table {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost offs0 = offs@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(h & 0xffffu16 == h) by (bit_vector);
        }
        let slot = offs.get_mut(usize::from(h & mask) + 1)?;
        *slot = slot.checked_add(1)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_counted_step(table@, n as int, offs0, offs@, it.index() as int);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_summed_init(table@, n as int, offs@);
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            states == n,
            offs@.len() == states + 1,
            it.seq().len() == states,
            i == 1 + it.index(),
            // (P4)
            live ==> summed(table@, n as int, offs@, i as int),
    ))]
    for i in 1..offs.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost offs0 = offs@; }
        let prev = *offs.get(i - 1)?;
        let slot = offs.get_mut(i)?;
        *slot = slot.checked_add(prev)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_summed_step(table@, n as int, offs0, offs@, i as int);
            }
        }
    }
    let mut fill = offs.clone();
    let mut incoming = vec![0u32; m as usize];
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_placed_init(table@, n as int, offs@, fill@, incoming@);
        }
    }
    let mut t = 0usize;
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            t == it.index(),
            it.seq().len() == table@.len(),
            table@.len() <= usize::MAX,
            // (P4)
            forall|j: int| 0 <= j < it.seq().len() ==> *(#[trigger] it.seq()[j]) == table@[j],
            live ==> frame(table@, eoi@, stride as int, n as int, k as int) && mask == u16::MAX,
            live ==> placed(table@, n as int, offs@, fill@, incoming@, t as int),
    ))]
    for &h in table {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost fill0 = fill@;
            let ghost inc0 = incoming@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(h & 0xffffu16 == h) by (bit_vector);
        }
        let slot = fill.get_mut(usize::from(h & mask))?;
        put(&mut incoming, *slot, u32::try_from(t).ok()?)?;
        *slot = slot.checked_add(1)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_placed_step(table@, n as int, offs@, fill0, fill@, inc0, incoming@, t as int);
            }
        }
        t += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_placed_end(table@, n as int, offs@, fill@, incoming@);
        }
    }
    // Hopcroft's refinement: each cord splits the blocks by the states
    // it leaves; each new block splits the cords by the transitions into
    // it. Block 0 is never a splitter: the other blocks of the first
    // partition stand for it (for complete deterministic transitions, a
    // partition stable for all blocks but one is stable for that one).
    // Verus (P3b): `c` runs up to the cords' sets, `b` up to the blocks',
    // each numbered below its partition's fixed length of `first`.
    // (P4): the refinement's invariant (`blocks_refining`) holds of two ghost
    // partitions: `gs`, of the states, cut by each block used
    // (`block_g`), and `hs`, of the transitions, cut by each cord used
    // (`cord_h`). A cord's step marks the sources of its transitions
    // (`sources`), a block's the transitions into its states (`into`).
    // With every block and every cord used, the blocks are a congruence
    // (`lemma_blocks_refined`).
    let (mut b, mut c) = (1u32, 0u32);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut gs = zeros(n as int);
        let ghost mut hs = zeros(n as int * k as int);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_bounds(blocks@);
            lemma_refining_init(table@, n as int, k as int, blocks.set_of@, cords.set_of@);
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k > 0,
            blocks.wf(),
            blocks.same(&b0),
            cords.wf(),
            cords.same(&c0),
            c <= cords.sets,
            b <= blocks.first@.len(),
            // (P4)
            live ==> frame(table@, eoi@, stride as int, n as int, k as int),
            live ==> incoming_ok(table@, n as int, offs@, incoming@),
            live ==> blocks@.inv() && blocks@.unmarked() && blocks@.n() == n,
            live ==> cords@.inv() && cords@.unmarked() && cords@.n() == n * k,
            live ==> blocks_refining(
                table@,
                n as int,
                k as int,
                blocks.set_of@,
                cords.set_of@,
                gs,
                hs,
                b as int,
                c as int,
            ),
            live ==> same_eoi(blocks.set_of@, eoi@),
            live ==> 1 <= b <= blocks.sets && 1 <= cords.sets && (c == 0 || b == blocks.sets),
        decreases cords.first@.len() - c,
    ))]
    while c < cords.sets {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost lo = cords.first@[c as int] as int;
            let ghost hi = cords.past@[c as int] as int;
            let ghost bs0 = blocks.set_of@;
            let ghost bsets0 = blocks.sets as int;
            let ghost mut seen = lo;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_set_range(cords@, c as int);
                lemma_unmarked(blocks@);
                lemma_bounds(blocks@);
                lemma_bounds(cords@);
            }
        }
        #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                k > 0,
                blocks.wf(),
                blocks.same(&b0),
                // (P4)
                live ==> it.seq().len() == hi - lo && i == lo + it.index() && seen == lo + it.index(),
                live ==> blocks@.inv() && blocks.set_of@ == bs0 && blocks.sets == bsets0 && blocks@.n() == n,
                live ==> forall|q: int|
                    0 <= q < n ==> (#[trigger] blocks@.marks()[q] <==> sources(cords.elems@, k as int, lo, seen, q)),
        ))]
        for i in at(&cords.first, c)?..at(&cords.past, c)? {
            let t = at(&cords.elems, i)?;
            blocks.mark(t / k)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if live {
                    assert forall|q: int| 0 <= q < n implies (#[trigger] blocks@.marks()[q] <==> sources(
                        cords.elems@,
                        k as int,
                        lo,
                        seen + 1,
                        q,
                    )) by {
                        lemma_sources_step(cords.elems@, k as int, lo, seen, q);
                    }
                    seen = seen + 1;
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost marks = blocks@.marks(); }
        blocks.split()?;
        c += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            if live {
                lemma_sources_end(cords@, n as int, k as int, c as int - 1, marks);
                lemma_cord_step(
                    table@,
                    n as int,
                    k as int,
                    bs0,
                    cords.set_of@,
                    gs,
                    hs,
                    b as int,
                    c as int - 1,
                    marks,
                    bsets0,
                    blocks.set_of@,
                );
                lemma_same_eoi_split(bs0, marks, bsets0, blocks.set_of@, eoi@);
                hs = cord_h(hs, cords.set_of@, c as int - 1);
            }
        }
        #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                blocks.wf(),
                blocks.same(&b0),
                cords.wf(),
                cords.same(&c0),
                c <= cords.sets,
                b <= blocks.first@.len(),
                // (P4)
                live ==> frame(table@, eoi@, stride as int, n as int, k as int),
                live ==> incoming_ok(table@, n as int, offs@, incoming@),
                live ==> blocks@.inv() && blocks@.unmarked() && blocks@.n() == n,
                live ==> cords@.inv() && cords@.unmarked() && cords@.n() == n * k,
                live ==> blocks_refining(
                    table@,
                    n as int,
                    k as int,
                    blocks.set_of@,
                    cords.set_of@,
                    gs,
                    hs,
                    b as int,
                    c as int,
                ),
                live ==> same_eoi(blocks.set_of@, eoi@),
                live ==> 1 <= b <= blocks.sets && 1 <= cords.sets,
            decreases blocks.first@.len() - b,
        ))]
        while b < blocks.sets {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost lo = blocks.first@[b as int] as int;
                let ghost hi = blocks.past@[b as int] as int;
                let ghost cs0 = cords.set_of@;
                let ghost csets0 = cords.sets as int;
                let ghost mut seen = lo;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if live {
                    lemma_set_range(blocks@, b as int);
                    lemma_unmarked(cords@);
                    lemma_bounds(cords@);
                    lemma_bounds(blocks@);
                }
            }
            #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    cords.wf(),
                    cords.same(&c0),
                    c <= cords.sets,
                    // (P4)
                    live ==> frame(table@, eoi@, stride as int, n as int, k as int),
                    live ==> incoming_ok(table@, n as int, offs@, incoming@),
                    live ==> blocks@.inv() && blocks@.n() == n && b < blocks.sets && lo == blocks.first@[b as int]
                        && hi == blocks.past@[b as int],
                    live ==> it.seq().len() == hi - lo && i == lo + it.index() && seen == lo + it.index(),
                    live ==> cords@.inv() && cords.set_of@ == cs0 && cords.sets == csets0 && cords@.n() == n * k,
                    live ==> forall|t: int|
                        0 <= t < n * k ==> (#[trigger] cords@.marks()[t] <==> into(
                            table@,
                            blocks.elems@,
                            lo,
                            seen,
                            t,
                        )),
            ))]
            for i in at(&blocks.first, b)?..at(&blocks.past, b)? {
                let q = at(&blocks.elems, i)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost jlo = offs@[q as int] as int;
                    let ghost jhi = offs@[q as int + 1] as int;
                    let ghost mut jseen = jlo;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if live {
                        lemma_member(blocks@, b as int, i as int);
                        lemma_slots(table@, n as int, offs@, incoming@, q as int);
                    }
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(it2 =>
                    invariant
                        cords.wf(),
                        cords.same(&c0),
                        c <= cords.sets,
                        // (P4)
                        live ==> it2.seq().len() == jhi - jlo && j == jlo + it2.index() && jseen == jlo + it2.index(),
                        live ==> cords@.inv() && cords.set_of@ == cs0 && cords.sets == csets0 && cords@.n() == n * k,
                        live ==> forall|t: int|
                            0 <= t < n * k ==> (#[trigger] cords@.marks()[t] <==> into(
                                table@,
                                blocks.elems@,
                                lo,
                                seen,
                                t,
                            ) || from_slots(incoming@, jlo, jseen, t)),
                ))]
                for j in at(&offs, q)?..at(&offs, q.checked_add(1)?)? {
                    cords.mark(at(&incoming, j)?)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if live {
                            assert forall|t: int| 0 <= t < n * k implies (#[trigger] cords@.marks()[t] <==> into(
                                table@,
                                blocks.elems@,
                                lo,
                                seen,
                                t,
                            ) || from_slots(incoming@, jlo, jseen + 1, t)) by {
                                lemma_from_slots_step(incoming@, jlo, jseen, t);
                            }
                            jseen = jseen + 1;
                        }
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if live {
                        assert forall|t: int| 0 <= t < n * k implies (#[trigger] cords@.marks()[t] <==> into(
                            table@,
                            blocks.elems@,
                            lo,
                            seen + 1,
                            t,
                        )) by {
                            lemma_into_step(table@, n as int, offs@, incoming@, blocks.elems@, lo, seen, t);
                        }
                        seen = seen + 1;
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost marks = cords@.marks(); }
            cords.split()?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if live {
                    lemma_into_end(blocks@, table@, n as int, k as int, b as int, marks);
                    lemma_block_step(
                        table@,
                        n as int,
                        k as int,
                        blocks.set_of@,
                        cs0,
                        gs,
                        hs,
                        b as int,
                        c as int,
                        marks,
                        csets0,
                        cords.set_of@,
                    );
                    gs = block_g(gs, blocks.set_of@, b as int);
                }
            }
            b += 1;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            lemma_bounds(blocks@);
            lemma_bounds(cords@);
            lemma_blocks_refined(
                table@,
                eoi@,
                stride as int,
                start,
                blocks.set_of@,
                cords.set_of@,
                gs,
                hs,
                b as int,
                c as int,
            );
        }
    }
    // The blocks as states: dead (and accept) first.
    // Verus (P4): for `live`, the blocks of a congruence, numbered with the
    // dead state's block 0 and the accepting state's 1, each row its
    // block's first state's with every entry renumbered, compute the
    // verdicts of the tables given (`lemma_quotient_run`).
    let mut id = vec![u32::MAX; blocks.sets as usize];
    #[cfg(verus_keep_ghost)]
    proof! { lemma_count_ne_none(id@, u32::MAX); }
    let mut reps: Vec<u32> = vec![u32::from(DEAD)];
    let dead = at(&blocks.set_of, u32::from(DEAD))?;
    #[cfg(verus_keep_ghost)]
    proof! { if (dead as int) < id@.len() { lemma_count_ne_update(id@, u32::MAX, dead as int, 0); } }
    put(&mut id, dead, 0)?;
    if !pass {
        let accept = at(&blocks.set_of, u32::from(ACCEPT))?;
        if at(&id, accept)? != u32::MAX {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_count_ne_update(id@, u32::MAX, accept as int, 1); }
        put(&mut id, accept, 1)?;
        reps.push(u32::from(ACCEPT));
    }
    #[cfg(verus_keep_ghost)]
    proof! { lemma_ids_init(blocks.set_of@, id@, reps@, pass); }
    // Verus (P3b): one representative per block given an id.
    // (P4): a block's id is the index of a state of the block, and every
    // state before `q` is in a block with an id (`block_ids_ok`). The loop is
    // verified on its own, from its invariant alone.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            reps@.len() == count_ne(id@, u32::MAX),
            id@.len() == blocks.sets,
            block_ids_ok(blocks.set_of@, id@, reps@, q as int, pass),
    ))]
    for q in 0..n {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id0 = id@;
            let ghost reps0 = reps@;
        }
        let bl = at(&blocks.set_of, q)?;
        if at(&id, bl)? == u32::MAX {
            #[cfg(verus_keep_ghost)]
            proof! { lemma_count_ne_lt(id@, u32::MAX, bl as int); }
            let r = u32::try_from(reps.len()).ok()?;
            #[cfg(verus_keep_ghost)]
            proof! { lemma_count_ne_update(id@, u32::MAX, bl as int, r); }
            put(&mut id, bl, r)?;
            reps.push(q);
        }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_ids_step(blocks.set_of@, id0, reps0, id@, reps@, q as int, pass); }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_count_ne_le(id@, u32::MAX);
        lemma_rows_within(reps@.len(), n as nat, stride as nat, width as nat);
    }
    // Verus (P4): the closure in a block, which is where an attribute may
    // stand, for its specification: the id of the entry's block.
    let new_id = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                r matches Some(x) ==> ((q & mask) as int) < blocks.set_of@.len()
                    && (blocks.set_of@[(q & mask) as int] as int) < id@.len()
                    && x as int == id@[blocks.set_of@[(q & mask) as int] as int] as int,
        ))]
        |q: u16| -> Option<u16> {
            u16::try_from(at(&id, at(&blocks.set_of, u32::from(q & mask))?)?).ok()
        }
    };
    let mut out = Vec::with_capacity(reps.len() * stride);
    let mut out_eoi = Vec::with_capacity(reps.len() * width);
    // Verus (P3b): `done`, the representatives whose rows are copied.
    // (P4): each row copied is its representative's, renumbered, and its
    // verdict the representative's (`rows_ok`).
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut done: nat = 0; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if live {
            reveal(rows_ok);
            assert(rows_ok(table@, eoi@, stride as int, blocks.set_of@, id@, reps@, out@, out_eoi@, 0));
        }
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().len() == reps@.len(),
            forall|i: int| 0 <= i < it.seq().len() ==> *(#[trigger] it.seq()[i]) == reps@[i],
            done == it.index(),
            out@.len() == done * stride,
            out_eoi@.len() == done * width,
            live ==> !pass && width == 1 && mask == u16::MAX && stride >= 1,
            live ==> rows_ok(table@, eoi@, stride as int, blocks.set_of@, id@, reps@, out@, out_eoi@, done as int),
            forall|t: u16| call_requires(new_id, (t,)),
            forall|t: u16, r: Option<u16>| #[trigger] call_ensures(new_id, (t,), r) ==> (r matches Some(x) ==> x as int
                == nid(blocks.set_of@, id@, (t & mask) as int)),
    ))]
    for &q in &reps {
        let from = (q as usize).checked_mul(stride)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out@.len();
            let ghost out0 = out@;
            let ghost out_eoi0 = out_eoi@;
            let ghost row_from = from;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(forall|x: u16, t: u16| #[trigger] (x | (t & !0xffffu16)) == x) by (bit_vector);
            assert(forall|t: u16| #[trigger] (t & 0xffffu16) == t) by (bit_vector);
        }
        let row = table.get(from..from.checked_add(stride)?)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(it2 =>
            invariant
                it2.seq().len() == row@.len(),
                forall|i: int| 0 <= i < it2.seq().len() ==> *(#[trigger] it2.seq()[i]) == row@[i],
                row@.len() == stride,
                out@.len() == before + it2.index(),
                forall|i: int| 0 <= i < before ==> out@[i] == out0[i],
                live ==> forall|i: int| before <= i < before + it2.index() ==> (#[trigger] out@[i]) as int == nid(
                    blocks.set_of@,
                    id@,
                    row@[i - before] as int,
                ),
        ))]
        for &t in row {
            out.push(new_id(t)? | (t & !mask));
        }
        let from = (q as usize).checked_mul(width)?;
        out_eoi.extend_from_slice(eoi.get(from..from.checked_add(width)?)?);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_row_within(done, done + 1, stride as nat);
            lemma_row_within(done, done + 1, width as nat);
            if live {
                assert(q == reps@[done as int]);
                assert(from == q);
                assert(out_eoi@ == out_eoi0 + eoi@.subrange(from as int, from + 1));
                assert(out_eoi@[done as int] == eoi@[q as int]);
                assert(row@ == table@.subrange(row_from as int, row_from + stride));
                lemma_rows_step(
                    table@, eoi@, stride as int, blocks.set_of@, id@, reps@, out0, out_eoi0, out@, out_eoi@,
                    done as int, row_from as int,
                );
            }
            done = done + 1;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(out_eoi@.len() == reps@.len() * width && reps@.len() * width <= eoi@.len()); }
    let new_start = new_id(start)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(minimised);
        if live {
            assert(reps@.len() <= n);
            lemma_quotient(table@, eoi@, stride as int, start, blocks.set_of@, id@, reps@, out@, out_eoi@);
            assert(start & 0xffffu16 == start) by (bit_vector);
            assert(new_start as int == nid(blocks.set_of@, id@, start as int));
            assert forall|syms: Seq<int>| symbols(syms, stride as int) implies #[trigger] table_run(
                out@,
                out_eoi@,
                stride as int,
                new_start,
                syms,
                0,
            ) == table_run(table@, eoi@, stride as int, start, syms, 0) by {
                lemma_quotient_run(
                    table@, eoi@, stride as int, start, blocks.set_of@, id@, reps@, out@, out_eoi@, start, syms, 0,
                );
            }
        }
    }
    Some((out, out_eoi, new_start))
}

// Verus only (P3b): what the minimisation keeps of its partitions, the
// count of blocks given an id, and the arithmetic of rows; erased by plain
// rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Partition {
    /// Its sets are numbered below the length of `first`, and it has at
    /// most `u32::MAX` elements.
    spec fn wf(&self) -> bool {
        &&& self.elems@.len() <= u32::MAX
        &&& self.sets as int <= self.first@.len()
    }

    /// The same lengths as `before`, which only `put` writes.
    spec fn same(&self, before: &Self) -> bool {
        &&& self.elems@.len() == before.elems@.len()
        &&& self.loc@.len() == before.loc@.len()
        &&& self.set_of@.len() == before.set_of@.len()
        &&& self.first@.len() == before.first@.len()
        &&& self.past@.len() == before.past@.len()
        &&& self.marked@.len() == before.marked@.len()
    }
}

/// `(a / d) * d <= a`.
proof fn lemma_div_le(a: nat, d: nat)
    requires
        d > 0,
    ensures
        (a / d) * d <= a,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, d as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative((a / d) as int, d as int);
}

/// The values of the constants written as shifts.
proof fn lemma_consts()
    ensures
        MAX_STATE_IDS == 65536,
        MAX_PASS_STATE_IDS == 32768,
        OUT == 0x8000,
        ALPHABET_WORK == 0x40_0000,
        WORK_PER_STATE == 0x4000,
{
    assert(ALPHABET_WORK == 0x40_0000) by (compute_only);
    assert(WORK_PER_STATE == 0x4000) by (compute_only);
    assert(MAX_STATE_IDS == 65536) by (compute_only);
    assert(MAX_PASS_STATE_IDS == 32768) by (compute_only);
    assert(OUT == 0x8000) by (compute_only);
}

/// `a <= c · d` gives `a / d <= c`.
proof fn lemma_div_bound(a: nat, c: nat, d: nat)
    requires
        d > 0,
        a <= c * d,
    ensures
        a / d <= c,
{
    vstd::arithmetic::div_mod::lemma_div_is_ordered(a as int, (d * c) as int, d as int);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(c as int, d as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(c as int, d as int);
}

/// Row `q` of `n` rows of `w` lies within the `n · w` entries.
proof fn lemma_row_within(q: nat, n: nat, w: nat)
    requires
        q < n,
    ensures
        q * w + w == (q + 1) * w,
        (q + 1) * w <= n * w,
        q * w <= n * w,
{
    assert((q + 1) * w <= n * w) by (nonlinear_arith)
        requires q < n;
    assert(q * w + w == (q + 1) * w) by (nonlinear_arith);
    assert(q * w <= n * w) by (nonlinear_arith)
        requires q < n;
}

/// The `k` symbols are at most the `n · k` transitions, for n >= 1.
proof fn lemma_symbols_within(n: nat, k: nat)
    requires
        n >= 1,
    ensures
        k <= n * k,
{
    assert(k <= n * k) by (nonlinear_arith)
        requires n >= 1;
}

/// At most `n` rows of `stride` and `width`.
proof fn lemma_rows_within(r: nat, n: nat, stride: nat, width: nat)
    requires
        r <= n,
    ensures
        r * stride <= n * stride,
        r * width <= n * width,
{
    assert(r * stride <= n * stride) by (nonlinear_arith)
        requires r <= n;
    assert(r * width <= n * width) by (nonlinear_arith)
        requires r <= n;
}
} // verus!

// Verus only (P4): a refinable partition (`Partition`): what it is
// (`Part::inv`), and what `mark` and `split` make of one; erased by plain
// rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// A partition's fields as the proof reads them.
ghost struct Part {
    elems: Seq<u32>,
    loc: Seq<u32>,
    set_of: Seq<u32>,
    first: Seq<u32>,
    past: Seq<u32>,
    marked: Seq<u32>,
    touched: Seq<u32>,
    sets: int,
}

impl Partition {
    /// Its fields.
    spec fn view(&self) -> Part {
        Part {
            elems: self.elems@,
            loc: self.loc@,
            set_of: self.set_of@,
            first: self.first@,
            past: self.past@,
            marked: self.marked@,
            touched: self.touched@,
            sets: self.sets as int,
        }
    }
}

impl Part {
    /// How many elements.
    spec fn n(self) -> int {
        self.elems.len() as int
    }

    /// **A refinable partition**: `elems` and `loc` are inverse
    /// permutations of the elements; set s is `elems[first[s]..past[s]]`
    /// (every element lies in its set's range, and a set's range holds its
    /// elements only), its `marked[s]` marked elements first; `touched`
    /// names every set that has a marked element.
    #[verifier::opaque]
    spec fn inv(self) -> bool {
        let n = self.elems.len() as int;
        &&& n <= u32::MAX
        &&& self.loc.len() == n
        &&& self.set_of.len() == n
        &&& self.first.len() <= u32::MAX
        &&& self.past.len() == self.first.len()
        &&& self.marked.len() == self.first.len()
        &&& 0 <= self.sets <= self.first.len()
        &&& forall|i: int|
            0 <= i < n ==> (#[trigger] self.elems[i] as int) < n && self.loc[self.elems[i] as int] == i
        &&& forall|e: int| 0 <= e < n ==> (#[trigger] self.loc[e] as int) < n && self.elems[self.loc[e] as int] == e
        &&& forall|e: int|
            0 <= e < n ==> (#[trigger] self.set_of[e] as int) < self.sets && self.first[self.set_of[e] as int]
                <= self.loc[e] < self.past[self.set_of[e] as int]
        &&& forall|s: int|
            #![trigger self.first[s]]
            #![trigger self.past[s]]
            #![trigger self.marked[s]]
            0 <= s < self.sets ==> self.first[s] as int + self.marked[s] as int <= self.past[s] as int <= n
        &&& forall|s: int, i: int|
            #![trigger self.first[s], self.elems[i]]
            0 <= s < self.sets && self.first[s] <= i < self.past[s] ==> self.set_of[self.elems[i] as int] == s
        &&& forall|j: int| 0 <= j < self.touched.len() ==> (#[trigger] self.touched[j] as int) < self.sets
        &&& forall|s: int| 0 <= s < self.sets && #[trigger] self.marked[s] > 0 ==> self.touched.contains(s as u32)
    }

    /// The partition `Partition::new` makes of `n` elements: one set of
    /// them all, in order, none marked.
    spec fn fresh(self, n: int) -> bool {
        &&& 0 <= n <= u32::MAX
        &&& self.elems.len() == n
        &&& self.loc.len() == n
        &&& self.set_of.len() == n
        &&& forall|i: int| 0 <= i < n ==> self.elems[i] == i && self.loc[i] == i && self.set_of[i] == 0
        &&& self.first.len() == if n == 0 { 1 } else { n }
        &&& self.past.len() == self.first.len()
        &&& self.marked.len() == self.first.len()
        &&& self.first[0] == 0
        &&& self.past[0] == n
        &&& forall|s: int| 0 <= s < self.marked.len() ==> self.marked[s] == 0
        &&& self.touched.len() == 0
        &&& self.sets == if n == 0 { 0int } else { 1int }
    }

    /// Whether element `e` is marked: among the first `marked` of its set.
    spec fn is_marked(self, e: int) -> bool {
        (self.loc[e] as int) < self.first[self.set_of[e] as int] as int + self.marked[self.set_of[e] as int] as int
    }

    /// The marks, by element.
    spec fn marks(self) -> Seq<bool> {
        Seq::new(self.elems.len(), |e: int| self.is_marked(e))
    }

    /// No set has a marked element.
    spec fn unmarked(self) -> bool {
        forall|s: int| 0 <= s < self.sets ==> #[trigger] self.marked[s] == 0
    }

    /// The partition after `mark(e)`.
    spec fn mark(self, e: int) -> Part {
        let s = self.set_of[e] as int;
        let i = self.loc[e] as int;
        let m = self.marked[s];
        let j = self.first[s] as int + m as int;
        if i < j {
            self
        } else {
            let other = self.elems[j];
            Part {
                elems: self.elems.update(i, other).update(j, e as u32),
                loc: self.loc.update(other as int, i as u32).update(e, j as u32),
                marked: self.marked.update(s, (m + 1) as u32),
                touched: if m == 0 {
                    self.touched.push(s as u32)
                } else {
                    self.touched
                },
                ..self
            }
        }
    }

    /// The partition with the last touched set taken off the list.
    spec fn pop(self) -> Part {
        Part { touched: self.touched.drop_last(), ..self }
    }

    /// The partition after one step of `split`, on set `s`: its marks
    /// cleared if all of it is marked, else cut in two, the smaller part a
    /// new set.
    spec fn cut(self, s: int) -> Part {
        let f = self.first[s];
        let p = self.past[s];
        let m = self.marked[s];
        let j = f as int + m as int;
        if j == p {
            Part { marked: self.marked.update(s, 0), ..self }
        } else {
            let z = self.sets;
            if m as int <= p as int - j {
                Part {
                    first: self.first.update(z, f).update(s, j as u32),
                    past: self.past.update(z, j as u32),
                    set_of: relabel(self.loc, self.set_of, f as int, j, z as u32),
                    marked: self.marked.update(s, 0).update(z, 0),
                    sets: z + 1,
                    ..self
                }
            } else {
                Part {
                    first: self.first.update(z, j as u32),
                    past: self.past.update(z, p).update(s, j as u32),
                    set_of: relabel(self.loc, self.set_of, j, p as int, z as u32),
                    marked: self.marked.update(s, 0).update(z, 0),
                    sets: z + 1,
                    ..self
                }
            }
        }
    }
}

/// The sets of the elements, those at the positions `lo..hi` moved to set
/// `z`.
spec fn relabel(loc: Seq<u32>, set_of: Seq<u32>, lo: int, hi: int, z: u32) -> Seq<u32> {
    Seq::new(set_of.len(), |x: int| if lo <= loc[x] < hi { z } else { set_of[x] })
}

/// What `split` makes of a partition `s0` with the marks `marks` and
/// `sets0` sets: two elements are in one set afterwards exactly when they
/// were and both are marked or neither is, and a set keeps its number for
/// one of its parts, the other being numbered from `sets0` up.
spec fn split_of(s0: Seq<u32>, marks: Seq<bool>, sets0: int, s1: Seq<u32>) -> bool {
    &&& s1.len() == s0.len()
    &&& marks.len() == s0.len()
    &&& forall|x: int, y: int|
        0 <= x < s0.len() && 0 <= y < s0.len() ==> ((#[trigger] s1[x] == #[trigger] s1[y]) <==> (s0[x] == s0[y]
            && marks[x] == marks[y]))
    &&& forall|x: int| 0 <= x < s0.len() ==> #[trigger] s1[x] == s0[x] || s1[x] >= sets0
}

/// `split`'s loop: where it stands (`cur`) against the partition it began
/// with (`before`). A set of `before` that still has marks is as it was;
/// one whose marks are cleared is split by them.
#[verifier::opaque]
spec fn split_mid(cur: Part, before: Part) -> bool {
    let n = before.elems.len() as int;
    &&& before.inv()
    &&& cur.inv()
    &&& cur.elems == before.elems
    &&& cur.loc == before.loc
    &&& before.sets <= cur.sets
    &&& forall|j: int| 0 <= j < cur.touched.len() ==> (#[trigger] cur.touched[j] as int) < before.sets
    &&& forall|s: int|
        0 <= s < before.sets && #[trigger] cur.marked[s] > 0 ==> cur.first[s] == before.first[s] && cur.past[s]
            == before.past[s] && cur.marked[s] == before.marked[s]
    &&& forall|x: int|
        0 <= x < n ==> if cur.marked[before.set_of[x] as int] > 0 {
            #[trigger] cur.set_of[x] == before.set_of[x]
        } else {
            cur.set_of[x] == before.set_of[x] || cur.set_of[x] >= before.sets
        }
    &&& forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && before.set_of[x] == before.set_of[y] && cur.marked[before.set_of[x] as int] == 0
            ==> ((#[trigger] cur.set_of[x] == #[trigger] cur.set_of[y]) <==> (before.is_marked(x)
            == before.is_marked(y)))
    &&& forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && #[trigger] cur.set_of[x] == #[trigger] cur.set_of[y] ==> before.set_of[x]
            == before.set_of[y]
}

/// The partition `Partition::new` makes: one set of all the elements,
/// none marked.
proof fn lemma_new(p: Part, n: int)
    requires
        p.fresh(n),
    ensures
        p.inv(),
        p.unmarked(),
{
    reveal(Part::inv);
}

/// `mark` keeps the partition, and marks `e` and nothing else.
// Verus (upkeep): proven in four parts, each a query of its own (the
// permutation, the sets' ranges, the touched list, the marks), where it
// was one query of all of them, whose cost moved from 5 to 19 million
// units with the solver's seed; each part holds the steps it had here.
proof fn lemma_mark(p: Part, e: int)
    requires
        p.inv(),
        0 <= e < p.n(),
    ensures
        p.mark(e).inv(),
        p.mark(e).set_of == p.set_of,
        p.mark(e).first == p.first,
        p.mark(e).past == p.past,
        p.mark(e).sets == p.sets,
        p.mark(e).elems.len() == p.elems.len(),
        p.mark(e).marks() == p.marks().update(e, true),
{
    lemma_mark_perm(p, e);
    lemma_mark_sets(p, e);
    lemma_mark_touched(p, e);
    lemma_mark_marks(p, e);
    reveal(Part::inv);
}

/// The facts of `p` that each part of `lemma_mark` starts from: the
/// element swapped with `e`, `other`, is in `e`'s set, at `j`.
proof fn lemma_mark_swap(p: Part, e: int)
    requires
        p.inv(),
        0 <= e < p.n(),
    ensures
        ({
            let s = p.set_of[e] as int;
            let i = p.loc[e] as int;
            let j = p.first[s] as int + p.marked[s] as int;
            &&& 0 <= s < p.sets
            &&& p.first[s] <= i < p.past[s]
            &&& i >= j ==> {
                &&& p.first[s] <= j < p.past[s]
                &&& (p.elems[j] as int) < p.n()
                &&& p.set_of[p.elems[j] as int] == s
                &&& p.loc[p.elems[j] as int] == j
                &&& p.elems[i] == e
            }
        }),
{
    reveal(Part::inv);
}

/// `lemma_mark`, the permutation: `elems` and `loc` stay inverse.
proof fn lemma_mark_perm(p: Part, e: int)
    requires
        p.inv(),
        0 <= e < p.n(),
    ensures
        p.mark(e).elems.len() == p.n(),
        p.mark(e).loc.len() == p.n(),
        forall|x: int|
            0 <= x < p.n() ==> (#[trigger] p.mark(e).elems[x] as int) < p.n() && p.mark(e).loc[p.mark(
                e,
            ).elems[x] as int] == x,
        forall|x: int|
            0 <= x < p.n() ==> (#[trigger] p.mark(e).loc[x] as int) < p.n() && p.mark(e).elems[p.mark(
                e,
            ).loc[x] as int] == x,
{
    lemma_mark_swap(p, e);
    reveal(Part::inv);
    let s = p.set_of[e] as int;
    let i = p.loc[e] as int;
    let j = p.first[s] as int + p.marked[s] as int;
    let q = p.mark(e);
    let n = p.n();
    if i >= j {
        let other = p.elems[j];
        assert forall|x: int| 0 <= x < n implies (#[trigger] q.elems[x] as int) < n && q.loc[q.elems[x] as int]
            == x by {
            if x != i && x != j {
                assert(p.loc[p.elems[x] as int] == x);
            }
        }
        assert forall|x: int| 0 <= x < n implies (#[trigger] q.loc[x] as int) < n && q.elems[q.loc[x] as int] == x by {
            if x != e && x != other as int {
                assert(p.elems[p.loc[x] as int] == x);
            }
        }
    }
}

/// `lemma_mark`, the sets: every element in its set's range, each range
/// with room for its marks, and holding its set's elements only.
proof fn lemma_mark_sets(p: Part, e: int)
    requires
        p.inv(),
        0 <= e < p.n(),
    ensures
        forall|x: int|
            0 <= x < p.n() ==> (#[trigger] p.mark(e).set_of[x] as int) < p.mark(e).sets && p.mark(e).first[p.mark(
                e,
            ).set_of[x] as int] <= p.mark(e).loc[x] < p.mark(e).past[p.mark(e).set_of[x] as int],
        forall|t: int|
            #![trigger p.mark(e).first[t]]
            #![trigger p.mark(e).past[t]]
            #![trigger p.mark(e).marked[t]]
            0 <= t < p.mark(e).sets ==> p.mark(e).first[t] as int + p.mark(e).marked[t] as int <= p.mark(
                e,
            ).past[t] as int <= p.n(),
        forall|t: int, x: int|
            #![trigger p.mark(e).first[t], p.mark(e).elems[x]]
            0 <= t < p.mark(e).sets && p.mark(e).first[t] <= x < p.mark(e).past[t] ==> p.mark(e).set_of[p.mark(
                e,
            ).elems[x] as int] == t,
{
    lemma_mark_swap(p, e);
    reveal(Part::inv);
    let s = p.set_of[e] as int;
    let i = p.loc[e] as int;
    let j = p.first[s] as int + p.marked[s] as int;
    let q = p.mark(e);
    let n = p.n();
    if i >= j {
        assert forall|x: int| 0 <= x < n implies (#[trigger] q.set_of[x] as int) < q.sets && q.first[q.set_of[x] as int]
            <= q.loc[x] < q.past[q.set_of[x] as int] by {
            assert((p.set_of[x] as int) < p.sets);
        }
        assert forall|t: int|
            #![trigger q.first[t]]
            #![trigger q.past[t]]
            #![trigger q.marked[t]]
            0 <= t < q.sets implies q.first[t] as int + q.marked[t] as int <= q.past[t] as int <= n by {
            assert(p.first[t] as int + p.marked[t] as int <= p.past[t] as int);
        }
        assert forall|t: int, x: int|
            #![trigger q.first[t], q.elems[x]]
            0 <= t < q.sets && q.first[t] <= x < q.past[t] implies q.set_of[q.elems[x] as int] == t by {
            assert(p.set_of[p.elems[x] as int] == t);
        }
    }
}

/// `lemma_mark`, the touched list: sets only, every set with a mark on it.
proof fn lemma_mark_touched(p: Part, e: int)
    requires
        p.inv(),
        0 <= e < p.n(),
    ensures
        forall|k: int| 0 <= k < p.mark(e).touched.len() ==> (#[trigger] p.mark(e).touched[k] as int) < p.mark(e).sets,
        forall|t: int|
            0 <= t < p.mark(e).sets && #[trigger] p.mark(e).marked[t] > 0 ==> p.mark(e).touched.contains(t as u32),
{
    lemma_mark_swap(p, e);
    reveal(Part::inv);
    let s = p.set_of[e] as int;
    let i = p.loc[e] as int;
    let m = p.marked[s];
    let j = p.first[s] as int + m as int;
    let q = p.mark(e);
    if i >= j {
        assert forall|k: int| 0 <= k < q.touched.len() implies (#[trigger] q.touched[k] as int) < q.sets by {
            if k < p.touched.len() {
                assert((p.touched[k] as int) < p.sets);
            }
        }
        assert forall|t: int| 0 <= t < q.sets && #[trigger] q.marked[t] > 0 implies q.touched.contains(t as u32) by {
            if t == s {
                if m == 0 {
                    assert(q.touched[p.touched.len() as int] == s as u32);
                } else {
                    assert(p.touched.contains(s as u32));
                    let k = choose|k: int| 0 <= k < p.touched.len() && p.touched[k] == s as u32;
                    assert(q.touched[k] == s as u32);
                }
            } else {
                assert(p.marked[t] > 0);
                let k = choose|k: int| 0 <= k < p.touched.len() && p.touched[k] == t as u32;
                assert(q.touched[k] == t as u32);
            }
        }
    }
}

/// `lemma_mark`, the marks: `e` marked, every other element as it was.
proof fn lemma_mark_marks(p: Part, e: int)
    requires
        p.inv(),
        0 <= e < p.n(),
    ensures
        p.mark(e).marks() == p.marks().update(e, true),
{
    lemma_mark_swap(p, e);
    reveal(Part::inv);
    let s = p.set_of[e] as int;
    let i = p.loc[e] as int;
    let j = p.first[s] as int + p.marked[s] as int;
    let q = p.mark(e);
    let n = p.n();
    if i < j {
        assert(p.marks() =~= p.marks().update(e, true));
    } else {
        let other = p.elems[j];
        assert forall|x: int| 0 <= x < n implies q.is_marked(x) == (if x == e {
            true
        } else {
            p.is_marked(x)
        }) by {
            assert((p.set_of[x] as int) < p.sets);
            if x != e && x != other as int && p.set_of[x] as int == s {
                assert(p.elems[p.loc[x] as int] == x);
            }
        }
        assert(q.marks() =~= p.marks().update(e, true));
    }
}

/// A set's range holds elements of the set.
proof fn lemma_member(p: Part, s: int, i: int)
    requires
        p.inv(),
        0 <= s < p.sets,
        p.first[s] <= i < p.past[s],
    ensures
        0 <= i < p.n(),
        (p.elems[i] as int) < p.n(),
        p.set_of[p.elems[i] as int] == s,
        p.loc[p.elems[i] as int] == i,
{
    reveal(Part::inv);
}

/// The lengths, and every element in its set's range.
proof fn lemma_bounds(p: Part)
    requires
        p.inv(),
    ensures
        p.n() <= u32::MAX,
        p.loc.len() == p.n(),
        p.set_of.len() == p.n(),
        0 <= p.sets <= p.first.len() <= u32::MAX,
        p.past.len() == p.first.len(),
        p.marked.len() == p.first.len(),
        forall|e: int|
            0 <= e < p.n() ==> (#[trigger] p.set_of[e] as int) < p.sets && p.first[p.set_of[e] as int] <= p.loc[e]
                < p.past[p.set_of[e] as int] && (p.loc[e] as int) < p.n() && p.elems[p.loc[e] as int] == e,
{
    reveal(Part::inv);
}

/// The elements of a set are those at the positions of its range.
proof fn lemma_set_range(p: Part, s: int)
    requires
        p.inv(),
        0 <= s < p.sets,
    ensures
        p.first[s] as int + p.marked[s] as int <= p.past[s] as int <= p.n(),
        forall|x: int| 0 <= x < p.n() ==> ((#[trigger] p.set_of[x] == s) <==> (p.first[s] <= p.loc[x] < p.past[s])),
{
    reveal(Part::inv);
    assert forall|x: int| 0 <= x < p.n() implies ((#[trigger] p.set_of[x] == s) <==> (p.first[s] <= p.loc[x]
        < p.past[s])) by {
        assert((p.set_of[x] as int) < p.sets);
        if p.first[s] <= p.loc[x] < p.past[s] {
            assert(p.set_of[p.elems[p.loc[x] as int] as int] == s);
        }
    }
}

/// With no set marked, no element is.
proof fn lemma_unmarked(p: Part)
    requires
        p.inv(),
        p.unmarked(),
    ensures
        p.marks() == Seq::new(p.elems.len(), |e: int| false),
{
    lemma_bounds(p);
    assert forall|e: int| 0 <= e < p.n() implies !p.is_marked(e) by {
        assert(p.marked[p.set_of[e] as int] == 0);
    }
    assert(p.marks() =~= Seq::new(p.elems.len(), |e: int| false));
}

/// `split`'s loop begins.
proof fn lemma_split_start(p: Part)
    requires
        p.inv(),
    ensures
        split_mid(p, p),
{
    reveal(split_mid);
    lemma_bounds(p);
    assert forall|x: int, y: int|
        0 <= x < p.n() && 0 <= y < p.n() && p.set_of[x] == p.set_of[y] && p.marked[p.set_of[x] as int]
            == 0 implies (p.is_marked(x) == p.is_marked(y)) by {
        assert((p.set_of[x] as int) < p.sets);
    }
    reveal(Part::inv);
}

/// One step of `split`'s loop keeps the partition.
proof fn lemma_cut_inv(h: Part)
    requires
        h.inv(),
        h.touched.len() > 0,
        ({
            let s = h.touched.last() as int;
            h.first[s] as int + h.marked[s] as int != h.past[s] as int ==> h.sets < h.first.len()
        }),
    ensures
        h.pop().cut(h.touched.last() as int).inv(),
        0 <= h.touched.last() < h.sets,
{
    let s = h.touched.last() as int;
    let pre = h.pop();
    let q = pre.cut(s);
    let n = h.n();
    let f = h.first[s];
    let p = h.past[s];
    let m = h.marked[s];
    let j = f as int + m as int;
    let z = h.sets;
    assert(0 <= s < h.sets) by {
        reveal(Part::inv);
        assert((h.touched[h.touched.len() - 1] as int) < h.sets);
    }
    lemma_set_range(h, s);
    reveal(Part::inv);
    // A set other than `s` that has marks is still on the list.
    assert forall|t: int| 0 <= t < h.sets && t != s && #[trigger] h.marked[t] > 0 implies pre.touched.contains(
        t as u32,
    ) by {
        assert(h.touched.contains(t as u32));
        let k = choose|k: int| 0 <= k < h.touched.len() && h.touched[k] == t as u32;
        assert(pre.touched[k] == t as u32);
    }
    assert forall|k: int| 0 <= k < pre.touched.len() implies (#[trigger] pre.touched[k] as int) < h.sets by {
        assert(pre.touched[k] == h.touched[k]);
    }
    if j == p {
        assert forall|t: int| 0 <= t < q.sets && #[trigger] q.marked[t] > 0 implies q.touched.contains(t as u32) by {
            assert(h.marked[t] > 0);
        }
        assert forall|t: int|
            #![trigger q.first[t]]
            #![trigger q.past[t]]
            #![trigger q.marked[t]]
            0 <= t < q.sets implies q.first[t] as int + q.marked[t] as int <= q.past[t] as int <= n by {
            assert(h.first[t] as int + h.marked[t] as int <= h.past[t] as int);
        }
    } else {
        let front = m as int <= p as int - j;
        let lo = if front { f as int } else { j };
        let hi = if front { j } else { p as int };
        assert(f <= lo <= hi <= p);
        assert(q.set_of == relabel(h.loc, h.set_of, lo, hi, z as u32));
        assert forall|x: int| 0 <= x < n implies (#[trigger] q.set_of[x] as int) < q.sets && q.first[q.set_of[x] as int]
            <= q.loc[x] < q.past[q.set_of[x] as int] by {
            assert((h.set_of[x] as int) < h.sets);
        }
        assert forall|t: int|
            #![trigger q.first[t]]
            #![trigger q.past[t]]
            #![trigger q.marked[t]]
            0 <= t < q.sets implies q.first[t] as int + q.marked[t] as int <= q.past[t] as int <= n by {
            if t != z {
                assert(h.first[t] as int + h.marked[t] as int <= h.past[t] as int);
            }
        }
        assert forall|t: int, x: int|
            #![trigger q.first[t], q.elems[x]]
            0 <= t < q.sets && q.first[t] <= x < q.past[t] implies q.set_of[q.elems[x] as int] == t by {
            if t == z || t == s {
                assert(h.set_of[h.elems[x] as int] == s);
            } else {
                assert(h.set_of[h.elems[x] as int] == t);
            }
        }
        assert forall|t: int| 0 <= t < q.sets && #[trigger] q.marked[t] > 0 implies q.touched.contains(t as u32) by {
            assert(h.marked[t] > 0);
        }
        assert forall|k: int| 0 <= k < q.touched.len() implies (#[trigger] q.touched[k] as int) < q.sets by {
            assert((pre.touched[k] as int) < h.sets);
        }
    }
}

/// One step of `split`'s loop keeps where the loop stands.
proof fn lemma_cut_mid(h: Part, before: Part)
    requires
        split_mid(h, before),
        h.touched.len() > 0,
        h.pop().cut(h.touched.last() as int).inv(),
        0 <= h.touched.last() < h.sets,
        ({
            let s = h.touched.last() as int;
            h.first[s] as int + h.marked[s] as int != h.past[s] as int ==> h.sets < h.first.len()
        }),
    ensures
        split_mid(h.pop().cut(h.touched.last() as int), before),
{
    reveal(split_mid);
    let s = h.touched.last() as int;
    let pre = h.pop();
    let q = pre.cut(s);
    let n = h.n();
    let f = h.first[s];
    let p = h.past[s];
    let m = h.marked[s];
    let j = f as int + m as int;
    let z = h.sets;
    assert(s < before.sets) by {
        assert((h.touched[h.touched.len() - 1] as int) < before.sets);
    }
    lemma_bounds(h);
    lemma_bounds(before);
    lemma_set_range(h, s);
    lemma_set_range(before, s);
    assert forall|k: int| 0 <= k < q.touched.len() implies (#[trigger] q.touched[k] as int) < before.sets by {
        assert(q.touched[k] == h.touched[k]);
    }
    let lo = if j == p { 0 } else if m as int <= p as int - j { f as int } else { j };
    let hi = if j == p { 0 } else if m as int <= p as int - j { j } else { p as int };
    assert(q.set_of =~= relabel(h.loc, h.set_of, lo, hi, z as u32));
    assert(j != p ==> f <= lo <= hi <= p);
    // Only elements of `s` move, to the new set.
    assert forall|x: int| 0 <= x < n implies #[trigger] q.set_of[x] == (if lo <= h.loc[x] < hi {
        z as u32
    } else {
        h.set_of[x]
    }) && (lo <= h.loc[x] < hi ==> h.set_of[x] == s) && h.set_of[x] < z by {}
    if m > 0 {
        // `s` is as it was before the split: its elements, and their
        // marks.
        assert forall|x: int| 0 <= x < n implies ((#[trigger] before.set_of[x] == s) <==> h.set_of[x] == s) && (
        before.set_of[x] == s ==> before.is_marked(x) == (h.loc[x] < j)) by {
            assert((before.set_of[x] as int) < before.sets);
        }
    } else {
        assert(lo == hi);
    }
    assert forall|t: int| 0 <= t < before.sets && #[trigger] q.marked[t] > 0 implies q.first[t] == before.first[t]
        && q.past[t] == before.past[t] && q.marked[t] == before.marked[t] by {
        assert(h.marked[t] > 0);
    }
    assert forall|x: int|
        0 <= x < n implies if q.marked[before.set_of[x] as int] > 0 {
        #[trigger] q.set_of[x] == before.set_of[x]
    } else {
        q.set_of[x] == before.set_of[x] || q.set_of[x] >= before.sets
    } by {
        assert((before.set_of[x] as int) < before.sets);
        assert(h.set_of[x] == h.set_of[x]);
    }
    assert forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && before.set_of[x] == before.set_of[y] && q.marked[before.set_of[x] as int]
            == 0 implies ((#[trigger] q.set_of[x] == #[trigger] q.set_of[y]) <==> (before.is_marked(x)
        == before.is_marked(y))) by {
        assert((before.set_of[x] as int) < before.sets);
        assert(h.set_of[x] == h.set_of[x] && h.set_of[y] == h.set_of[y]);
        if before.set_of[x] == s && m > 0 {
        } else {
            assert((h.set_of[x] == h.set_of[y]) <==> (before.is_marked(x) == before.is_marked(y)));
        }
    }
    assert forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && #[trigger] q.set_of[x] == #[trigger] q.set_of[y] implies before.set_of[x]
        == before.set_of[y] by {
        assert(h.set_of[x] == h.set_of[x] && h.set_of[y] == h.set_of[y]);
    }
}

/// One step of `split`'s loop.
proof fn lemma_cut(h: Part, before: Part)
    requires
        split_mid(h, before),
        h.touched.len() > 0,
        ({
            let s = h.touched.last() as int;
            h.first[s] as int + h.marked[s] as int != h.past[s] as int ==> h.sets < h.first.len()
        }),
    ensures
        split_mid(h.pop().cut(h.touched.last() as int), before),
        h.inv(),
        h.set_of.len() == h.n(),
        0 <= h.touched.last() < h.sets <= u32::MAX,
        h.first[h.touched.last() as int] as int + h.marked[h.touched.last() as int] as int <= h.past[h.touched.last() as int] as int,
{
    assert(h.inv()) by {
        reveal(split_mid);
    }
    lemma_cut_inv(h);
    lemma_cut_mid(h, before);
    lemma_bounds(h);
    lemma_set_range(h, h.touched.last() as int);
}

/// A step of the loop that moves a new set's elements to it.
proof fn lemma_relabel_step(cur: Part, set_of: Seq<u32>, lo: int, i: int, z: u32)
    requires
        cur.inv(),
        0 <= lo <= i < cur.n(),
        set_of.len() == cur.n(),
    ensures
        (cur.elems[i] as int) < cur.n(),
        relabel(cur.loc, set_of, lo, i, z).update(cur.elems[i] as int, z) == relabel(cur.loc, set_of, lo, i + 1, z),
{
    reveal(Part::inv);
    let e = cur.elems[i] as int;
    assert(cur.loc[e] == i);
    assert forall|x: int| 0 <= x < cur.n() && x != e implies cur.loc[x] != i by {
        assert(cur.elems[cur.loc[x] as int] == x);
    }
    assert(relabel(cur.loc, set_of, lo, i, z).update(e, z) =~= relabel(cur.loc, set_of, lo, i + 1, z));
}

/// `split`'s loop ends: no set is marked, and the partition is the split
/// of the one it began with.
proof fn lemma_split_end(cur: Part, before: Part)
    requires
        split_mid(cur, before),
        cur.touched.len() == 0,
    ensures
        cur.inv(),
        cur.unmarked(),
        split_of(before.set_of, before.marks(), before.sets, cur.set_of),
{
    reveal(split_mid);
    lemma_bounds(before);
    lemma_bounds(cur);
    assert forall|s: int| 0 <= s < cur.sets implies #[trigger] cur.marked[s] == 0 by {
        reveal(Part::inv);
        if cur.marked[s] > 0 {
            assert(cur.touched.contains(s as u32));
        }
    }
    assert forall|x: int, y: int|
        0 <= x < before.set_of.len() && 0 <= y < before.set_of.len() implies ((#[trigger] cur.set_of[x]
        == #[trigger] cur.set_of[y]) <==> (before.set_of[x] == before.set_of[y] && before.marks()[x]
        == before.marks()[y])) by {
        assert((before.set_of[x] as int) < before.sets);
    }
    assert forall|x: int| 0 <= x < before.set_of.len() implies #[trigger] cur.set_of[x] == before.set_of[x]
        || cur.set_of[x] >= before.sets by {
        assert((before.set_of[x] as int) < before.sets);
    }
}

} // verus!

// Verus only (P4): the minimisation against the tables given
// (`docs/VERIFICATION.md`, P4, link 7): what a congruence of a table's
// states is, what the rows of its blocks are, and that they compute the
// verdicts of the tables given; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// The partition `set_of` (a state's block) of a table's states is a
/// **congruence**: the states of a block have one end-of-input verdict,
/// and for every symbol their entries lie in one block.
#[verifier::opaque]
spec fn congruent(table: Seq<u16>, eoi: Seq<bool>, stride: int, set_of: Seq<u32>) -> bool {
    &&& set_of.len() == eoi.len()
    &&& forall|p: int, q: int|
        0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] set_of[p] == #[trigger] set_of[q] ==> eoi[p]
            == eoi[q]
    &&& forall|p: int, q: int, c: int|
        0 <= p < eoi.len() && 0 <= q < eoi.len() && 0 <= c < stride && set_of[p] == set_of[q] ==> set_of[#[trigger] cell(
            table,
            stride,
            p,
            c,
        ) as int] == set_of[#[trigger] cell(table, stride, q, c) as int]
}

/// A block's id, where it has one, is the index in `reps` of a state of
/// the block: its representative.
spec fn numbered(set_of: Seq<u32>, id: Seq<u32>, reps: Seq<u32>) -> bool {
    forall|b: int|
        0 <= b < id.len() && #[trigger] id[b] != u32::MAX ==> {
            &&& (id[b] as int) < reps.len()
            &&& (reps[id[b] as int] as int) < set_of.len()
            &&& set_of[reps[id[b] as int] as int] == b
        }
}

/// Where the numbering stands at state `q`: the blocks with an id are
/// `numbered`, every state before `q` is in one, the dead state's has id 0
/// and, for a search, the accepting state's id 1.
#[verifier::opaque]
spec fn block_ids_ok(set_of: Seq<u32>, id: Seq<u32>, reps: Seq<u32>, q: int, pass: bool) -> bool {
    &&& numbered(set_of, id, reps)
    &&& forall|s: int|
        0 <= s < q ==> s < set_of.len() && (#[trigger] set_of[s] as int) < id.len() && id[set_of[s] as int]
            != u32::MAX
    &&& 0 < set_of.len() && (set_of[0] as int) < id.len() && id[set_of[0] as int] == 0
    &&& !pass ==> 1 < set_of.len() && (set_of[1] as int) < id.len() && id[set_of[1] as int] == 1
}

/// The numbering's start: the dead state's block 0 and, for a search, the
/// accepting state's, another block, 1, each with its state as the
/// representative.
proof fn lemma_ids_init(set_of: Seq<u32>, id: Seq<u32>, reps: Seq<u32>, pass: bool)
    requires
        0 < set_of.len(),
        (set_of[0] as int) < id.len(),
        id[set_of[0] as int] == 0,
        reps.len() == if pass { 1nat } else { 2nat },
        reps[0] == 0,
        !pass ==> 1 < set_of.len() && (set_of[1] as int) < id.len() && id[set_of[1] as int] == 1 && reps[1] == 1,
        forall|b: int|
            0 <= b < id.len() && b != set_of[0] && (pass || b != set_of[1]) ==> #[trigger] id[b] == u32::MAX,
    ensures
        block_ids_ok(set_of, id, reps, 0, pass),
{
    reveal(block_ids_ok);
}

/// The numbering's step at state `q`: its block has an id already, or is
/// given the next one, with `q` as its representative.
proof fn lemma_ids_step(
    set_of: Seq<u32>,
    id0: Seq<u32>,
    reps0: Seq<u32>,
    id: Seq<u32>,
    reps: Seq<u32>,
    q: int,
    pass: bool,
)
    requires
        block_ids_ok(set_of, id0, reps0, q, pass),
        0 <= q < set_of.len(),
        q <= u32::MAX,
        (set_of[q] as int) < id0.len(),
        id0[set_of[q] as int] != u32::MAX ==> id == id0 && reps == reps0,
        id0[set_of[q] as int] == u32::MAX ==> reps0.len() < u32::MAX && id == id0.update(set_of[q] as int, reps0.len() as u32) && reps
            == reps0.push(q as u32),
    ensures
        block_ids_ok(set_of, id, reps, q + 1, pass),
{
    reveal(block_ids_ok);
    if id0[set_of[q] as int] == u32::MAX {
        assert forall|b: int| 0 <= b < id.len() && #[trigger] id[b] != u32::MAX implies {
            &&& (id[b] as int) < reps.len()
            &&& (reps[id[b] as int] as int) < set_of.len()
            &&& set_of[reps[id[b] as int] as int] == b
        } by {
            if b != set_of[q] {
                assert(id0[b] != u32::MAX);
            }
        }
    }
}

/// The new number of state `s`: its block's id.
spec fn nid(set_of: Seq<u32>, id: Seq<u32>, s: int) -> int {
    id[set_of[s] as int] as int
}

/// The first `done` rows of the minimised tables: row r is the row of the
/// state `reps[r]`, every entry renumbered, and its end-of-input verdict
/// that state's.
#[verifier::opaque]
spec fn rows_ok(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    set_of: Seq<u32>,
    id: Seq<u32>,
    reps: Seq<u32>,
    out: Seq<u16>,
    out_eoi: Seq<bool>,
    done: int,
) -> bool {
    &&& forall|r: int, c: int|
        0 <= r < done && 0 <= c < stride ==> #[trigger] cell(out, stride, r, c) as int == nid(
            set_of,
            id,
            cell(table, stride, reps[r] as int, c) as int,
        )
    &&& forall|r: int| 0 <= r < done ==> #[trigger] out_eoi[r] == eoi[reps[r] as int]
}

/// The minimised tables are the quotient of the tables given by a
/// congruence: every state's block has an id, the index of a state of the
/// block, the dead state's is 0 and the accepting state's 1, and the rows
/// are the representatives', renumbered.
#[verifier::opaque]
spec fn quotient(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    set_of: Seq<u32>,
    id: Seq<u32>,
    reps: Seq<u32>,
    out: Seq<u16>,
    out_eoi: Seq<bool>,
) -> bool {
    &&& congruent(table, eoi, stride, set_of)
    &&& out.len() == reps.len() * stride
    &&& out_eoi.len() == reps.len()
    &&& reps.len() <= 0x1_0000
    &&& forall|s: int|
        0 <= s < eoi.len() ==> {
            let r = #[trigger] nid(set_of, id, s);
            &&& 0 <= r < reps.len()
            &&& (reps[r] as int) < eoi.len()
            &&& set_of[reps[r] as int] == set_of[s]
        }
    &&& nid(set_of, id, 0) == 0
    &&& nid(set_of, id, 1) == 1
    &&& rows_ok(table, eoi, stride, set_of, id, reps, out, out_eoi, reps.len() as int)
}

/// The numbering's end, with the rows: the quotient.
proof fn lemma_quotient(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    start: u16,
    set_of: Seq<u32>,
    id: Seq<u32>,
    reps: Seq<u32>,
    out: Seq<u16>,
    out_eoi: Seq<bool>,
)
    requires
        tables_closed(table, eoi, stride, start),
        congruent(table, eoi, stride, set_of),
        block_ids_ok(set_of, id, reps, eoi.len() as int, false),
        out.len() == reps.len() * stride,
        out_eoi.len() == reps.len(),
        reps.len() <= eoi.len(),
        rows_ok(table, eoi, stride, set_of, id, reps, out, out_eoi, reps.len() as int),
    ensures
        quotient(table, eoi, stride, set_of, id, reps, out, out_eoi),
        forall|s: int| 0 <= s < eoi.len() ==> 0 <= #[trigger] nid(set_of, id, s) < 0x1_0000,
{
    reveal(block_ids_ok);
    reveal(quotient);
    reveal(congruent);
    assert forall|s: int| 0 <= s < eoi.len() implies {
        let r = #[trigger] nid(set_of, id, s);
        &&& 0 <= r < reps.len()
        &&& (reps[r] as int) < eoi.len()
        &&& set_of[reps[r] as int] == set_of[s]
    } by {
        assert(id[set_of[s] as int] != u32::MAX);
    }
}

/// The entry of row `r` of `rows` rows for symbol `c` is within the table.
proof fn lemma_cell_at(t: Seq<u16>, stride: int, rows: int, r: int, c: int)
    requires
        0 <= r < rows,
        0 <= c < stride,
        rows * stride <= t.len(),
    ensures
        0 <= r * stride + c < rows * stride,
        cell(t, stride, r, c) == t[r * stride + c],
{
    assert(0 <= r * stride && r * stride + stride <= rows * stride) by (nonlinear_arith)
        requires
            0 <= r < rows,
            0 <= stride,
    ;
}

/// A state's entry for a symbol, in closed tables, is a state.
proof fn lemma_cell(table: Seq<u16>, eoi: Seq<bool>, stride: int, start: u16, s: int, c: int)
    requires
        tables_closed(table, eoi, stride, start),
        0 <= s < eoi.len(),
        0 <= c < stride,
    ensures
        (cell(table, stride, s, c) as int) < eoi.len(),
{
    lemma_cell_at(table, stride, eoi.len() as int, s, c);
}

/// One more row: the rows before it are as they were, and the new one is
/// the row of `reps[done]`, renumbered.
proof fn lemma_rows_step(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    set_of: Seq<u32>,
    id: Seq<u32>,
    reps: Seq<u32>,
    out0: Seq<u16>,
    out_eoi0: Seq<bool>,
    out: Seq<u16>,
    out_eoi: Seq<bool>,
    done: int,
    from: int,
)
    requires
        stride >= 1,
        0 <= done < reps.len(),
        rows_ok(table, eoi, stride, set_of, id, reps, out0, out_eoi0, done),
        out0.len() == done * stride,
        out_eoi0.len() == done,
        out.len() == out0.len() + stride,
        out_eoi.len() == done + 1,
        forall|i: int| 0 <= i < out0.len() ==> out[i] == out0[i],
        forall|i: int| 0 <= i < done ==> out_eoi[i] == out_eoi0[i],
        from == reps[done] as int * stride,
        from + stride <= table.len(),
        forall|i: int|
            out0.len() <= i < out0.len() + stride ==> (#[trigger] out[i]) as int == nid(
                set_of,
                id,
                table[from + (i - out0.len())] as int,
            ),
        out_eoi[done] == eoi[reps[done] as int],
    ensures
        rows_ok(table, eoi, stride, set_of, id, reps, out, out_eoi, done + 1),
{
    reveal(rows_ok);
    let q = reps[done] as int;
    assert((done + 1) * stride == done * stride + stride) by (nonlinear_arith);
    assert((q + 1) * stride == q * stride + stride) by (nonlinear_arith);
    assert forall|r: int, c: int| 0 <= r < done + 1 && 0 <= c < stride implies #[trigger] cell(out, stride, r, c) as int
        == nid(set_of, id, cell(table, stride, reps[r] as int, c) as int) by {
        lemma_cell_at(out, stride, done + 1, r, c);
        if r < done {
            lemma_cell_at(out0, stride, done, r, c);
        } else {
            lemma_cell_at(table, stride, q + 1, q, c);
            assert(out[out0.len() + c] as int == nid(set_of, id, table[from + c] as int));
        }
    }
}

/// A state of the dead state's block computes false on every string, in
/// closed tables whose partition is a congruence that keeps the dead and
/// the accepting state apart: its verdict at the end of input is the dead
/// state's, and each of its entries lies in the block of the dead
/// state's, the dead state.
proof fn lemma_dead_block(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    start: u16,
    set_of: Seq<u32>,
    s: u16,
    syms: Seq<int>,
    k: int,
)
    requires
        tables_closed(table, eoi, stride, start),
        congruent(table, eoi, stride, set_of),
        symbols(syms, stride),
        0 <= k <= syms.len(),
        (s as int) < eoi.len(),
        set_of[s as int] == set_of[0],
        set_of[1] != set_of[0],
    ensures
        !table_run(table, eoi, stride, s, syms, k),
    decreases syms.len() - k,
{
    reveal(congruent);
    if s > 1 && k < syms.len() {
        let c = syms[k];
        lemma_cell(table, eoi, stride, start, s as int, c);
        assert(cell(table, stride, 0, c) == 0);
        lemma_dead_block(table, eoi, stride, start, set_of, cell(table, stride, s as int, c), syms, k + 1);
    }
}

/// A state of the accepting state's block computes true on every string,
/// likewise.
proof fn lemma_accept_block(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    start: u16,
    set_of: Seq<u32>,
    s: u16,
    syms: Seq<int>,
    k: int,
)
    requires
        tables_closed(table, eoi, stride, start),
        congruent(table, eoi, stride, set_of),
        symbols(syms, stride),
        0 <= k <= syms.len(),
        (s as int) < eoi.len(),
        set_of[s as int] == set_of[1],
        set_of[1] != set_of[0],
    ensures
        table_run(table, eoi, stride, s, syms, k),
    decreases syms.len() - k,
{
    reveal(congruent);
    if s > 1 && k < syms.len() {
        let c = syms[k];
        lemma_cell(table, eoi, stride, start, s as int, c);
        assert(cell(table, stride, 1, c) == 1);
        lemma_accept_block(table, eoi, stride, start, set_of, cell(table, stride, s as int, c), syms, k + 1);
    }
}

/// **A congruence's quotient computes the verdicts of the tables given**:
/// from a state's new number, the minimised tables compute on every
/// string of symbols what the tables given compute from the state. By
/// induction on the symbols left: a state of the dead state's block is
/// numbered 0 and computes false, one of the accepting state's is
/// numbered 1 and computes true; any other is numbered from 2, has its
/// representative's verdict at the end of input, and steps on a symbol to
/// the block its representative steps to.
proof fn lemma_quotient_run(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    start: u16,
    set_of: Seq<u32>,
    id: Seq<u32>,
    reps: Seq<u32>,
    out: Seq<u16>,
    out_eoi: Seq<bool>,
    s: u16,
    syms: Seq<int>,
    k: int,
)
    requires
        tables_closed(table, eoi, stride, start),
        quotient(table, eoi, stride, set_of, id, reps, out, out_eoi),
        symbols(syms, stride),
        0 <= k <= syms.len(),
        (s as int) < eoi.len(),
    ensures
        table_run(out, out_eoi, stride, nid(set_of, id, s as int) as u16, syms, k) == table_run(
            table,
            eoi,
            stride,
            s,
            syms,
            k,
        ),
    decreases syms.len() - k,
{
    reveal(quotient);
    reveal(congruent);
    reveal(rows_ok);
    let r = nid(set_of, id, s as int);
    let rep = reps[r] as int;
    assert(nid(set_of, id, 0) == 0 && nid(set_of, id, 1) == 1);
    assert(set_of[1] != set_of[0]);
    assert(set_of[rep] == set_of[s as int]);
    if r == 0 {
        lemma_dead_block(table, eoi, stride, start, set_of, s, syms, k);
    } else if r == 1 {
        lemma_accept_block(table, eoi, stride, start, set_of, s, syms, k);
    } else if k >= syms.len() {
        assert(out_eoi[r] == eoi[rep]);
    } else {
        let c = syms[k];
        lemma_cell(table, eoi, stride, start, s as int, c);
        lemma_cell(table, eoi, stride, start, rep, c);
        let s2 = cell(table, stride, s as int, c);
        let t2 = cell(table, stride, rep, c);
        assert(set_of[s2 as int] == set_of[t2 as int]);
        assert(cell(out, stride, r, c) as int == nid(set_of, id, t2 as int));
        lemma_quotient_run(table, eoi, stride, start, set_of, id, reps, out, out_eoi, s2, syms, k + 1);
    }
}
} // verus!

// Verus only (P4): the minimisation's refinement (`docs/VERIFICATION.md`,
// P4, link 7): the invariant of the refinement and its steps, and what
// each loop of `minimise_table` before it makes (the numbering of the
// outputs, the first partition, the cords, the transitions into each
// state); erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// Entry `b` of row `a`, in rows of `w`: the transition of state `a` on
/// symbol `b`, and the position of state `b` among symbol `a`'s.
spec fn idx(a: int, w: int, b: int) -> int {
    a * w + b
}

/// An entry's row and column.
proof fn lemma_idx(a: int, w: int, b: int)
    requires
        0 <= a,
        0 <= b < w,
    ensures
        idx(a, w, b) >= 0,
        idx(a, w, b) / w == a,
        idx(a, w, b) % w == b,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a * w + b, w, a, b);
    assert(a * w >= 0) by (nonlinear_arith)
        requires
            a >= 0,
            w > 0,
    ;
}

/// An index is the entry of its row and column.
proof fn lemma_idx_of(x: int, w: int, rows: int)
    requires
        0 <= x < rows * w,
        w > 0,
    ensures
        x == idx(x / w, w, x % w),
        0 <= x / w < rows,
        0 <= x % w < w,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, w);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(x, w);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x, w);
    assert(rows * w == w * rows) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_multiply_divide_lt(x, w, rows);
    assert(w * (x / w) == (x / w) * w) by (nonlinear_arith);
}

/// An entry of a row below `rows` is below `rows * w`.
proof fn lemma_idx_lt(a: int, w: int, b: int, rows: int)
    requires
        0 <= a < rows,
        0 <= b < w,
    ensures
        0 <= idx(a, w, b) < rows * w,
{
    assert(0 <= a * w && a * w + w <= rows * w) by (nonlinear_arith)
        requires
            0 <= a < rows,
            0 < w,
    ;
}

/// **The refinement's invariant**, for `n` states and `k` symbols, the
/// blocks `bs` (a state's block) and the cords `cs` (a transition's cord),
/// with the blocks numbered from 1 to before `b` and the cords numbered
/// before `c` used as splitters. `g` is a partition of the states that the
/// cords know: the targets of a cord's transitions lie in one class of it;
/// it is coarser than the blocks, and a class holds at most one block
/// numbered below `b`. `h` is a partition of the transitions that the
/// blocks know: two states of a block have, on each symbol, transitions in
/// one class of it; it is coarser than the cords, and a class holds at
/// most one cord numbered below `c`. A cord's transitions have one symbol.
#[verifier::opaque]
spec fn blocks_refining(
    table: Seq<u16>,
    n: int,
    k: int,
    bs: Seq<u32>,
    cs: Seq<u32>,
    g: Seq<int>,
    h: Seq<int>,
    b: int,
    c: int,
) -> bool {
    let m = n * k;
    &&& bs.len() == n
    &&& g.len() == n
    &&& cs.len() == m
    &&& h.len() == m
    &&& table.len() == m
    &&& forall|x: int, y: int| 0 <= x < n && 0 <= y < n && #[trigger] bs[x] == #[trigger] bs[y] ==> g[x] == g[y]
    &&& forall|t: int, u: int|
        0 <= t < m && 0 <= u < m && #[trigger] cs[t] == #[trigger] cs[u] ==> g[table[t] as int] == g[table[u] as int]
    &&& forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && #[trigger] g[x] == #[trigger] g[y] && bs[x] < b && bs[y] < b ==> bs[x] == bs[y]
    &&& forall|t: int, u: int| 0 <= t < m && 0 <= u < m && #[trigger] cs[t] == #[trigger] cs[u] ==> h[t] == h[u]
    &&& forall|p: int, q: int, a: int|
        0 <= p < n && 0 <= q < n && 0 <= a < k && bs[p] == bs[q] ==> h[#[trigger] idx(p, k, a)] == h[#[trigger] idx(
            q,
            k,
            a,
        )]
    &&& forall|t: int, u: int|
        0 <= t < m && 0 <= u < m && #[trigger] h[t] == #[trigger] h[u] && cs[t] < c && cs[u] < c ==> cs[t] == cs[u]
    &&& forall|t: int, u: int| 0 <= t < m && 0 <= u < m && #[trigger] cs[t] == #[trigger] cs[u] ==> t % k == u % k
}

/// `len` zeros: one class of them all.
spec fn zeros(len: int) -> Seq<int> {
    Seq::new(len as nat, |i: int| 0int)
}

/// The classes of `h` cut by cord `c`.
spec fn cord_h(h: Seq<int>, cs: Seq<u32>, c: int) -> Seq<int> {
    Seq::new(h.len(), |t: int| 2 * h[t] + if cs[t] == c { 1int } else { 0int })
}

/// The classes of `g` cut by block `b`.
spec fn block_g(g: Seq<int>, bs: Seq<u32>, b: int) -> Seq<int> {
    Seq::new(g.len(), |x: int| 2 * g[x] + if bs[x] == b { 1int } else { 0int })
}

/// The refinement begins: one class of states and one of transitions,
/// with no cord used and block 0 standing as used.
proof fn lemma_refining_init(table: Seq<u16>, n: int, k: int, bs: Seq<u32>, cs: Seq<u32>)
    requires
        0 <= n,
        0 < k,
        bs.len() == n,
        cs.len() == n * k,
        table.len() == n * k,
        forall|t: int| 0 <= t < n * k ==> #[trigger] cs[t] == t % k,
        forall|t: int| 0 <= t < n * k ==> (#[trigger] table[t] as int) < n,
    ensures
        blocks_refining(table, n, k, bs, cs, zeros(n), zeros(n * k), 1, 0),
{
    reveal(blocks_refining);
    let m = n * k;
    assert(m >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            k > 0,
            m == n * k,
    ;
    let g = zeros(n);
    let h = zeros(m);
    assert forall|p: int, q: int, a: int| 0 <= p < n && 0 <= q < n && 0 <= a < k && bs[p] == bs[q] implies h[#[trigger] idx(
        p,
        k,
        a,
    )] == h[#[trigger] idx(q, k, a)] by {
        lemma_idx_lt(p, k, a, n);
        lemma_idx_lt(q, k, a, n);
    }
}

/// **A cord splits the blocks.** With the sources of cord `c`'s
/// transitions marked and the blocks split, two states of a block have,
/// on each symbol, their transitions both in cord `c` or neither: a state
/// with a transition in the cord is marked, so is the other, by a
/// transition of the cord, whose symbol is the cord's.
proof fn lemma_cord_step(
    table: Seq<u16>,
    n: int,
    k: int,
    bs: Seq<u32>,
    cs: Seq<u32>,
    g: Seq<int>,
    h: Seq<int>,
    b: int,
    c: int,
    marks: Seq<bool>,
    bsets: int,
    bs2: Seq<u32>,
)
    requires
        blocks_refining(table, n, k, bs, cs, g, h, b, c),
        0 <= n,
        0 < k,
        split_of(bs, marks, bsets, bs2),
        b <= bsets,
        forall|q: int| 0 <= q < n && #[trigger] marks[q] ==> exists|t: int| 0 <= t < n * k && cs[t] == c && t / k == q,
        forall|t: int| 0 <= t < n * k && #[trigger] cs[t] == c ==> marks[t / k],
    ensures
        blocks_refining(table, n, k, bs2, cs, g, cord_h(h, cs, c), b, c + 1),
{
    reveal(blocks_refining);
    let m = n * k;
    let h2 = cord_h(h, cs, c);
    assert forall|p: int, q: int, a: int| 0 <= p < n && 0 <= q < n && 0 <= a < k && bs2[p] == bs2[q] implies h2[#[trigger] idx(
        p,
        k,
        a,
    )] == h2[#[trigger] idx(q, k, a)] by {
        lemma_idx_lt(p, k, a, n);
        lemma_idx_lt(q, k, a, n);
        lemma_idx(p, k, a);
        lemma_idx(q, k, a);
        let tp = idx(p, k, a);
        let tq = idx(q, k, a);
        assert(bs[p] == bs[q] && marks[p] == marks[q]);
        assert(h[tp] == h[tq]);
        if cs[tp] == c {
            assert(marks[tp / k]);
            let u = choose|u: int| 0 <= u < n * k && cs[u] == c && u / k == q;
            assert(cs[u] == cs[tp]);
            assert(u % k == tp % k);
            lemma_idx_of(u, k, n);
            assert(u == tq);
        }
        if cs[tq] == c {
            assert(marks[tq / k]);
            let u = choose|u: int| 0 <= u < n * k && cs[u] == c && u / k == p;
            assert(cs[u] == cs[tq]);
            assert(u % k == tq % k);
            lemma_idx_of(u, k, n);
            assert(u == tp);
        }
    }
    assert forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && #[trigger] g[x] == #[trigger] g[y] && bs2[x] < b && bs2[y] < b implies bs2[x]
        == bs2[y] by {
        assert(bs2[x] == bs[x] && bs2[y] == bs[y]);
    }
    assert forall|t: int, u: int|
        0 <= t < m && 0 <= u < m && #[trigger] h2[t] == #[trigger] h2[u] && cs[t] < c + 1 && cs[u] < c + 1 implies cs[t]
        == cs[u] by {
        assert(h[t] == h[u]);
    }
}

/// **A block splits the cords.** With the transitions into block `b`
/// marked and the cords split, the targets of a cord's transitions are
/// all in block `b` or all outside it.
proof fn lemma_block_step(
    table: Seq<u16>,
    n: int,
    k: int,
    bs: Seq<u32>,
    cs: Seq<u32>,
    g: Seq<int>,
    h: Seq<int>,
    b: int,
    c: int,
    marks: Seq<bool>,
    csets: int,
    cs2: Seq<u32>,
)
    requires
        blocks_refining(table, n, k, bs, cs, g, h, b, c),
        0 <= n,
        0 < k,
        split_of(cs, marks, csets, cs2),
        c <= csets,
        forall|t: int| 0 <= t < n * k ==> (#[trigger] table[t] as int) < n,
        forall|t: int| 0 <= t < n * k ==> (#[trigger] marks[t] <==> bs[table[t] as int] == b),
    ensures
        blocks_refining(table, n, k, bs, cs2, block_g(g, bs, b), h, b + 1, c),
{
    reveal(blocks_refining);
    let m = n * k;
    let g2 = block_g(g, bs, b);
    assert forall|t: int, u: int| 0 <= t < m && 0 <= u < m && #[trigger] cs2[t] == #[trigger] cs2[u] implies g2[table[t] as int]
        == g2[table[u] as int] by {
        assert(cs[t] == cs[u] && marks[t] == marks[u]);
    }
    assert forall|x: int, y: int|
        0 <= x < n && 0 <= y < n && #[trigger] g2[x] == #[trigger] g2[y] && bs[x] < b + 1 && bs[y] < b + 1 implies bs[x]
        == bs[y] by {
        assert(g[x] == g[y]);
    }
    assert forall|t: int, u: int|
        0 <= t < m && 0 <= u < m && #[trigger] h[t] == #[trigger] h[u] && cs2[t] < c && cs2[u] < c implies cs2[t]
        == cs2[u] by {
        assert(cs2[t] == cs[t] && cs2[u] == cs[u]);
    }
    assert forall|t: int, u: int| 0 <= t < m && 0 <= u < m && #[trigger] cs2[t] == #[trigger] cs2[u] implies h[t]
        == h[u] && t % k == u % k by {
        assert(cs[t] == cs[u]);
    }
}

/// **The refinement ends with a congruence**: with every block and every
/// cord used, two states of a block have, on each symbol, transitions in
/// one cord, whose targets lie in one block.
proof fn lemma_blocks_refined(
    table: Seq<u16>,
    eoi: Seq<bool>,
    stride: int,
    start: u16,
    bs: Seq<u32>,
    cs: Seq<u32>,
    g: Seq<int>,
    h: Seq<int>,
    b: int,
    c: int,
)
    requires
        tables_closed(table, eoi, stride, start),
        blocks_refining(table, eoi.len() as int, stride, bs, cs, g, h, b, c),
        forall|x: int| 0 <= x < eoi.len() ==> #[trigger] bs[x] < b,
        forall|t: int| 0 <= t < eoi.len() * stride ==> #[trigger] cs[t] < c,
        same_eoi(bs, eoi),
    ensures
        congruent(table, eoi, stride, bs),
{
    reveal(blocks_refining);
    reveal(congruent);
    let n = eoi.len() as int;
    assert forall|p: int, q: int, a: int| 0 <= p < n && 0 <= q < n && 0 <= a < stride && bs[p] == bs[q] implies bs[#[trigger] cell(
        table,
        stride,
        p,
        a,
    ) as int] == bs[#[trigger] cell(table, stride, q, a) as int] by {
        lemma_idx_lt(p, stride, a, n);
        lemma_idx_lt(q, stride, a, n);
        let tp = idx(p, stride, a);
        let tq = idx(q, stride, a);
        assert(h[tp] == h[tq]);
        assert(cs[tp] == cs[tq]);
        assert(g[table[tp] as int] == g[table[tq] as int]);
        assert(bs[table[tp] as int] == bs[table[tq] as int]);
    }
}

/// The case the claim is of, as the refinement reads it: `n` states, at
/// least two, each with one verdict, `k` symbols, and every entry of the
/// table a state.
spec fn frame(table: Seq<u16>, eoi: Seq<bool>, stride: int, n: int, k: int) -> bool {
    &&& 2 <= n <= 0x1_0000
    &&& 0 < k
    &&& eoi.len() == n
    &&& stride == k
    &&& table.len() == n * k
    &&& forall|t: int| 0 <= t < n * k ==> (#[trigger] table[t] as int) < n
}

/// The case the claim is of gives the frame: with one verdict a state, the
/// verdicts are the states, and the table's entries, states, are below
/// their number.
proof fn lemma_frame(table: Seq<u16>, eoi: Seq<bool>, stride: int, start: u16, n: int, k: int, width: int)
    requires
        tables_closed(table, eoi, stride, start),
        width == 1,
        n * width == eoi.len(),
        k == stride,
        n * k == table.len(),
    ensures
        frame(table, eoi, stride, n, k),
{
    assert(n * width == n) by (nonlinear_arith)
        requires
            width == 1,
    ;
}

/// The states of a block have one end-of-input verdict.
spec fn same_eoi(bs: Seq<u32>, eoi: Seq<bool>) -> bool {
    &&& bs.len() == eoi.len()
    &&& forall|p: int, q: int|
        0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] bs[p] == #[trigger] bs[q] ==> eoi[p] == eoi[q]
}

/// A split keeps the verdict of a block one.
proof fn lemma_same_eoi_split(bs: Seq<u32>, marks: Seq<bool>, sets0: int, bs2: Seq<u32>, eoi: Seq<bool>)
    requires
        same_eoi(bs, eoi),
        split_of(bs, marks, sets0, bs2),
    ensures
        same_eoi(bs2, eoi),
{
    assert forall|p: int, q: int|
        0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] bs2[p] == #[trigger] bs2[q] implies eoi[p]
        == eoi[q] by {
        assert(bs[p] == bs[q]);
    }
}

/// A state's key says that its verdict is true: its first word has a bit.
spec fn key_true(kv: Seq<u64>) -> bool {
    kv.len() > 0 && kv[0] != 0
}

/// **The numbering of the outputs**, with `q` states numbered: the keys'
/// numbers are below their count and distinct, and each state numbered has
/// the number of a key that says its verdict.
#[verifier::opaque]
spec fn outs_ok(m: Map<Vec<u64>, u32>, outputs: Seq<u32>, eoi: Seq<bool>, q: int) -> bool {
    &&& outputs.len() == q
    &&& forall|k: Vec<u64>| m.contains_key(k) ==> (#[trigger] m[k] as int) < m.len()
    &&& forall|k1: Vec<u64>, k2: Vec<u64>|
        m.contains_key(k1) && m.contains_key(k2) && #[trigger] m[k1] == #[trigger] m[k2] ==> k1 == k2
    &&& forall|p: int|
        0 <= p < q ==> exists|k: Vec<u64>| m.contains_key(k) && m[k] == #[trigger] outputs[p] && key_true(k@) == eoi[p]
}

/// No state is numbered yet.
proof fn lemma_outs_init(m: Map<Vec<u64>, u32>, outputs: Seq<u32>, eoi: Seq<bool>)
    requires
        m == Map::<Vec<u64>, u32>::empty(),
        outputs.len() == 0,
    ensures
        outs_ok(m, outputs, eoi, 0),
{
    reveal(outs_ok);
}

/// One more state is numbered: by its key's number, the next free one if
/// the key is new.
proof fn lemma_outs_step(
    m0: Map<Vec<u64>, u32>,
    m1: Map<Vec<u64>, u32>,
    o0: Seq<u32>,
    o1: Seq<u32>,
    key: Vec<u64>,
    next: u32,
    eoi: Seq<bool>,
    q: int,
)
    requires
        outs_ok(m0, o0, eoi, q),
        0 <= q < eoi.len(),
        key_true(key@) == eoi[q],
        next as int == m0.len(),
        o1 == o0.push(
            if m0.contains_key(key) {
                m0[key]
            } else {
                next
            },
        ),
        m1 == m0.insert(key, o1.last()),
    ensures
        outs_ok(m1, o1, eoi, q + 1),
{
    reveal(outs_ok);
    let o = o1.last();
    if m0.contains_key(key) {
        assert(m1 =~= m0);
    } else {
        assert(m1.len() == m0.len() + 1);
    }
    assert(m1.contains_key(key) && m1[key] == o);
    assert forall|p: int| 0 <= p < q + 1 implies exists|k: Vec<u64>|
        m1.contains_key(k) && m1[k] == #[trigger] o1[p] && key_true(k@) == eoi[p] by {
        if p < q {
            let k = choose|k: Vec<u64>| m0.contains_key(k) && m0[k] == o0[p] && key_true(k@) == eoi[p];
            assert(m1.contains_key(k) && m1[k] == o1[p]);
        } else {
            assert(m1.contains_key(key) && m1[key] == o1[p] && key_true(key@) == eoi[p]);
        }
    }
}

/// The states numbered alike have one verdict.
proof fn lemma_outs_end(m: Map<Vec<u64>, u32>, outputs: Seq<u32>, eoi: Seq<bool>)
    requires
        outs_ok(m, outputs, eoi, eoi.len() as int),
    ensures
        outputs.len() == eoi.len(),
        forall|p: int, q: int|
            0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] outputs[p] == #[trigger] outputs[q] ==> eoi[p]
                == eoi[q],
{
    reveal(outs_ok);
    assert forall|p: int, q: int|
        0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] outputs[p] == #[trigger] outputs[q] implies eoi[p]
        == eoi[q] by {
        let k1 = choose|k: Vec<u64>| m.contains_key(k) && m[k] == outputs[p] && key_true(k@) == eoi[p];
        let k2 = choose|k: Vec<u64>| m.contains_key(k) && m[k] == outputs[q] && key_true(k@) == eoi[q];
        assert(m[k1] == m[k2]);
    }
}

/// State `x` is among `order[lo..hi]`.
spec fn in_run(order: Seq<u32>, lo: int, hi: int, x: int) -> bool {
    exists|a: int| lo <= a < hi && #[trigger] order[a] == x
}

/// One more of the order.
proof fn lemma_in_run_step(order: Seq<u32>, lo: int, hi: int, x: int)
    requires
        lo <= hi,
    ensures
        in_run(order, lo, hi + 1, x) <==> in_run(order, lo, hi, x) || order[hi] == x,
{
    if in_run(order, lo, hi, x) {
        let a = choose|a: int| lo <= a < hi && #[trigger] order[a] == x;
        assert(lo <= a < hi + 1 && order[a] == x);
    }
    if order[hi] == x {
        assert(lo <= hi < hi + 1 && order[hi] == x);
    }
}

/// **The first partition**, with the runs of `order[..i]` split off: a
/// state of them has the verdict of every state of its block.
#[verifier::opaque]
spec fn runs_ok(order: Seq<u32>, i: int, bs: Seq<u32>, eoi: Seq<bool>) -> bool {
    &&& bs.len() == eoi.len()
    &&& forall|x: int, y: int|
        0 <= x < eoi.len() && 0 <= y < eoi.len() && #[trigger] bs[x] == #[trigger] bs[y] && in_run(order, 0, i, x)
            ==> eoi[x] == eoi[y]
}

/// No run is split off yet.
proof fn lemma_runs_init(order: Seq<u32>, bs: Seq<u32>, eoi: Seq<bool>)
    requires
        bs.len() == eoi.len(),
    ensures
        runs_ok(order, 0, bs, eoi),
{
    reveal(runs_ok);
}

/// A run of states numbered alike, marked and split off: a block of one
/// of them holds states of the run only, which have its verdict.
proof fn lemma_runs_step(
    order: Seq<u32>,
    i: int,
    j: int,
    bs: Seq<u32>,
    marks: Seq<bool>,
    sets0: int,
    bs2: Seq<u32>,
    eoi: Seq<bool>,
    outputs: Seq<u32>,
)
    requires
        runs_ok(order, i, bs, eoi),
        0 <= i < j <= order.len(),
        outputs.len() == eoi.len(),
        forall|p: int, q: int|
            0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] outputs[p] == #[trigger] outputs[q] ==> eoi[p]
                == eoi[q],
        forall|a: int|
            i <= a < j ==> (#[trigger] order[a] as int) < eoi.len() && outputs[order[a] as int]
                == outputs[order[i] as int],
        split_of(bs, marks, sets0, bs2),
        forall|x: int| 0 <= x < eoi.len() ==> (#[trigger] marks[x] <==> in_run(order, i, j, x)),
    ensures
        runs_ok(order, j, bs2, eoi),
{
    reveal(runs_ok);
    assert forall|x: int, y: int|
        0 <= x < eoi.len() && 0 <= y < eoi.len() && #[trigger] bs2[x] == #[trigger] bs2[y] && in_run(
            order,
            0,
            j,
            x,
        ) implies eoi[x] == eoi[y] by {
        assert(bs[x] == bs[y] && marks[x] == marks[y]);
        let a = choose|a: int| 0 <= a < j && #[trigger] order[a] == x;
        if a < i {
            assert(in_run(order, 0, i, x));
        } else {
            assert(in_run(order, i, j, x));
            assert(marks[y]);
            let a2 = choose|a2: int| i <= a2 < j && #[trigger] order[a2] == y;
            assert(outputs[order[a] as int] == outputs[order[a2] as int]);
        }
    }
}

/// Every run split off: `order` holds every state, being the states in
/// another order.
proof fn lemma_runs_end(order: Seq<u32>, order0: Seq<u32>, bs: Seq<u32>, eoi: Seq<bool>)
    requires
        runs_ok(order, order.len() as int, bs, eoi),
        order0.len() == eoi.len(),
        forall|i: int| 0 <= i < order0.len() ==> #[trigger] order0[i] == i,
        order.to_multiset() == order0.to_multiset(),
    ensures
        same_eoi(bs, eoi),
{
    reveal(runs_ok);
    order.to_multiset_ensures();
    order0.to_multiset_ensures();
    assert forall|p: int, q: int|
        0 <= p < eoi.len() && 0 <= q < eoi.len() && #[trigger] bs[p] == #[trigger] bs[q] implies eoi[p]
        == eoi[q] by {
        let v = order0[p];
        assert(order0.contains(v));
        assert(order0.to_multiset().count(v) > 0);
        assert(order.to_multiset().count(v) > 0);
        assert(order.contains(v));
        let a = choose|a: int| 0 <= a < order.len() && order[a] == v;
        assert(order[a] == p);
        assert(in_run(order, 0, order.len() as int, p));
    }
}

/// **The cords being laid out**: symbol `c2`'s transitions at positions
/// `c2 * n` to `(c2 + 1) * n`, for the symbols before `c` and, of symbol
/// `c`, the states before `q`; nothing marked.
#[verifier::opaque]
spec fn cords_mid(p: Part, n: int, k: int, c: int, q: int) -> bool {
    let m = n * k;
    &&& 0 < n
    &&& 0 < k
    &&& m <= u32::MAX
    &&& p.elems.len() == m
    &&& p.loc.len() == m
    &&& p.set_of.len() == m
    &&& p.first.len() == m
    &&& p.past.len() == m
    &&& p.marked.len() == m
    &&& forall|s: int| 0 <= s < m ==> #[trigger] p.marked[s] == 0
    &&& p.touched.len() == 0
    &&& 0 <= c <= k
    &&& 0 <= q <= n
    &&& forall|c2: int, q2: int|
        0 <= q2 < n && (0 <= c2 < c || (c2 == c && q2 < q)) ==> p.elems[#[trigger] idx(c2, n, q2)] == idx(q2, k, c2)
    &&& forall|c2: int, q2: int|
        0 <= q2 < n && (0 <= c2 < c || (c2 == c && q2 < q)) ==> p.loc[#[trigger] idx(q2, k, c2)] == idx(c2, n, q2)
            && p.set_of[idx(q2, k, c2)] == c2
    &&& forall|c2: int| 0 <= c2 < c ==> #[trigger] p.first[c2] == c2 * n && p.past[c2] == (c2 + 1) * n
}

/// A new partition of the `n * k` transitions has nothing laid out.
proof fn lemma_cords_start(p: Part, n: int, k: int)
    requires
        0 < n,
        0 < k,
        p.fresh(n * k),
    ensures
        cords_mid(p, n, k, 0, 0),
{
    reveal(cords_mid);
    assert(n * k > 0) by (nonlinear_arith)
        requires
            n > 0,
            k > 0,
    ;
}

/// The transition of state `q` on symbol `c` is laid out.
proof fn lemma_cords_put(p0: Part, p1: Part, n: int, k: int, c: int, q: int)
    requires
        cords_mid(p0, n, k, c, q),
        0 <= c < k,
        0 <= q < n,
        p1 == (Part {
            elems: p0.elems.update(idx(c, n, q), idx(q, k, c) as u32),
            loc: p0.loc.update(idx(q, k, c), idx(c, n, q) as u32),
            set_of: p0.set_of.update(idx(q, k, c), c as u32),
            ..p0
        }),
    ensures
        cords_mid(p1, n, k, c, q + 1),
{
    reveal(cords_mid);
    let m = n * k;
    assert(m == k * n) by (nonlinear_arith)
        requires
            m == n * k,
    ;
    lemma_idx_lt(c, n, q, k);
    lemma_idx_lt(q, k, c, n);
    lemma_idx(c, n, q);
    lemma_idx(q, k, c);
    assert forall|c2: int, q2: int|
        0 <= q2 < n && (0 <= c2 < c || (c2 == c && q2 < q + 1)) implies p1.elems[#[trigger] idx(c2, n, q2)] == idx(
        q2,
        k,
        c2,
    ) by {
        lemma_idx_lt(c2, n, q2, k);
        lemma_idx_lt(q2, k, c2, n);
        lemma_idx(c2, n, q2);
    }
    assert forall|c2: int, q2: int|
        0 <= q2 < n && (0 <= c2 < c || (c2 == c && q2 < q + 1)) implies p1.loc[#[trigger] idx(q2, k, c2)] == idx(
        c2,
        n,
        q2,
    ) && p1.set_of[idx(q2, k, c2)] == c2 by {
        lemma_idx_lt(c2, n, q2, k);
        lemma_idx_lt(q2, k, c2, n);
        lemma_idx(q2, k, c2);
    }
}

/// Symbol `c`'s transitions are laid out, and its set's bounds written.
proof fn lemma_cords_row(p0: Part, p1: Part, n: int, k: int, c: int)
    requires
        cords_mid(p0, n, k, c, n),
        0 <= c < k,
        p1 == (Part {
            first: p0.first.update(c, (c * n) as u32),
            past: p0.past.update(c, ((c + 1) * n) as u32),
            ..p0
        }),
    ensures
        cords_mid(p1, n, k, c + 1, 0),
{
    reveal(cords_mid);
    let m = n * k;
    assert(0 <= c * n && (c + 1) * n <= m && c * n <= (c + 1) * n && c < m) by (nonlinear_arith)
        requires
            m == n * k,
            0 <= c < k,
            0 < n,
    ;
    assert forall|c2: int| 0 <= c2 < c + 1 implies #[trigger] p1.first[c2] == c2 * n && p1.past[c2] == (c2 + 1) * n by {
        if c2 < c {
            assert(p0.first[c2] == c2 * n);
        }
    }
}

/// A transition laid out: where it is, and its symbol's set.
proof fn lemma_cords_elem(p: Part, n: int, k: int, e: int)
    requires
        cords_mid(p, n, k, k, 0),
        0 <= e < n * k,
    ensures
        (p.loc[e] as int) < n * k,
        p.elems[p.loc[e] as int] == e,
        p.set_of[e] == e % k,
        0 <= e % k < k,
        p.first[e % k] <= p.loc[e] < p.past[e % k],
{
    reveal(cords_mid);
    let m = n * k;
    assert(m == k * n) by (nonlinear_arith)
        requires
            m == n * k,
    ;
    lemma_idx_of(e, k, n);
    let q2 = e / k;
    let c2 = e % k;
    lemma_idx_lt(c2, n, q2, k);
    assert(p.loc[idx(q2, k, c2)] == idx(c2, n, q2) && p.set_of[idx(q2, k, c2)] == c2);
    assert(p.elems[idx(c2, n, q2)] == idx(q2, k, c2));
    assert(p.first[c2] == c2 * n);
    assert(p.past[c2] == (c2 + 1) * n);
    assert((c2 + 1) * n == c2 * n + n) by (nonlinear_arith);
}

/// A position laid out: its transition, and whose set it is in.
proof fn lemma_cords_pos(p: Part, n: int, k: int, i: int)
    requires
        cords_mid(p, n, k, k, 0),
        0 <= i < n * k,
    ensures
        (p.elems[i] as int) < n * k,
        p.loc[p.elems[i] as int] == i,
        p.set_of[p.elems[i] as int] == i / n,
        0 <= i / n < k,
{
    reveal(cords_mid);
    let m = n * k;
    assert(m == k * n) by (nonlinear_arith)
        requires
            m == n * k,
    ;
    lemma_idx_of(i, n, k);
    let c2 = i / n;
    let q2 = i % n;
    lemma_idx_lt(q2, k, c2, n);
    assert(p.elems[idx(c2, n, q2)] == idx(q2, k, c2));
    assert(p.loc[idx(q2, k, c2)] == idx(c2, n, q2) && p.set_of[idx(q2, k, c2)] == c2);
}

/// **The cords, laid out**: a partition of the transitions by their
/// symbols, nothing marked.
proof fn lemma_cords_end(p0: Part, p: Part, n: int, k: int)
    requires
        cords_mid(p0, n, k, k, 0),
        p == (Part { sets: k, ..p0 }),
    ensures
        p.inv(),
        p.unmarked(),
        p.n() == n * k,
        p.sets == k,
        forall|t: int| 0 <= t < n * k ==> #[trigger] p.set_of[t] == t % k,
{
    let m = n * k;
    assert(p.elems == p0.elems && p.loc == p0.loc && p.set_of == p0.set_of && p.first == p0.first && p.past == p0.past
        && p.marked == p0.marked && p.touched == p0.touched);
    assert(0 < n && 0 < k && m <= u32::MAX && p.elems.len() == m && p.loc.len() == m && p.set_of.len() == m
        && p.first.len() == m && p.past.len() == m && p.marked.len() == m && p.touched.len() == 0) by {
        reveal(cords_mid);
    }
    assert(m >= k) by (nonlinear_arith)
        requires
            n > 0,
            k > 0,
            m == n * k,
    ;
    assert forall|s: int| 0 <= s < k implies p.first[s] == s * n && p.past[s] == (s + 1) * n && p.marked[s] == 0 && s * n
        <= (s + 1) * n <= m by {
        reveal(cords_mid);
        assert(p0.first[s] == s * n);
        assert(p0.marked[s] == 0);
        assert(s * n <= (s + 1) * n <= n * k) by (nonlinear_arith)
            requires
                0 <= s < k,
                n > 0,
        ;
    }
    assert forall|i: int| 0 <= i < m implies (#[trigger] p.elems[i] as int) < m && p.loc[p.elems[i] as int] == i by {
        lemma_cords_pos(p0, n, k, i);
    }
    assert forall|e: int| 0 <= e < m implies (#[trigger] p.loc[e] as int) < m && p.elems[p.loc[e] as int] == e by {
        lemma_cords_elem(p0, n, k, e);
    }
    assert forall|e: int| 0 <= e < m implies (#[trigger] p.set_of[e] as int) < p.sets && p.first[p.set_of[e] as int]
        <= p.loc[e] < p.past[p.set_of[e] as int] && p.set_of[e] == e % k by {
        lemma_cords_elem(p0, n, k, e);
    }
    assert forall|s: int, i: int|
        #![trigger p.first[s], p.elems[i]]
        0 <= s < p.sets && p.first[s] <= i < p.past[s] implies p.set_of[p.elems[i] as int] == s by {
        assert(p.first[s] == s * n && p.past[s] == (s + 1) * n && (s + 1) * n <= m);
        assert((s + 1) * n == s * n + n) by (nonlinear_arith);
        lemma_cords_pos(p0, n, k, i);
        lemma_idx(s, n, i - s * n);
        assert(i == idx(s, n, i - s * n));
    }
    assert(p.inv()) by {
        reveal(Part::inv);
    }
}

/// How many of the transitions before `t` go to state `q`.
spec fn cnt(table: Seq<u16>, q: int, t: int) -> int
    decreases t,
{
    if t <= 0 {
        0
    } else {
        cnt(table, q, t - 1) + if table[t - 1] == q {
            1int
        } else {
            0int
        }
    }
}

/// How many transitions go to the states before `q`.
spec fn pre(table: Seq<u16>, q: int) -> int
    decreases q,
{
    if q <= 0 {
        0
    } else {
        pre(table, q - 1) + cnt(table, q - 1, table.len() as int)
    }
}

/// Where the counting sort puts transition `t`: after those into the
/// states before its target, and those before it into its target.
spec fn slot(table: Seq<u16>, t: int) -> int {
    pre(table, table[t] as int) + cnt(table, table[t] as int, t)
}

/// A count grows with the transitions counted.
proof fn lemma_cnt_mono(table: Seq<u16>, q: int, t1: int, t2: int)
    requires
        0 <= t1 <= t2,
    ensures
        0 <= cnt(table, q, t1) <= cnt(table, q, t2),
    decreases t2,
{
    if t2 == 0 {
    } else if t1 == t2 {
        lemma_cnt_mono(table, q, t1 - 1, t2 - 1);
    } else {
        lemma_cnt_mono(table, q, t1, t2 - 1);
    }
}

/// A transition into `q` is counted after it.
proof fn lemma_cnt_strict(table: Seq<u16>, q: int, t1: int, t2: int)
    requires
        0 <= t1 < t2,
        table[t1] == q,
    ensures
        0 <= cnt(table, q, t1) < cnt(table, q, t2),
{
    lemma_cnt_mono(table, q, t1 + 1, t2);
    lemma_cnt_mono(table, q, 0, t1);
    assert(cnt(table, q, t1 + 1) == cnt(table, q, t1) + 1);
}

/// The transitions into the states before `q` grow with `q`.
proof fn lemma_pre_mono(table: Seq<u16>, q1: int, q2: int)
    requires
        0 <= q1 <= q2,
    ensures
        0 <= pre(table, q1) <= pre(table, q2),
    decreases q2,
{
    if q2 == 0 {
    } else if q1 == q2 {
        lemma_pre_mono(table, q1 - 1, q2 - 1);
        lemma_cnt_mono(table, q1 - 1, 0, table.len() as int);
    } else {
        lemma_pre_mono(table, q1, q2 - 1);
        lemma_cnt_mono(table, q2 - 1, 0, table.len() as int);
    }
}

/// Each count below the count of the transitions into `q` is that of one
/// of them.
proof fn lemma_cnt_onto(table: Seq<u16>, q: int, t: int, i: int) -> (u: int)
    requires
        0 <= i < cnt(table, q, t),
    ensures
        0 <= u < t,
        table[u] == q,
        cnt(table, q, u) == i,
    decreases t,
{
    if t <= 0 {
        0
    } else if table[t - 1] == q && cnt(table, q, t - 1) == i {
        t - 1
    } else {
        lemma_cnt_onto(table, q, t - 1, i)
    }
}

/// A transition's slot is among its target's.
proof fn lemma_slot_range(table: Seq<u16>, t: int)
    requires
        0 <= t < table.len(),
    ensures
        pre(table, table[t] as int) <= slot(table, t) < pre(table, table[t] as int + 1),
{
    let q = table[t] as int;
    lemma_cnt_strict(table, q, t, table.len() as int);
    assert(pre(table, q + 1) == pre(table, q) + cnt(table, q, table.len() as int));
}

/// Two transitions have two slots.
proof fn lemma_slot_inj(table: Seq<u16>, t1: int, t2: int)
    requires
        0 <= t1 < t2 < table.len(),
    ensures
        slot(table, t1) != slot(table, t2),
{
    let q1 = table[t1] as int;
    let q2 = table[t2] as int;
    lemma_slot_range(table, t1);
    lemma_slot_range(table, t2);
    if q1 == q2 {
        lemma_cnt_strict(table, q1, t1, t2);
    } else if q1 < q2 {
        lemma_pre_mono(table, q1 + 1, q2);
    } else {
        lemma_pre_mono(table, q2 + 1, q1);
    }
}

/// **The counting**, with the transitions before `t` counted: `offs[q +
/// 1]` is how many of them go to state `q`.
#[verifier::opaque]
spec fn counted(table: Seq<u16>, n: int, offs: Seq<u32>, t: int) -> bool {
    &&& offs.len() == n + 1
    &&& offs[0] == 0
    &&& forall|j: int| 1 <= j <= n ==> #[trigger] offs[j] == cnt(table, j - 1, t)
}

/// Nothing is counted yet.
proof fn lemma_counted_init(table: Seq<u16>, n: int, offs: Seq<u32>)
    requires
        0 <= n,
        offs.len() == n + 1,
        forall|j: int| 0 <= j <= n ==> #[trigger] offs[j] == 0,
    ensures
        counted(table, n, offs, 0),
{
    reveal(counted);
}

/// Transition `t` is counted.
proof fn lemma_counted_step(table: Seq<u16>, n: int, offs0: Seq<u32>, offs1: Seq<u32>, t: int)
    requires
        counted(table, n, offs0, t),
        0 <= t < table.len(),
        (table[t] as int) < n,
        offs0[table[t] as int + 1] < u32::MAX,
        offs1 == offs0.update(table[t] as int + 1, (offs0[table[t] as int + 1] + 1) as u32),
    ensures
        counted(table, n, offs1, t + 1),
{
    reveal(counted);
    assert forall|j: int| 1 <= j <= n implies #[trigger] offs1[j] == cnt(table, j - 1, t + 1) by {
        assert(cnt(table, j - 1, t + 1) == cnt(table, j - 1, t) + if table[t] == j - 1 {
            1int
        } else {
            0int
        });
    }
}

/// **The sums**, with the entries before `i` summed: `offs[j]` is how
/// many transitions go to the states before `j`.
#[verifier::opaque]
spec fn summed(table: Seq<u16>, n: int, offs: Seq<u32>, i: int) -> bool {
    &&& offs.len() == n + 1
    &&& forall|j: int| 0 <= j < i && j <= n ==> #[trigger] offs[j] == pre(table, j)
    &&& forall|j: int| i <= j <= n ==> #[trigger] offs[j] == cnt(table, j - 1, table.len() as int)
}

/// Every transition counted, the first entry is summed.
proof fn lemma_summed_init(table: Seq<u16>, n: int, offs: Seq<u32>)
    requires
        counted(table, n, offs, table.len() as int),
    ensures
        summed(table, n, offs, 1),
{
    reveal(counted);
    reveal(summed);
}

/// Entry `i` is summed.
proof fn lemma_summed_step(table: Seq<u16>, n: int, offs0: Seq<u32>, offs1: Seq<u32>, i: int)
    requires
        summed(table, n, offs0, i),
        1 <= i <= n,
        offs0[i] + offs0[i - 1] <= u32::MAX,
        offs1 == offs0.update(i, (offs0[i] + offs0[i - 1]) as u32),
    ensures
        summed(table, n, offs1, i + 1),
{
    reveal(summed);
    assert(offs0[i - 1] == pre(table, i - 1));
    assert(offs0[i] == cnt(table, i - 1, table.len() as int));
    assert(pre(table, i) == pre(table, i - 1) + cnt(table, i - 1, table.len() as int));
}

/// **The placing**, with the transitions before `t` placed: each is in
/// its slot, and `fill[q]` is state `q`'s next free slot.
#[verifier::opaque]
spec fn placed(table: Seq<u16>, n: int, offs: Seq<u32>, fill: Seq<u32>, incoming: Seq<u32>, t: int) -> bool {
    &&& offs.len() == n + 1
    &&& fill.len() == n + 1
    &&& forall|q: int| 0 <= q <= n ==> #[trigger] offs[q] == pre(table, q)
    &&& forall|q: int| 0 <= q < n ==> #[trigger] fill[q] == pre(table, q) + cnt(table, q, t)
    &&& forall|u: int| 0 <= u < t ==> 0 <= #[trigger] slot(table, u) < incoming.len() && incoming[slot(table, u)] == u
}

/// Nothing is placed yet.
proof fn lemma_placed_init(table: Seq<u16>, n: int, offs: Seq<u32>, fill: Seq<u32>, incoming: Seq<u32>)
    requires
        summed(table, n, offs, n + 1),
        fill == offs,
    ensures
        placed(table, n, offs, fill, incoming, 0),
{
    reveal(summed);
    reveal(placed);
}

/// Transition `t` is placed.
proof fn lemma_placed_step(
    table: Seq<u16>,
    n: int,
    offs: Seq<u32>,
    fill0: Seq<u32>,
    fill1: Seq<u32>,
    inc0: Seq<u32>,
    inc1: Seq<u32>,
    t: int,
)
    requires
        placed(table, n, offs, fill0, inc0, t),
        0 <= t < table.len(),
        t <= u32::MAX,
        (table[t] as int) < n,
        (fill0[table[t] as int] as int) < inc0.len(),
        fill0[table[t] as int] < u32::MAX,
        inc1 == inc0.update(fill0[table[t] as int] as int, t as u32),
        fill1 == fill0.update(table[t] as int, (fill0[table[t] as int] + 1) as u32),
    ensures
        placed(table, n, offs, fill1, inc1, t + 1),
{
    reveal(placed);
    let h = table[t] as int;
    assert(fill0[h] == slot(table, t));
    assert forall|q: int| 0 <= q < n implies #[trigger] fill1[q] == pre(table, q) + cnt(table, q, t + 1) by {
        assert(cnt(table, q, t + 1) == cnt(table, q, t) + if table[t] == q {
            1int
        } else {
            0int
        });
    }
    assert forall|u: int| 0 <= u < t + 1 implies 0 <= #[trigger] slot(table, u) < inc1.len() && inc1[slot(table, u)]
        == u by {
        if u < t {
            lemma_slot_inj(table, u, t);
        }
    }
}

/// Transition `t` is among `incoming[lo..hi]`.
spec fn from_slots(incoming: Seq<u32>, lo: int, hi: int, t: int) -> bool {
    exists|j: int| lo <= j < hi && #[trigger] incoming[j] == t
}

/// One more slot.
proof fn lemma_from_slots_step(incoming: Seq<u32>, lo: int, hi: int, t: int)
    requires
        lo <= hi,
    ensures
        from_slots(incoming, lo, hi + 1, t) <==> from_slots(incoming, lo, hi, t) || incoming[hi] == t,
{
    if from_slots(incoming, lo, hi, t) {
        let j = choose|j: int| lo <= j < hi && #[trigger] incoming[j] == t;
        assert(lo <= j < hi + 1 && incoming[j] == t);
    }
    if incoming[hi] == t {
        assert(lo <= hi < hi + 1 && incoming[hi] == t);
    }
}

/// Slot `j` is among state `q`'s.
spec fn in_slots(offs: Seq<u32>, q: int, j: int) -> bool {
    offs[q] <= j < offs[q + 1]
}

/// **The transitions into each state**: `incoming[offs[q]..offs[q + 1]]`
/// are the transitions into state `q`, and every transition into it is
/// among them.
#[verifier::opaque]
spec fn incoming_ok(table: Seq<u16>, n: int, offs: Seq<u32>, incoming: Seq<u32>) -> bool {
    &&& offs.len() == n + 1
    &&& forall|q: int| 0 <= q < n ==> #[trigger] offs[q] <= offs[q + 1]
    &&& forall|q: int, j: int|
        0 <= q < n && #[trigger] in_slots(offs, q, j) ==> j < incoming.len() && (incoming[j] as int) < table.len()
            && table[incoming[j] as int] == q
    &&& forall|t: int|
        0 <= t < table.len() && (#[trigger] table[t] as int) < n ==> from_slots(
            incoming,
            offs[table[t] as int] as int,
            offs[table[t] as int + 1] as int,
            t,
        )
}

/// Every transition placed, the slots of a state are the transitions
/// into it.
proof fn lemma_placed_end(table: Seq<u16>, n: int, offs: Seq<u32>, fill: Seq<u32>, incoming: Seq<u32>)
    requires
        placed(table, n, offs, fill, incoming, table.len() as int),
    ensures
        incoming_ok(table, n, offs, incoming),
{
    reveal(placed);
    let len = table.len() as int;
    assert forall|q: int| 0 <= q < n implies #[trigger] offs[q] <= offs[q + 1] by {
        lemma_cnt_mono(table, q, 0, len);
        assert(pre(table, q + 1) == pre(table, q) + cnt(table, q, len));
        assert(offs[q + 1] == pre(table, q + 1));
    }
    assert forall|q: int, j: int|
        0 <= q < n && #[trigger] in_slots(offs, q, j) implies j < incoming.len() && (incoming[j] as int) < table.len()
        && table[incoming[j] as int] == q by {
        assert(pre(table, q + 1) == pre(table, q) + cnt(table, q, len));
        assert(offs[q + 1] == pre(table, q + 1));
        let u = lemma_cnt_onto(table, q, len, j - pre(table, q));
        assert(slot(table, u) == j);
    }
    assert forall|t: int| 0 <= t < table.len() && (#[trigger] table[t] as int) < n implies from_slots(
        incoming,
        offs[table[t] as int] as int,
        offs[table[t] as int + 1] as int,
        t,
    ) by {
        let q = table[t] as int;
        lemma_slot_range(table, t);
        assert(offs[q] == pre(table, q));
        assert(offs[q + 1] == pre(table, q + 1));
        let j = slot(table, t);
        assert(incoming[j] == t);
    }
    assert(offs.len() == n + 1);
    reveal(incoming_ok);
}

/// State `q` is the source of a transition among `elems[lo..hi]`.
spec fn sources(elems: Seq<u32>, k: int, lo: int, hi: int, q: int) -> bool {
    exists|i: int| lo <= i < hi && (#[trigger] elems[i]) as int / k == q
}

/// One more transition.
proof fn lemma_sources_step(elems: Seq<u32>, k: int, lo: int, hi: int, q: int)
    requires
        lo <= hi,
    ensures
        sources(elems, k, lo, hi + 1, q) <==> sources(elems, k, lo, hi, q) || elems[hi] as int / k == q,
{
    if sources(elems, k, lo, hi, q) {
        let i = choose|i: int| lo <= i < hi && (#[trigger] elems[i]) as int / k == q;
        assert(lo <= i < hi + 1 && elems[i] as int / k == q);
    }
    if elems[hi] as int / k == q {
        assert(lo <= hi < hi + 1 && elems[hi] as int / k == q);
    }
}

/// The sources of the transitions of cord `c`, marked: what
/// `lemma_cord_step` asks of the marks.
proof fn lemma_sources_end(p: Part, n: int, k: int, c: int, marks: Seq<bool>)
    requires
        p.inv(),
        0 < n,
        0 < k,
        p.n() == n * k,
        0 <= c < p.sets,
        marks.len() == n,
        forall|q: int|
            0 <= q < n ==> (#[trigger] marks[q] <==> sources(p.elems, k, p.first[c] as int, p.past[c] as int, q)),
    ensures
        forall|q: int|
            0 <= q < n && #[trigger] marks[q] ==> exists|t: int| 0 <= t < n * k && p.set_of[t] == c && t / k == q,
        forall|t: int| 0 <= t < n * k && #[trigger] p.set_of[t] == c ==> marks[t / k],
{
    lemma_bounds(p);
    lemma_set_range(p, c);
    assert forall|q: int| 0 <= q < n && #[trigger] marks[q] implies exists|t: int|
        0 <= t < n * k && p.set_of[t] == c && t / k == q by {
        let i = choose|i: int| p.first[c] <= i < p.past[c] && (#[trigger] p.elems[i]) as int / k == q;
        lemma_member(p, c, i);
        let t = p.elems[i] as int;
        assert(0 <= t < n * k && p.set_of[t] == c && t / k == q);
    }
    assert forall|t: int| 0 <= t < n * k && #[trigger] p.set_of[t] == c implies marks[t / k] by {
        lemma_idx_of(t, k, n);
        let i = p.loc[t] as int;
        assert(p.first[c] <= i < p.past[c]);
        assert(p.elems[i] == t);
        assert(sources(p.elems, k, p.first[c] as int, p.past[c] as int, t / k));
    }
}

/// Transition `t` goes to a state among `elems[lo..hi]`.
spec fn into(table: Seq<u16>, elems: Seq<u32>, lo: int, hi: int, t: int) -> bool {
    exists|i: int| lo <= i < hi && #[trigger] elems[i] == table[t]
}

/// One more state: the transitions into it are those of its slots.
proof fn lemma_into_step(
    table: Seq<u16>,
    n: int,
    offs: Seq<u32>,
    incoming: Seq<u32>,
    elems: Seq<u32>,
    lo: int,
    i: int,
    t: int,
)
    requires
        incoming_ok(table, n, offs, incoming),
        lo <= i,
        0 <= t < table.len(),
        (table[t] as int) < n,
        (elems[i] as int) < n,
    ensures
        into(table, elems, lo, i + 1, t) <==> into(table, elems, lo, i, t) || from_slots(
            incoming,
            offs[elems[i] as int] as int,
            offs[elems[i] as int + 1] as int,
            t,
        ),
{
    reveal(incoming_ok);
    let q = elems[i] as int;
    if from_slots(incoming, offs[q] as int, offs[q + 1] as int, t) {
        let j = choose|j: int| offs[q] <= j < offs[q + 1] && #[trigger] incoming[j] == t;
        assert(in_slots(offs, q, j));
        assert(table[incoming[j] as int] == q);
        assert(lo <= i < i + 1 && elems[i] == table[t]);
    }
    if into(table, elems, lo, i, t) {
        let i2 = choose|i2: int| lo <= i2 < i && #[trigger] elems[i2] == table[t];
        assert(lo <= i2 < i + 1 && elems[i2] == table[t]);
    }
    if into(table, elems, lo, i + 1, t) && !into(table, elems, lo, i, t) {
        let i2 = choose|i2: int| lo <= i2 < i + 1 && #[trigger] elems[i2] == table[t];
        assert(i2 == i);
    }
}

/// The transitions into the states of block `b`, marked: what
/// `lemma_block_step` asks of the marks.
proof fn lemma_into_end(p: Part, table: Seq<u16>, n: int, k: int, b: int, marks: Seq<bool>)
    requires
        p.inv(),
        p.n() == n,
        0 <= b < p.sets,
        table.len() == n * k,
        forall|t: int| 0 <= t < n * k ==> (#[trigger] table[t] as int) < n,
        forall|t: int|
            0 <= t < n * k ==> (#[trigger] marks[t] <==> into(table, p.elems, p.first[b] as int, p.past[b] as int, t)),
    ensures
        forall|t: int| 0 <= t < n * k ==> (#[trigger] marks[t] <==> p.set_of[table[t] as int] == b),
{
    lemma_bounds(p);
    lemma_set_range(p, b);
    assert forall|t: int| 0 <= t < n * k implies (#[trigger] marks[t] <==> p.set_of[table[t] as int] == b) by {
        let x = table[t] as int;
        if into(table, p.elems, p.first[b] as int, p.past[b] as int, t) {
            let i = choose|i: int| p.first[b] <= i < p.past[b] && #[trigger] p.elems[i] == table[t];
            lemma_member(p, b, i);
        }
        if p.set_of[x] == b {
            let i = p.loc[x] as int;
            assert(p.first[b] <= i < p.past[b]);
            assert(p.elems[i] == table[t]);
        }
    }
}

/// States `x` and `y` are numbered alike, or neither is numbered: what
/// `outputs.get(x) == outputs.get(y)` says.
spec fn same_out(outputs: Seq<u32>, x: int, y: int) -> bool {
    if x < outputs.len() {
        y < outputs.len() && outputs[x] == outputs[y]
    } else {
        y >= outputs.len()
    }
}

/// State `q`'s slots are a range of `incoming`.
proof fn lemma_slots(table: Seq<u16>, n: int, offs: Seq<u32>, incoming: Seq<u32>, q: int)
    requires
        incoming_ok(table, n, offs, incoming),
        0 <= q < n,
    ensures
        offs.len() == n + 1,
        offs[q] <= offs[q + 1],
{
    reveal(incoming_ok);
}

} // verus!

#[cfg(test)]
mod tests;

// Verus only (P4): the simulation, the tables against the NFA's threads
// (`lemma_tables_decide`, `lemma_tables_closed`); erased by plain rustc.
#[cfg(verus_keep_ghost)]
mod sim;
