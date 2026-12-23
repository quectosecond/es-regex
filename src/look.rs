//! Lookarounds: one linear pass each (`ARCHITECTURE.md`, "Lookarounds:
//! one linear pass each"), following Mamouras and Chattopadhyay (POPL
//! 2024) and Barrière and Pit-Claudel (PLDI 2024) without their capture
//! machinery.
//!
//! **The semantics** is the set semantics of `ARCHITECTURE.md` ("The
//! premise"), for patterns with no backreference anywhere: a lookaround is
//! a zero-width condition at a boundary. A lookahead with body L holds at
//! boundary i (0 to n, on a subject of n code points) when some `s[i..j]`
//! is in L; a lookbehind with body B when some `s[j..i]` is in B; a
//! negative one when the positive one does not. "In L" is read in the
//! whole subject: an assertion in a body (`^`, `$`, `\b`, ...) is decided
//! by absolute position, with both neighbours known, and a lookaround
//! nested in a body by its own truth there.
//!
//! **One pass per lookaround**, innermost first (the IR numbers them so):
//! each fills a **row**, the lookaround's truth at every boundary,
//! reading the rows of the lookarounds nested in its body as it reads
//! assertions. A lookbehind's pass reads the subject left to right with
//! an automaton for `Σ*·B` (Σ every code point, line terminators
//! included): a new thread at every boundary, and the boundaries where a
//! thread completes B are those where the lookbehind holds. A lookahead's
//! pass reads it right to left with an automaton for `Σ*·rev(L)`, the
//! body's NFA built reversed (`nfa.rs`, [`Nfa::body`]), which finds, at
//! every boundary i, whether some `s[i..j]` is in L. A lookaround that a
//! counted repetition copies is still one node, one row: its truth at a
//! boundary does not depend on which copy asks; the copies the
//! backreference product makes (`backref.rs`) are nodes of their own under
//! the lookaround's index, equal to it, and read its one row too. Then the
//! **main pass**, the pattern's own NFA, reads the rows as guards
//! ([`Inst::Look`]).
//!
//! **Each pass is planned like a pattern** (`dfa.rs`): on L1, a DFA built
//! at compile time whose symbol is a class and the bits of the inner
//! lookarounds at the boundary, which outputs the row's bit at every
//! boundary, where it fits the budget; else on L3 (`pikevm.rs`, [`pass`]).
//! So is the main pass: L1 reading the bits of the lookarounds it tests
//! (at most [`MAX_LOOK_BITS`]), else L3. L0's shapes do not apply.
//!
//! **The budget** of the pattern's k + 1 automata is shared ([`Shared`]):
//! [`Options::max_dfa_bytes`] for all their tables, and twice one DFA's
//! work limits ([`SHARED_WORK`], [`Work`]) for their construction and
//! their alphabets. The main pass is built first, then the passes,
//! innermost first; each automaton may spend at most one DFA's limits and
//! an equal share of the work left among the automata still to build, so
//! that a construction refused after spending all it was allowed leaves
//! every later one at least as much: each gets at least 1/(k + 1) of the
//! whole, and the main pass the first claim on the bytes. One whose share
//! is 0 is not built.
//!
//! **The intervals** of the sets are the IR's, and each NFA holds only
//! those of the sets it reads (`nfa.rs`): a set node belongs to the
//! pattern's NFA or to one body's, so the NFAs hold no more intervals in
//! all than the IR's set nodes, whatever k.
//!
//! **A shortcut** for the census's commonest shape, a leading `^(?!...)`:
//! a lookahead consulted only at boundary 0 ([`only_at_start`] says when)
//! is evaluated once, by a search of its body as written, anchored at
//! boundary 0, which stops at the first match or once no thread is left
//! ([`First`]; on L1 where it fits, else L3), and only its row's bit 0 is
//! set. Its full pass is not built, but for the checks (`cfg(test)` and the
//! fuzz crate's `es_regex_fuzzing`): the full passes on L3 remain the
//! oracle the tests compare the plan with. Leading lookaheads built into
//! the main DFA as an intersection (`ARCHITECTURE.md`'s second shortcut)
//! are not done.
//!
//! **The rows** are k·(n + 1) bits in all, row m from word m·w, with
//! w = ⌊n / 64⌋ + 1 words a row. Up to [`STACK_WORDS`] words they live in
//! an array on the stack, so a subject of at most 63 code points (64
//! boundaries, one `u64` a row) needs no heap for them with up to 64
//! lookarounds; past that, one buffer per call. Nothing is shared between
//! calls: the compiled pattern stays immutable.
//!
//! **The bound.** A pass on L3 is an L3 run over the subject that never
//! stops early, at most 4·(E_m + 1)·(n + 1) steps for a body of expanded
//! size E_m <= E (`pikevm.rs`); on L1, at most n + 1 table steps. The main
//! pass takes at most 4·(E + 1)·(n + 1) steps on L3 and n + 1 on L1. So
//! `is_match` takes at most **4·(k + 1)·(E + 1)·(n + 1)** steps, and
//! **(k + 1)·(n + 1)** table steps when every pass and the main pass run
//! on L1; the tests count both.
//!
//! [`Inst::Look`]: crate::nfa::Inst::Look
//! [`pass`]: crate::pikevm::pass
//! [`Options::max_dfa_bytes`]: crate::Options::max_dfa_bytes

use alloc::vec;
use alloc::vec::Vec;

#[cfg(doc)]
use crate::dfa::MAX_LOOK_BITS;
use crate::dfa::{self, Dfa, Mode, Refusal, Work};
use crate::ir::{Ir, IrKind};
use crate::nfa::{BuildError, Inst, Nfa, Pc};
use crate::options::Options;
use crate::pikevm::{self, set_bit, Counter, NoCount, Rows};

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The rows of a call fit an array of this many words on the stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const STACK_WORDS: usize = 64;

/// The work a pattern's automata share, in units of one DFA's own limits
/// ([`Work::one`]): for the construction, [`Options::max_dfa_states`]
/// times the work per state; for the alphabets, the work one alphabet may
/// take.
///
/// [`Options::max_dfa_states`]: crate::Options::max_dfa_states
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SHARED_WORK: u64 = 2;

/// One lookaround's pass.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Pass {
    /// A lookbehind (read left to right), or a lookahead (right to left).
    pub(crate) behind: bool,
    /// The row holds where the body does not match.
    pub(crate) negative: bool,
    /// How the plan computes the row.
    pub(crate) how: How,
}

/// How the plan computes a lookaround's row.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum How {
    /// A full pass over the subject: the body's NFA, reversed for a
    /// lookahead, and the pass on L1, or why it runs on L3.
    Full { nfa: Nfa, dfa: Result<Dfa, Refusal> },
    /// The shortcut of a lookahead consulted only at boundary 0, which
    /// sets the row's bit there alone.
    First(First),
}

/// The shortcut for a lookahead consulted only at boundary 0: whether the
/// body matches some prefix of the subject, by a search from boundary 0
/// that stops at the first match or once no thread is left, in place of
/// the pass (`ARCHITECTURE.md`, "Shortcuts the census asks for").
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct First {
    /// The body's NFA as written.
    pub(crate) nfa: Nfa,
    /// Its anchored search on L1, or why it runs on L3.
    pub(crate) dfa: Result<Dfa, Refusal>,
    /// The body reversed: the NFA of the full pass the shortcut replaces,
    /// built only for the checks, whose oracle runs every pass in full on
    /// L3.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) full: Nfa,
}

/// The lookarounds whose rows `nfa` reads, of `k`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn reads(nfa: &Nfa, k: usize) -> Vec<bool> {
    let mut out = vec![false; k];
    for i in &nfa.insts {
        if let Inst::Look { index, .. } = *i {
            if let Some(x) = out.get_mut(index as usize) {
                *x = true;
            }
        }
    }
    out
}

/// Which lookarounds are consulted only at boundary 0, so that only their
/// bit there decides anything: those the pattern's NFA `main` reads, when
/// every path of `main` meets `^` (the input's start) before it consumes a
/// code point or matches, and never read on a path after a code point is
/// consumed. A thread that reads one at another boundary is a new one,
/// which dies at the `^` still ahead of it whatever the bit says; so the
/// row may hold only the bit at boundary 0, and the rest clear. No pass
/// reads such a row: a lookaround node is compiled into the NFA of the
/// nearest body around it, or into the pattern's if there is none, so one
/// that `main` reads is nested in no body ([`Looks::new`] checks it of
/// every body it builds). Only lookaheads take the shortcut.
// Verus (P3b): the walk ends because each instruction is marked seen
// once, and pushes at most two (the measure: three per instruction not
// yet seen, and one per entry of the stack). The stack starts from a loop
// over the instructions, where it was collected from `filter_map` (which
// this Verus's vstd does not specify), and a split's two targets are
// pushed one by one, where they were by `extend` of an array (nor
// `Vec::extend`); the same targets in the same order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn only_at_start(main: &Nfa, k: usize) -> Vec<bool> {
    let mut ok = if dfa::anchored(main, false) {
        reads(main, k)
    } else {
        vec![false; k]
    };
    // Every instruction reachable once a code point is consumed.
    let mut seen = vec![false; main.len()];
    let mut stack: Vec<Pc> = Vec::new();
    for i in main.insts.iter() {
        if let Inst::Set { next, .. } = *i {
            stack.push(next);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost n = seen@.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            seen@.len() == n,
        decreases 3 * unseen(seen@) + stack@.len(),
    ))]
    while let Some(pc) = stack.pop() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = seen@; }
        let Some(s) = seen.get_mut(pc as usize) else {
            continue;
        };
        if core::mem::replace(s, true) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(seen@ =~= before); }
            continue;
        }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_unseen_mark(before, pc as int); }
        match main.insts.get(pc as usize) {
            Some(&Inst::Split(x, y)) => {
                stack.push(x);
                stack.push(y);
            }
            Some(&Inst::Assert(_, next) | &Inst::Set { next, .. }) => stack.push(next),
            Some(&Inst::Look { index, next }) => {
                if let Some(x) = ok.get_mut(index as usize) {
                    *x = false;
                }
                stack.push(next);
            }
            Some(Inst::Match) | None => {}
        }
    }
    ok
}

/// The budget a pattern's automata share (the module's "The budget"):
/// the bytes of all their tables, and the work left for their
/// construction and alphabets, of which each automaton may spend an equal
/// share among those still to build.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Shared {
    /// The options, with `max_dfa_bytes` the bytes left.
    opts: Options,
    /// The work left.
    work: Work,
    /// The automata still to build.
    left: u64,
}

impl Shared {
    /// The budget of `automata` automata under `opts`.
    // Verus (P3b): the marker before the specification lets this Verus
    // find an associated function without a receiver that has a
    // postcondition; rustc never sees it.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            automata <= u64::MAX ==> r.left == automata,
    ))]
    fn new(opts: &Options, automata: usize) -> Self {
        let one = Work::one(opts);
        Self {
            opts: opts.clone(),
            work: Work {
                construction: one.construction.saturating_mul(SHARED_WORK),
                alphabet: one.alphabet.saturating_mul(SHARED_WORK),
            },
            left: u64::try_from(automata).unwrap_or(u64::MAX),
        }
    }

    /// Builds the next automaton's DFA, of `nfa` for `mode`, within the
    /// bytes left and its share of the work left (and one DFA's limits,
    /// which [`Dfa::with_mode`] applies), and takes what it spent from
    /// both; not at all if its share is 0.
    // Verus (P3b): proven: the budget only shrinks, the bytes left and the
    // work left alike, whatever the construction did with its share; one
    // automaton fewer is left to build; a DFA built passed its validator.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            final(self).opts == (Options { max_dfa_bytes: final(self).opts.max_dfa_bytes, ..old(self).opts }),
            final(self).opts.max_dfa_bytes <= old(self).opts.max_dfa_bytes,
            final(self).work.construction <= old(self).work.construction,
            final(self).work.alphabet <= old(self).work.alphabet,
            final(self).left == (if old(self).left > 0 { old(self).left - 1 } else { 0 }),
            r matches Ok(d) ==> d.wf(),
    ))]
    fn build(&mut self, nfa: &Nfa, mode: Mode) -> Result<Dfa, Refusal> {
        let left = self.left.max(1);
        self.left = self.left.saturating_sub(1);
        let given = Work {
            construction: self.work.construction / left,
            alphabet: self.work.alphabet / left,
        };
        if given.construction == 0 {
            return Err(Refusal::Work);
        }
        if given.alphabet == 0 {
            return Err(Refusal::Classes);
        }
        let mut share = given;
        let d = Dfa::with_mode(nfa, &self.opts, mode, &mut share, true);
        self.work.construction = self
            .work
            .construction
            .saturating_sub(given.construction.saturating_sub(share.construction));
        self.work.alphabet = self
            .work
            .alphabet
            .saturating_sub(given.alphabet.saturating_sub(share.alphabet));
        if let Ok(d) = &d {
            let used = u32::try_from(d.bytes()).unwrap_or(u32::MAX);
            self.opts.max_dfa_bytes = self.opts.max_dfa_bytes.saturating_sub(used);
        }
        d
    }
}

/// The passes of a pattern's lookarounds, by index, innermost first, and
/// the main pass's L1.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Looks {
    pub(crate) passes: Vec<Pass>,
    /// The main pass on L1, reading the rows' bits, or why it runs on L3.
    pub(crate) main: Result<Dfa, Refusal>,
}

impl First {
    /// Whether the body matches some prefix of `haystack`, reading the
    /// inner lookarounds' `rows`: on L1 where built (at most n + 1 table
    /// steps), else on L3 (at most 4·(E_m + 1)·(n + 1) steps).
    // Verus (P2): as a pass on L3 of the body's NFA, or n + 1 on L1.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(steps): Tracked<&mut nat>
        requires
            built_wf(self.dfa),
        ensures
            pikevm::l3_bound(*old(steps), *final(steps), self.nfa.insts@.len(), haystack@.len(), haystack@.len() + 1),
    ))]
    fn holds<C: Counter, R: Rows>(&self, haystack: &str, rows: &R, count: &mut C) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! { pikevm::lemma_l3_bound(self.nfa.insts@.len(), haystack@.len(), haystack@.len() + 1); }
        match &self.dfa {
            Ok(d) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut *steps));
                d.run_rows(haystack, rows, count)
            }
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut *steps));
                pikevm::run_anchored_rows(&self.nfa, haystack, rows, count)
            }
        }
    }
}

impl Pass {
    /// The shortcut, if the lookahead takes it.
    pub(crate) fn first(&self) -> Option<&First> {
        match &self.how {
            How::First(f) => Some(f),
            How::Full { .. } => None,
        }
    }

    /// The plan's L1 for this lookaround: the shortcut's search, or the
    /// pass; or why it runs on L3.
    pub(crate) fn dfa(&self) -> &Result<Dfa, Refusal> {
        match &self.how {
            How::First(f) => &f.dfa,
            How::Full { dfa, .. } => dfa,
        }
    }

    /// The NFA of the full pass, the body reversed for a lookahead: the
    /// oracle's.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn full_nfa(&self) -> &Nfa {
        match &self.how {
            How::First(f) => &f.full,
            How::Full { nfa, .. } => nfa,
        }
    }

    /// Fills `out` (clear, at least n + 1 bits) by the plan, reading the
    /// inner lookarounds' `rows`: a shortcut's bit at boundary 0 alone,
    /// else the pass on L1 where built, else on L3.
    // Verus (P2): each lookaround's row within a pass's bound on L3 for its
    // body's NFA, 4·(E_m + 1)·(n + 1) for any E_m with L_m <= 2·E_m, or
    // n + 1 on L1: asserted of its own counter at its end, as its caller,
    // a closure, may not pass it one (`main_pass`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.wf(),
    ))]
    fn by_plan<C: Counter, R: Rows>(
        &self,
        haystack: &str,
        n: usize,
        rows: &R,
        out: &mut [u64],
        count: &mut C,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let tracked mut steps: nat = 0nat; }
        #[cfg(verus_keep_ghost)]
        proof! { pikevm::lemma_l3_bound(self.nfa_len(), haystack@.len(), haystack@.len() + 1); }
        match &self.how {
            How::First(f) => {
                if {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Tracked(&mut steps));
                    f.holds(haystack, rows, count)
                } != self.negative
                {
                    set_bit(out, 0);
                }
            }
            How::Full { dfa: Ok(d), .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut steps));
                d.pass(haystack, n, self.negative, rows, out, count)
            }
            How::Full { nfa, .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut steps));
                pikevm::pass(
                    nfa,
                    haystack,
                    n,
                    !self.behind,
                    self.negative,
                    rows,
                    out,
                    count,
                )
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(pikevm::l3_bound(0, steps, self.nfa_len(), haystack@.len(), haystack@.len() + 1)); }
    }

    /// Fills `out` by the full pass on L3: the oracle.
    #[cfg(any(test, es_regex_fuzzing))]
    fn on_l3<C: Counter, R: Rows>(
        &self,
        haystack: &str,
        n: usize,
        rows: &R,
        out: &mut [u64],
        count: &mut C,
    ) {
        pikevm::pass(
            self.full_nfa(),
            haystack,
            n,
            !self.behind,
            self.negative,
            rows,
            out,
            count,
        );
    }

    /// The bytes the pass holds on the heap in a default build (the
    /// shortcut's full NFA, built for the checks only, not counted).
    #[cfg(test)]
    fn heap_bytes(&self) -> usize {
        let dfa = |d: &Result<Dfa, Refusal>| d.as_ref().map_or(0, Dfa::heap_bytes);
        match &self.how {
            How::First(f) => f.nfa.heap_bytes() + dfa(&f.dfa),
            How::Full { nfa, dfa: d } => nfa.heap_bytes() + dfa(d),
        }
    }
}

impl Looks {
    /// The passes of every lookaround of `ir`, and the main pass of its
    /// NFA `main`, each on L1 where it fits the shared budget of `opts`:
    /// the main pass first, then the passes, innermost first.
    // Verus (P3b): proven: one pass per lookaround of the IR, and every DFA
    // of the plan passed its validator. The nodes and the passes are visited
    // by index, where they were by `enumerate` (which this Verus's vstd does
    // not specify), and the slots gathered by a loop that stops at the first
    // empty one, where they were collected into an `Option<Vec<_>>` (whose
    // `FromIterator` it does not specify either), which stops there too;
    // a node's kind and sign are compared one by one, where they were as
    // tuples, and the loop over the nodes goes on by `if let` and `else`,
    // where it did by `continue` (which this Verus does not support in a
    // `for` loop). The same nodes, in the same order, with the same errors.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            ir.wf(),
        ensures
            r matches Ok(l) ==> l.wf() && l.passes@.len() == ir.lookarounds,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn new(ir: &Ir, main: &Nfa, opts: &Options) -> Result<Self, BuildError> {
        let k = ir.lookarounds as usize;
        let sizes = ir.sizes();
        // (node, behind, negative) by index.
        let mut nodes: Vec<Option<(u32, bool, bool)>> = vec![None; k];
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                nodes@.len() == k,
        ))]
        for i in 0..ir.nodes.len() {
            if let IrKind::Look {
                behind,
                negative,
                index,
                ..
            } = ir.nodes[i].kind
            {
                let slot = nodes.get_mut(index as usize).ok_or(BuildError::Malformed)?;
                // The backreference product (`backref.rs`) copies a lookaround
                // with its index, body and all, as a counted repetition copies
                // one in the NFA: every copy reads the one row, which the first
                // node's pass fills. A second node of another kind under one
                // index would be a malformed IR.
                if let Some((_, b, neg)) = *slot {
                    if b != behind || neg != negative {
                        return Err(BuildError::Malformed);
                    }
                } else {
                    let look = u32::try_from(i).map_err(|_| BuildError::Malformed)?;
                    *slot = Some((look, behind, negative));
                }
            }
        }
        let mut all: Vec<(u32, bool, bool)> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == nodes@.len(),
                all@.len() == it.index(),
        ))]
        for &n in nodes.iter() {
            all.push(n.ok_or(BuildError::Malformed)?);
        }
        let nodes = all;
        let in_main = reads(main, k);
        let at_start = only_at_start(main, k);
        // A body that read a lookaround the pattern's NFA reads would be a
        // malformed IR (a node in two places): refused, not assumed.
        let check = |nfa: &Nfa| {
            if reads(nfa, k).iter().zip(&in_main).any(|(&a, &b)| a && b) {
                Err(BuildError::Malformed)
            } else {
                Ok(())
            }
        };
        let mut shared = Shared::new(opts, k.saturating_add(1));
        let main = shared.build(main, Mode::default());
        let mut passes = Vec::with_capacity(k);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                passes@.len() == m,
                forall|j: int| 0 <= j < passes@.len() ==> #[trigger] Pass::wf(&passes@[j]),
        ))]
        // Verus (P3b): by index, where it was by `enumerate`.
        #[allow(clippy::needless_range_loop)]
        for m in 0..nodes.len() {
            let (look, behind, negative) = nodes[m];
            let how = if !behind && at_start.get(m) == Some(&true) {
                let nfa = Nfa::body_as_written(ir, look, &sizes)?;
                check(&nfa)?;
                let mode = Mode {
                    anchored: true,
                    ..Mode::default()
                };
                let dfa = shared.build(&nfa, mode);
                How::First(First {
                    nfa,
                    dfa,
                    #[cfg(any(test, es_regex_fuzzing))]
                    full: Nfa::body(ir, look, &sizes)?,
                })
            } else {
                let nfa = Nfa::body(ir, look, &sizes)?;
                check(&nfa)?;
                let mode = Mode {
                    reverse: !behind,
                    pass: true,
                    anchored: false,
                };
                let dfa = shared.build(&nfa, mode);
                How::Full { nfa, dfa }
            };
            passes.push(Pass {
                behind,
                negative,
                how,
            });
        }
        Ok(Self { passes, main })
    }

    /// The number of lookarounds, k.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.passes@.len()))]
    pub(crate) fn len(&self) -> usize {
        self.passes.len()
    }

    /// The bytes the passes hold on the heap in a default build.
    #[cfg(test)]
    pub(crate) fn heap_bytes(&self) -> usize {
        self.passes.capacity() * core::mem::size_of::<Pass>()
            + self.passes.iter().map(Pass::heap_bytes).sum::<usize>()
            + self.main.as_ref().map_or(0, Dfa::heap_bytes)
    }

    /// The number of passes on L1 (a shortcut's search on L1 counted).
    pub(crate) fn passes_on_l1(&self) -> usize {
        self.passes.iter().filter(|p| p.dfa().is_ok()).count()
    }

    /// The number of lookaheads consulted only at boundary 0, which take
    /// the shortcut.
    pub(crate) fn shortcuts(&self) -> usize {
        self.passes.iter().filter(|p| p.first().is_some()).count()
    }

    /// Whether `main`, the pattern's NFA, matches somewhere in `haystack`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
    ))]
    pub(crate) fn is_match(&self, main: &Nfa, haystack: &str) -> bool {
        self.run(main, haystack, &mut NoCount)
    }

    /// [`Looks::is_match`], with the steps of every pass and of the main
    /// pass counted by `count`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
    ))]
    pub(crate) fn run<C: Counter>(&self, main: &Nfa, haystack: &str, count: &mut C) -> bool {
        self.run_in(main, haystack, count, STACK_WORDS)
    }

    /// The plan's run (the shortcuts, and L1 where it is built), with the
    /// rows on the stack if they fit `stack_words` words (the tests force
    /// the heap with 0).
    // Verus (P1): the counter goes to the closure as an argument, where the
    // closure took it from here, because this Verus does not support a
    // closure that captures a mutable reference (METRICS.md, P1).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
    ))]
    fn run_in<C: Counter>(
        &self,
        main: &Nfa,
        haystack: &str,
        count: &mut C,
        stack_words: usize,
    ) -> bool {
        let n = haystack.chars().count();
        with_rows(
            self.len(),
            n,
            stack_words,
            count,
            #[cfg_attr(verus_keep_ghost, verus_spec(
                requires
                    self.wf(),
            ))]
            |buf: &mut [u64], per_row: usize, count: &mut C| -> bool {
                self.fill_plan(haystack, n, buf, per_row, count);
                let rows = Table {
                    words: buf,
                    per_row,
                };
                self.main_pass(main, haystack, &rows, count)
            },
        )
    }

    /// The main pass, reading the passes' `rows`: on L1 where built, else on
    /// L3.
    // Verus (P2): a method, where it was a `match` in `run_in`'s closure,
    // which may not pass a ghost argument: this Verus's macros rename a
    // function called so inside a verified closure twice (METRICS.md, P2).
    // Its counter is its own; the rungs it calls bound their steps.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            built_wf(self.main),
    ))]
    #[inline]
    fn main_pass<C: Counter, R: Rows>(
        &self,
        main: &Nfa,
        haystack: &str,
        rows: &R,
        count: &mut C,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let tracked mut steps: nat = 0nat; }
        match &self.main {
            Ok(d) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut steps));
                d.run_rows(haystack, rows, count)
            }
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut steps));
                pikevm::run_rows(main, haystack, rows, count)
            }
        }
    }

    /// [`Looks::run`] with every pass, as a full pass (no shortcut), and
    /// the main pass on L3: the oracle the plan is tested against.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn run_l3<C: Counter>(&self, main: &Nfa, haystack: &str, count: &mut C) -> bool {
        let n = haystack.chars().count();
        with_rows(self.len(), n, STACK_WORDS, count, |buf, per_row, count| {
            self.fill_l3(haystack, n, buf, per_row, count);
            let rows = Table {
                words: buf,
                per_row,
            };
            pikevm::run_rows(main, haystack, &rows, count)
        })
    }

    /// Runs `one` on every pass in order, each to fill its row of `buf`
    /// (`per_row` words a row), given the pass's index, the pass, the rows
    /// before it (the inner lookarounds') and its row, clear.
    // Verus (P1): `m` counted by hand, where it was `enumerate`, which this
    // Verus's vstd does not specify (METRICS.md, P1).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.wf(),
            forall|m: usize, p: &Pass, t: &Table, o: &mut [u64], c: &mut C|
                p.wf() ==> call_requires(one, (m, p, t, o, c)),
    ))]
    #[allow(clippy::explicit_counter_loop)] // `enumerate`, for the verifier
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn fill_with<C: Counter>(
        &self,
        buf: &mut [u64],
        per_row: usize,
        count: &mut C,
        mut one: impl FnMut(usize, &Pass, &Table<'_>, &mut [u64], &mut C),
    ) {
        let mut from = 0usize;
        let mut m = 0usize;
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.passes.len() == self.passes@.len()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                m == it.index(),
                it.seq().len() == self.passes@.len(),
                forall|i: int| 0 <= i < it.seq().len() ==> (*#[trigger] it.seq()[i]).wf(),
                forall|m: usize, p: &Pass, t: &Table, o: &mut [u64], c: &mut C|
                    p.wf() ==> call_requires(one, (m, p, t, o, c)),
        ))]
        for p in self.passes.iter() {
            // The rows before this one are the inner lookarounds'.
            let (inner, rest) = buf.split_at_mut(from.min(buf.len()));
            let to = per_row.min(rest.len());
            let Some(out) = rest.get_mut(..to) else {
                return;
            };
            let rows = Table {
                words: inner,
                per_row,
            };
            one(m, p, &rows, out, count);
            from = from.saturating_add(per_row);
            m += 1;
        }
    }

    /// Every row by the plan: a shortcut where one applies, setting only
    /// the bit at boundary 0; else the pass on L1 where it is built, else
    /// on L3.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.wf(),
    ))]
    fn fill_plan<C: Counter>(
        &self,
        haystack: &str,
        n: usize,
        buf: &mut [u64],
        per_row: usize,
        count: &mut C,
    ) {
        self.fill_with(
            buf,
            per_row,
            count,
            #[cfg_attr(verus_keep_ghost, verus_spec(
                requires
                    p.wf(),
            ))]
            |_m: usize, p: &Pass, rows: &Table<'_>, out: &mut [u64], count: &mut C| -> () {
                p.by_plan(haystack, n, rows, out, count);
            },
        );
    }

    /// Every row by a full pass on L3: the oracle.
    #[cfg(any(test, es_regex_fuzzing))]
    fn fill_l3<C: Counter>(
        &self,
        haystack: &str,
        n: usize,
        buf: &mut [u64],
        per_row: usize,
        count: &mut C,
    ) {
        self.fill_with(buf, per_row, count, |_, p, rows, out, count| {
            p.on_l3(haystack, n, rows, out, count);
        });
    }

    /// The plan against L3 on `haystack`. The rows by full passes on L3
    /// are the oracle. The plan's own rows (each from the plan's inner
    /// rows, as a run computes them) must equal them at every boundary,
    /// but a shortcut's, which must give L3's bit at boundary 0, on its L1
    /// and on L3 alike, and leave every other bit clear. Each pass on L1,
    /// from L3's inner rows, must give L3's row; the main pass on L3 must
    /// give the same verdict from the plan's rows as from L3's (the bits a
    /// shortcut leaves clear never decide), and on L1 from either.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn compare_rungs(&self, main: &Nfa, haystack: &str) -> Comparison {
        use alloc::format;
        let n = haystack.chars().count();
        let per_row = n / 64 + 1;
        let words = self.len().saturating_mul(per_row);
        let mut l3 = vec![0u64; words];
        self.fill_l3(haystack, n, &mut l3, per_row, &mut NoCount);
        let mut planned = vec![0u64; words];
        self.fill_plan(haystack, n, &mut planned, per_row, &mut NoCount);
        let bit = |w: &[u64], at: usize| w.get(at / 64).is_some_and(|x| x >> (at % 64) & 1 != 0);
        let mut c = Comparison::default();
        let mut row = vec![0u64; per_row];
        for (m, p) in self.passes.iter().enumerate() {
            let from = m.saturating_mul(per_row);
            let inner = Table {
                words: l3.get(..from).unwrap_or(&[]),
                per_row,
            };
            let to = from.saturating_add(per_row);
            let want = l3.get(from..to).unwrap_or(&[]);
            let got = planned.get(from..to).unwrap_or(&[]);
            match &p.how {
                How::First(f) => {
                    c.bit0 += 1;
                    let on_l3 = pikevm::run_anchored_rows(&f.nfa, haystack, &inner, &mut NoCount);
                    let on_plan = f.holds(haystack, &inner, &mut NoCount);
                    let (b0, plan0) = (bit(want, 0), bit(got, 0));
                    let rest = (1..=n).any(|at| bit(got, at));
                    if (on_l3 != p.negative) != b0 || on_plan != on_l3 || plan0 != b0 || rest {
                        c.differences.push(format!(
                            "lookaround {m} at boundary 0: the shortcut on L3 {on_l3}, on the \
                             plan {on_plan}, the plan's row {got:x?}, the full pass's bit {b0} \
                             (negative {})",
                            p.negative
                        ));
                    }
                }
                How::Full { dfa, .. } => {
                    c.rows += 1;
                    if (0..=n).any(|at| bit(got, at) != bit(want, at)) {
                        c.differences.push(format!(
                            "lookaround {m}: the plan's row {got:x?}, L3's {want:x?}"
                        ));
                    }
                    if let Ok(d) = dfa {
                        c.l1_rows += 1;
                        row.fill(0);
                        d.pass(haystack, n, p.negative, &inner, &mut row, &mut NoCount);
                        if (0..=n).any(|at| bit(&row, at) != bit(want, at)) {
                            c.differences
                                .push(format!("lookaround {m}: L1's row {row:x?}, L3's {want:x?}"));
                        }
                    }
                }
            }
        }
        let l3_rows = Table {
            words: &l3,
            per_row,
        };
        let plan_rows = Table {
            words: &planned,
            per_row,
        };
        let want = pikevm::run_rows(main, haystack, &l3_rows, &mut NoCount);
        let from_plan = pikevm::run_rows(main, haystack, &plan_rows, &mut NoCount);
        if from_plan != want {
            c.differences.push(format!(
                "the main pass on L3: {from_plan} from the plan's rows, {want} from L3's"
            ));
        }
        if let Ok(d) = &self.main {
            let (a, b) = (
                d.run_rows(haystack, &l3_rows, &mut NoCount),
                d.run_rows(haystack, &plan_rows, &mut NoCount),
            );
            if a != want || b != want {
                c.differences.push(format!(
                    "the main pass: on L1 {a} from L3's rows and {b} from the plan's, on L3 {want}"
                ));
            }
        }
        c
    }

    /// Which lookarounds decide the verdict on `haystack`, by index: those
    /// whose removal changes it. A lookaround removed holds everywhere (as the
    /// empty group that replaces it does), so its row is set at every
    /// boundary, and the passes that read it and the main pass run again
    /// from it, all on L3.
    #[cfg(test)]
    pub(crate) fn deciding(&self, main: &Nfa, haystack: &str) -> Vec<bool> {
        let n = haystack.chars().count();
        let per_row = n / 64 + 1;
        let verdict = |removed: Option<usize>| {
            let mut buf = vec![0u64; self.len().saturating_mul(per_row)];
            self.fill_with(&mut buf, per_row, &mut NoCount, |m, p, rows, out, count| {
                if Some(m) == removed {
                    for at in 0..=n {
                        set_bit(out, at);
                    }
                } else {
                    p.on_l3(haystack, n, rows, out, count);
                }
            });
            let rows = Table {
                words: &buf,
                per_row,
            };
            pikevm::run_rows(main, haystack, &rows, &mut NoCount)
        };
        let actual = verdict(None);
        (0..self.len())
            .map(|m| verdict(Some(m)) != actual)
            .collect()
    }
}

/// What [`Looks::compare_rungs`] found: the differences, described, and
/// what it compared (counted by the crate's tests; the fuzz crate reads
/// the differences only).
#[cfg(any(test, es_regex_fuzzing))]
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Debug, Default)]
pub(crate) struct Comparison {
    pub(crate) differences: Vec<alloc::string::String>,
    /// The plan's rows of full passes compared with L3's at every
    /// boundary.
    pub(crate) rows: usize,
    /// The rows of passes on L1, computed from L3's inner rows, compared
    /// with L3's at every boundary.
    pub(crate) l1_rows: usize,
    /// The rows of shortcuts compared with L3's at boundary 0.
    pub(crate) bit0: usize,
}

/// Runs `f` on a cleared buffer of rows for `k` lookarounds on a subject
/// of `n` code points, and the words a row takes: on the stack when it
/// fits `stack_words` (at most [`STACK_WORDS`]), else on the heap (whose
/// failure aborts, as every allocation's does). `count` is handed to `f`.
// Verus (P1): the counter is an argument of `f`, where `f` captured it,
// because this Verus does not support a closure that captures a mutable
// reference (METRICS.md, P1).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        forall|b: &mut [u64], w: usize, c: &mut C| call_requires(f, (b, w, c)),
))]
pub(crate) fn with_rows<T, C: Counter>(
    k: usize,
    n: usize,
    stack_words: usize,
    count: &mut C,
    f: impl FnOnce(&mut [u64], usize, &mut C) -> T,
) -> T {
    let per_row = n / 64 + 1;
    let words = k.saturating_mul(per_row);
    if words <= stack_words.min(STACK_WORDS) {
        let mut on_stack = [0u64; STACK_WORDS];
        let buf = on_stack.get_mut(..words).unwrap_or(&mut []);
        f(buf, per_row, count)
    } else {
        let mut on_heap: Vec<u64> = Vec::new();
        if on_heap.try_reserve_exact(words).is_err() {
            // The layout of the `words` words asked for; past `isize::MAX`
            // bytes, where no layout exists, the largest array of words one
            // describes.
            let layout = core::alloc::Layout::array::<u64>(words)
                .or_else(|_| core::alloc::Layout::array::<u64>(usize::MAX >> 4))
                .unwrap_or(core::alloc::Layout::new::<u64>());
            alloc::alloc::handle_alloc_error(layout);
        }
        on_heap.resize(words, 0);
        f(&mut on_heap, per_row, count)
    }
}

/// The rows of a call: lookaround m's truth at boundary `at` is bit
/// `at % 64` of word `m · per_row + at / 64`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Table<'a> {
    pub(crate) words: &'a [u64],
    pub(crate) per_row: usize,
}

// Verus (P4): `holds` is proven to read the bit its specification names
// (`Rows::looks`): bit `at % 64` of word `index · per_row + at / 64`, clear
// past the words' end. The closure's parameter and result types are
// written out, for its postcondition.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Rows for Table<'_> {
    #[cfg(verus_keep_ghost)]
    verus! {
        /// Verus only (P4): the table's bit for lookaround `index` at
        /// boundary `at`.
        open spec fn looks(&self, index: u32, at: int) -> bool {
            let w = index as int * self.per_row as int + at / 64;
            0 <= at && w < self.words@.len() && (self.words@[w] >> ((at % 64) as usize)) & 1 != 0
        }
    }

    #[inline]
    fn holds(&self, index: u32, at: usize) -> bool {
        let w = (index as usize)
            .saturating_mul(self.per_row)
            .saturating_add(at / 64);
        // Verus (P4): the word's index saturates only past the words' end.
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = index as int * self.per_row as int + at as int / 64;
            assert(w == if t > usize::MAX { usize::MAX as int } else { t });
            assert(((at as int % 64) as usize) == at % 64);
            assert(self.words.len() == self.words@.len());
        }
        self.words.get(w).is_some_and(
            #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (*x >> (at % 64) & 1 != 0)))]
            |x: &u64| -> bool { *x >> (at % 64) & 1 != 0 },
        )
    }
}

// Verus only (P1): what the passes require of the automata, erased by plain
// rustc.
#[cfg(verus_keep_ghost)]
verus! {
/// A DFA that was built passed its validator (`Dfa::check`).
pub(crate) open spec fn built_wf(d: Result<Dfa, Refusal>) -> bool {
    d matches Ok(x) ==> x.wf()
}

impl Pass {
    /// The pass's DFA, or its shortcut's, passed its validator if built.
    pub(crate) open spec fn wf(&self) -> bool {
        match self.how {
            How::Full { dfa, .. } => built_wf(dfa),
            How::First(f) => built_wf(f.dfa),
        }
    }
}

impl Pass {
    /// The instructions of the NFA the pass runs on L3: its body's, as
    /// written for the shortcut, reversed for a lookahead's full pass.
    pub(crate) open spec fn nfa_len(&self) -> nat {
        match self.how {
            How::Full { nfa, .. } => nfa.insts@.len(),
            How::First(f) => f.nfa.insts@.len(),
        }
    }
}

impl Looks {
    /// Every DFA of the plan passed its validator.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& built_wf(self.main)
        &&& forall|m: int| 0 <= m < self.passes@.len() ==> #[trigger] self.passes@[m].wf()
    }
}

/// The instructions not yet seen (P3b, `only_at_start`'s measure).
spec fn unseen(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        unseen(s.drop_last()) + if s.last() { 0nat } else { 1nat }
    }
}

/// Marking an instruction not yet seen leaves one fewer.
proof fn lemma_unseen_mark(s: Seq<bool>, i: int)
    requires
        0 <= i < s.len(),
        !s[i],
    ensures
        unseen(s.update(i, true)) + 1 == unseen(s),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, true).drop_last() =~= s.drop_last());
    } else {
        lemma_unseen_mark(s.drop_last(), i);
        assert(s.update(i, true).drop_last() =~= s.drop_last().update(i, true));
    }
}
} // verus!

#[cfg(test)]
mod tests;
