//! L3's automaton: a Thompson NFA built from the IR of a pattern without
//! backreferences (`ARCHITECTURE.md`, "L3").
//!
//! The IR's set semantics is what it recognises: capture groups are
//! transparent, the order of alternatives and greediness do not matter
//! (`ARCHITECTURE.md`, "The semantics the engine computes"), and an empty
//! iteration of a loop adds nothing. A pattern with backreferences is
//! rewritten into its finite-memory product (`backref.rs`), a regular IR,
//! before an NFA is built; a `Backref` node is refused here.
//!
//! **Lookarounds** (`look.rs`) are zero-width conditions at a boundary,
//! like assertions: a lookaround node compiles to one [`Inst::Look`], which
//! continues where the lookaround's row of truth values, computed by its
//! own pass before the NFA that reads it runs, holds at the current
//! boundary. Its body is not compiled into the pattern's NFA but into an
//! NFA of its own ([`Nfa::body`]): a lookbehind's body as it is written
//! (its pass reads the input left to right), a lookahead's **reversed**,
//! every concatenation's children in the opposite order, which recognises
//! the reversed strings (its pass reads the input right to left).
//! Assertions, and the lookarounds nested in a body, are decided by
//! absolute position, with both neighbours known, whichever way a pass
//! reads, so reversing changes nothing else. An NFA may read only the rows
//! of the lookarounds numbered below [`Nfa::looks`]: every lookaround for a
//! pattern's NFA, the ones nested inside for a body's (they are numbered
//! innermost first, so their passes run first).
//!
//! **Construction** is continuation-passing, from the end of the pattern
//! backwards: a node is compiled knowing the instruction that follows it,
//! so no instruction is patched but the back edge of an unbounded loop.
//! It is a loop over an explicit stack of tasks, never recursion.
//!
//! **Size.** With L the number of instructions and E the expanded size,
//! **L <= 2·E**. By induction, a node of expanded size e compiles to at most
//! 2e - 1 instructions: an empty node to none, a set or an assertion to
//! one, a concatenation or a group to its children's, an alternation of n
//! children to theirs plus n - 1 splits (n - 1 <= the children's E), a
//! repetition with a finite maximum m to m copies of its body and m - min
//! splits, one with no maximum to max(min, 1) copies and one split, where E
//! counts the body m times or max(min, 1) times plus one; the final `Match`
//! is the last instruction; a lookaround node, whose E counts its body,
//! compiles to one instruction. A body's NFA is bounded the same way by
//! the body's own E. [`Nfa::check`] verifies the bound and every index
//! after construction (the validator `ARCHITECTURE.md`'s "Designed for
//! proof" asks for), and the tests check it on every pattern they build.

use alloc::collections::{btree_map, BTreeMap};
use alloc::vec::Vec;

use crate::ir::{Assertion, Ir, IrKind};

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use crate::ast::list_below;
#[cfg(verus_keep_ghost)]
use crate::ir::ir_kind_below;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An instruction index.
pub(crate) type Pc = u32;

/// One instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Inst {
    /// Consume one code point of the set `ranges[first..first + len]`
    /// (sorted, disjoint), then continue at `next`.
    Set { first: u32, len: u32, next: Pc },
    /// Continue at both.
    Split(Pc, Pc),
    /// Continue at the second if the assertion holds at the current
    /// boundary.
    Assert(Assertion, Pc),
    /// Continue at `next` if lookaround `index` holds at the current
    /// boundary: its row's bit there (`look.rs`), the polarity applied.
    Look { index: u32, next: Pc },
    /// The pattern has matched.
    Match,
}

/// A Thompson NFA.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Nfa {
    /// The instructions; the last is the only `Match`.
    pub(crate) insts: Vec<Inst>,
    /// The intervals of the sets the instructions read, copied from the
    /// IR's, each set once, shared by every copy a repetition makes
    /// ([`own_sets`]).
    pub(crate) ranges: Vec<(u32, u32)>,
    /// The first instruction of the pattern.
    pub(crate) start: Pc,
    /// Every [`Inst::Look`] reads a lookaround numbered below this: the
    /// rows computed before this NFA runs.
    pub(crate) looks: u32,
}

/// Why an NFA was not built. None happens for an IR that `lower` accepted
/// and classified as regular or as having lookarounds, or for a
/// backreference product (`backref.rs`), with E within its limit; they
/// are errors rather than panics all the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum BuildError {
    /// A backreference.
    NotRegular,
    /// More instructions than a `u32` numbers: possible only for an E
    /// near `u32::MAX`, with `max_expanded_size` raised that far.
    TooLarge,
    /// A malformed IR (a child or list out of range, a lookaround index
    /// past k): a bug.
    Malformed,
}

/// The target of a loop's split before its body is compiled.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PATCH: Pc = Pc::MAX;

/// One step of the construction. Each `Build` leaves the entry of the code
/// it compiled on the entry stack; the other tasks consume entries.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Task {
    /// Compile IR node `node` to continue at `next`.
    Build { node: u32, next: Pc },
    /// The entry of child `idx` (in the order the code runs) of the
    /// concatenation whose `len` children start at `first` is on the
    /// stack: compile the children before it.
    Concat { first: u32, len: u32, idx: u32 },
    /// The entries of `count` alternatives are on the stack, in order:
    /// join them with splits.
    Alt { count: u32 },
    /// The entry of an optional copy of `body` is on the stack: make it
    /// optional (a split to it and to `next`), then compile `left` more
    /// optional copies before it, then `min` mandatory ones.
    Optional {
        body: u32,
        next: Pc,
        left: u32,
        min: u32,
    },
    /// The entry of the code so far is on the stack: compile `left` more
    /// mandatory copies of `body` before it.
    Mandatory { body: u32, left: u32 },
    /// The entry of a loop's body is on the stack: aim the loop's split at
    /// it, then compile `min - 1` mandatory copies before the loop (none if
    /// `min` is 0, where the split itself is the entry).
    Loop { split: Pc, body: u32, min: u32 },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Builder<'a> {
    ir: &'a Ir,
    /// Compile every concatenation's children in the opposite order: the
    /// NFA of the reversed strings.
    reverse: bool,
    /// The lookarounds the NFA may read: those numbered below this.
    looks: u32,
    insts: Vec<Inst>,
    entries: Vec<Pc>,
    tasks: Vec<Task>,
}

impl Builder<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            final(self).ir == old(self).ir,
            final(self).reverse == old(self).reverse,
            final(self).looks == old(self).looks,
            final(self).entries == old(self).entries,
            final(self).tasks == old(self).tasks,
            r is Err ==> final(self).insts == old(self).insts,
            r matches Ok(pc) ==> {
                &&& pc == old(self).insts@.len()
                &&& pc < PATCH
                &&& final(self).insts@ == old(self).insts@.push(inst)
            },
    ))]
    fn emit(&mut self, inst: Inst) -> Result<Pc, BuildError> {
        let pc = Pc::try_from(self.insts.len()).map_err(|_| BuildError::TooLarge)?;
        if pc == PATCH {
            return Err(BuildError::TooLarge);
        }
        self.insts.push(inst);
        Ok(pc)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            final(self).ir == old(self).ir,
            final(self).reverse == old(self).reverse,
            final(self).looks == old(self).looks,
            final(self).insts == old(self).insts,
            final(self).tasks == old(self).tasks,
    ))]
    fn pop(&mut self) -> Result<Pc, BuildError> {
        self.entries.pop().ok_or(BuildError::Malformed)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(c) ==> {
                &&& first + idx < self.ir.children@.len()
                &&& c == self.ir.children@[first + idx]
            },
    ))]
    fn child(&self, first: u32, idx: u32) -> Result<u32, BuildError> {
        let i = (first as usize)
            .checked_add(idx as usize)
            .ok_or(BuildError::Malformed)?;
        self.ir
            .children
            .get(i)
            .copied()
            .ok_or(BuildError::Malformed)
    }

    /// Child `idx`, in the order the code runs, of a concatenation of
    /// `len` children: the written order, or the opposite one when
    /// reversing.
    // Verus (P3b): the closure's types written out, for its postcondition
    // (the index it computes).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(c) ==> c == nth_child(self.ir.children@, self.reverse, first, len, idx as int),
    ))]
    fn nth(&self, first: u32, len: u32, idx: u32) -> Result<u32, BuildError> {
        let idx = if self.reverse {
            len.checked_sub(1)
                .and_then(
                    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                        ensures
                            l >= idx ==> r == Some((l - idx) as u32),
                            l < idx ==> r is None,
                    ))]
                    |l: u32| -> Option<u32> { l.checked_sub(idx) },
                )
                .ok_or(BuildError::Malformed)?
        } else {
            idx
        };
        self.child(first, idx)
    }

    // Verus (P3b): every task it pushes weighs less in all than the node
    // (`Builder::measure`), because the node's children come before it and
    // the base of the weights is above twice any list's length and any
    // repetition's bound. The alternatives are pushed by a loop from the
    // last, where it was a `for` over `(0..len).rev()`, which this Verus's
    // vstd does not specify (`Rev` of a `Range`); the order of the pushes
    // is unchanged.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            r is Ok ==> final(self).measure() < old(self).measure() + weigh(weight_base(old(self).ir), node),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn build(&mut self, node: u32, next: Pc) -> Result<(), BuildError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = weight_base(self.ir);
            let ghost m0 = self.measure();
            let ghost t0 = self.tasks@;
            let ghost parent = node;
            let ghost p = pow(b as int, node as nat);
        }
        let kind = self
            .ir
            .nodes
            .get(node as usize)
            .ok_or(BuildError::Malformed)?
            .kind;
        // Verus (P3b): the node's children come before it.
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ir_kind_below(self.ir.nodes@[node as int].kind, node as int, self.ir.children@));
            lemma_pow_next(b, node as nat);
            lemma_room(b, 0, p, 0);
        }
        match kind {
            IrKind::Empty => self.entries.push(next),
            IrKind::Set { first, len } => {
                let pc = self.emit(Inst::Set { first, len, next })?;
                self.entries.push(pc);
            }
            IrKind::Assert(a) => {
                let pc = self.emit(Inst::Assert(a, next))?;
                self.entries.push(pc);
            }
            // Transparent: the set semantics has no captures.
            IrKind::Group { body, .. } => {
                self.tasks.push(Task::Build { node: body, next });
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_push(self.ir.children@, self.reverse, b, t0, Task::Build { node: body, next });
                    lemma_weigh_below(b, body, parent);
                    lemma_room(b, weigh(b, body) as int, p, 0);
                }
            }
            IrKind::Concat { first, len } => {
                // The last child continues at `next`; each earlier one at the
                // entry of the child after it.
                let last = len.checked_sub(1).ok_or(BuildError::Malformed)?;
                self.tasks.push(Task::Concat {
                    first,
                    len,
                    idx: last,
                });
                let node = self.nth(first, len, last)?;
                self.tasks.push(Task::Build { node, next });
                #[cfg(verus_keep_ghost)]
                proof! {
                    let c = Task::Concat { first, len, idx: last };
                    lemma_push(self.ir.children@, self.reverse, b, t0, c);
                    lemma_push(self.ir.children@, self.reverse, b, t0.push(c), Task::Build { node, next });
                    lemma_concat(self.ir.children@, self.reverse, b, first, len, len as nat, parent);
                    lemma_room(b, p, p, len as int);
                }
            }
            IrKind::Alt { first, len } => {
                // Every alternative continues at `next`; they are compiled in
                // order, so their entries land on the stack in order.
                self.tasks.push(Task::Alt { count: len });
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_push(self.ir.children@, self.reverse, b, t0, Task::Alt { count: len });
                    lemma_room(b, p, p, len as int);
                }
                let mut idx = len;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        idx <= len,
                        self.wf(),
                        self.same(old(self)),
                        self.measure() + idx * p <= m0 + 1 + len * p,
                    decreases idx,
                ))]
                while idx > 0 {
                    idx -= 1;
                    let node = self.child(first, idx)?;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost s1 = self.tasks@; }
                    self.tasks.push(Task::Build { node, next });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(self.ir.children@[first + idx] < parent);
                        lemma_push(self.ir.children@, self.reverse, b, s1, Task::Build { node, next });
                        lemma_weigh_below(b, node, parent);
                        lemma_succ_mul(idx as int, p);
                    }
                }
            }
            IrKind::Repeat {
                min,
                max: Some(max),
                body,
                ..
            } => {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_weigh_below(b, body, parent); }
                // `min` mandatory copies, then `max - min` optional ones, each
                // nested in the one before: x{1,3} is x(?:x(?:x)?)?.
                let optional = max.checked_sub(min).ok_or(BuildError::Malformed)?;
                if optional > 0 {
                    self.tasks.push(Task::Optional {
                        body,
                        next,
                        left: optional - 1,
                        min,
                    });
                    self.tasks.push(Task::Build { node: body, next });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let o = Task::Optional { body, next, left: (optional - 1) as u32, min };
                        lemma_push(self.ir.children@, self.reverse, b, t0, o);
                        lemma_push(self.ir.children@, self.reverse, b, t0.push(o), Task::Build { node: body, next });
                        lemma_copies(b, weigh(b, body), p, max as int);
                    }
                } else {
                    // x{n}: n copies (none for x{0}).
                    self.entries.push(next);
                    self.tasks.push(Task::Mandatory { body, left: min });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_push(self.ir.children@, self.reverse, b, t0, Task::Mandatory { body, left: min });
                        lemma_copies(b, weigh(b, body), p, min as int);
                    }
                }
            }
            IrKind::Repeat {
                min,
                max: None,
                body,
                ..
            } => {
                // x{n,}: a loop, x+ (x* for n = 0), after n - 1 mandatory
                // copies. The split goes back to the loop's body or on to
                // `next`; its first target is patched once the body exists.
                let split = self.emit(Inst::Split(PATCH, next))?;
                self.tasks.push(Task::Loop { split, body, min });
                self.tasks.push(Task::Build {
                    node: body,
                    next: split,
                });
                #[cfg(verus_keep_ghost)]
                proof! {
                    let l = Task::Loop { split, body, min };
                    lemma_push(self.ir.children@, self.reverse, b, t0, l);
                    lemma_push(self.ir.children@, self.reverse, b, t0.push(l), Task::Build { node: body, next: split });
                    lemma_weigh_below(b, body, parent);
                    lemma_copies(b, weigh(b, body), p, min as int);
                }
            }
            // A zero-width test of the lookaround's row; its body has an NFA
            // of its own.
            IrKind::Look { index, .. } => {
                if index >= self.looks {
                    return Err(BuildError::Malformed);
                }
                let pc = self.emit(Inst::Look { index, next })?;
                self.entries.push(pc);
            }
            IrKind::Backref { .. } => return Err(BuildError::NotRegular),
        }
        Ok(())
    }

    // Verus (P3b): what it pushes weighs less in all than the task taken.
    // The alternatives' splits are made by a loop from the last, where it
    // was a `for` over `init.iter().rev()` (`Rev` of a slice's iterator,
    // which this Verus's vstd does not specify); the splits are the same.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            r is Ok ==> final(self).measure() < old(self).measure() + old(self).weight(task),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn step(&mut self, task: Task) -> Result<(), BuildError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = weight_base(self.ir);
            let ghost t0 = self.tasks@;
        }
        match task {
            Task::Build { node, next } => self.build(node, next)?,
            Task::Concat { first, len, idx } => {
                if idx > 0 {
                    let next = self.pop()?;
                    self.tasks.push(Task::Concat {
                        first,
                        len,
                        idx: idx - 1,
                    });
                    let node = self.nth(first, len, idx - 1)?;
                    self.tasks.push(Task::Build { node, next });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let c = Task::Concat { first, len, idx: (idx - 1) as u32 };
                        lemma_push(self.ir.children@, self.reverse, b, t0, c);
                        lemma_push(self.ir.children@, self.reverse, b, t0.push(c), Task::Build { node, next });
                    }
                }
                // idx 0: the first child's entry, on the stack, is the
                // concatenation's.
            }
            Task::Alt { count } => {
                let base = self
                    .entries
                    .len()
                    .checked_sub(count as usize)
                    .ok_or(BuildError::Malformed)?;
                let alts = self.entries.split_off(base);
                let (&last, init) = alts.split_last().ok_or(BuildError::Malformed)?;
                let mut entry = last;
                let mut i = init.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= init@.len(),
                        self.wf(),
                        self.same(old(self)),
                        self.tasks@ == t0,
                    decreases i,
                ))]
                while i > 0 {
                    i -= 1;
                    entry = self.emit(Inst::Split(init[i], entry))?;
                }
                self.entries.push(entry);
            }
            Task::Optional {
                body,
                next,
                left,
                min,
            } => {
                let copy = self.pop()?;
                let entry = self.emit(Inst::Split(copy, next))?;
                if left > 0 {
                    self.tasks.push(Task::Optional {
                        body,
                        next,
                        left: left - 1,
                        min,
                    });
                    self.tasks.push(Task::Build {
                        node: body,
                        next: entry,
                    });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let o = Task::Optional { body, next, left: (left - 1) as u32, min };
                        lemma_push(self.ir.children@, self.reverse, b, t0, o);
                        lemma_push(self.ir.children@, self.reverse, b, t0.push(o), Task::Build { node: body, next: entry });
                        lemma_copies_succ(left + min, weigh(b, body));
                    }
                } else {
                    self.entries.push(entry);
                    self.tasks.push(Task::Mandatory { body, left: min });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_push(self.ir.children@, self.reverse, b, t0, Task::Mandatory { body, left: min });
                        lemma_copies_succ(min as int, weigh(b, body));
                    }
                }
            }
            Task::Mandatory { body, left } => {
                if left > 0 {
                    let next = self.pop()?;
                    self.tasks.push(Task::Mandatory {
                        body,
                        left: left - 1,
                    });
                    self.tasks.push(Task::Build { node: body, next });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let m = Task::Mandatory { body, left: (left - 1) as u32 };
                        lemma_push(self.ir.children@, self.reverse, b, t0, m);
                        lemma_push(self.ir.children@, self.reverse, b, t0.push(m), Task::Build { node: body, next });
                        lemma_copies_succ(left - 1, weigh(b, body));
                    }
                }
            }
            Task::Loop { split, body, min } => {
                let entry = self.pop()?;
                let inst = self
                    .insts
                    .get_mut(split as usize)
                    .ok_or(BuildError::Malformed)?;
                let Inst::Split(_, next) = *inst else {
                    return Err(BuildError::Malformed);
                };
                *inst = Inst::Split(entry, next);
                if min == 0 {
                    self.entries.push(split);
                } else {
                    self.entries.push(entry);
                    self.tasks.push(Task::Mandatory {
                        body,
                        left: min - 1,
                    });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_push(self.ir.children@, self.reverse, b, t0, Task::Mandatory { body, left: (min - 1) as u32 });
                        lemma_copies_succ(min - 1, weigh(b, body));
                    }
                }
            }
        }
        Ok(())
    }
}

impl Nfa {
    /// Builds the NFA of a pattern's IR: a regular one, or one whose
    /// lookarounds are read from their rows.
    // Verus (P3b): proven: the NFA has at most 2·E instructions
    // (`Nfa::check`'s postcondition) and reads the lookarounds numbered
    // below k. The marker before the specification lets this Verus find
    // an associated function without a receiver that has a postcondition;
    // rustc never sees it.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            ir.wf(),
        ensures
            r matches Ok(n) ==> n.insts@.len() <= 2 * ir.expanded_size && n.looks == ir.lookarounds,
            // (P4): it passed its validator.
            r matches Ok(n) ==> n.wf(),
    ))]
    pub(crate) fn new(ir: &Ir) -> Result<Self, BuildError> {
        Self::build(
            ir,
            ir.root,
            false,
            ir.lookarounds,
            u64::from(ir.expanded_size),
        )
    }

    /// Builds the NFA of the body of the lookaround node `look`, which may
    /// read the rows of the lookarounds nested in it (numbered below its
    /// own): as written for a lookbehind, reversed for a lookahead.
    /// `sizes` is [`Ir::sizes`].
    // Verus (P3b): proven: the NFA has at most 2·E_m instructions, E_m the
    // body's entry of `sizes`, and reads the lookarounds numbered below
    // the node's own (`body_built`).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            ir.wf(),
        ensures
            r matches Ok(n) ==> body_built(ir, look, sizes@, n),
    ))]
    pub(crate) fn body(ir: &Ir, look: u32, sizes: &[u64]) -> Result<Self, BuildError> {
        let node = ir.nodes.get(look as usize).ok_or(BuildError::Malformed)?;
        let IrKind::Look {
            behind,
            index,
            body,
            ..
        } = node.kind
        else {
            return Err(BuildError::Malformed);
        };
        let e = sizes
            .get(body as usize)
            .copied()
            .ok_or(BuildError::Malformed)?;
        Self::build(ir, body, !behind, index, e)
    }

    /// The NFA of the body of the lookaround node `look` as written, whatever
    /// its direction: a lookahead's body read left to right from one
    /// boundary (`look.rs`, the lookahead consulted only at boundary 0).
    // Verus (P3b): proven as `Nfa::body`.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            ir.wf(),
        ensures
            r matches Ok(n) ==> body_built(ir, look, sizes@, n),
    ))]
    pub(crate) fn body_as_written(ir: &Ir, look: u32, sizes: &[u64]) -> Result<Self, BuildError> {
        let node = ir.nodes.get(look as usize).ok_or(BuildError::Malformed)?;
        let IrKind::Look { index, body, .. } = node.kind else {
            return Err(BuildError::Malformed);
        };
        let e = sizes
            .get(body as usize)
            .copied()
            .ok_or(BuildError::Malformed)?;
        Self::build(ir, body, false, index, e)
    }

    /// Builds the NFA of the subtree at `root`, reversed or not, reading
    /// the lookarounds numbered below `looks`, and checks it against the
    /// subtree's expanded size `e`.
    // Verus (P3b): the loop ends because each task taken is replaced by
    // tasks that weigh less in all (`Builder::measure`).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            ir.wf(),
        ensures
            r matches Ok(n) ==> n.insts@.len() <= 2 * e && n.looks == looks,
            // (P4): it passed its validator.
            r matches Ok(n) ==> n.wf(),
    ))]
    fn build(ir: &Ir, root: u32, reverse: bool, looks: u32, e: u64) -> Result<Self, BuildError> {
        let mut b = Builder {
            ir,
            reverse,
            looks,
            insts: Vec::new(),
            entries: Vec::new(),
            tasks: Vec::new(),
        };
        // `Match` first, so that every other instruction can continue at
        // it; it is moved to the end below.
        let accept = b.emit(Inst::Match)?;
        b.tasks.push(Task::Build {
            node: root,
            next: accept,
        });
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                b.wf(),
                b.ir == ir,
                b.reverse == reverse,
                b.looks == looks,
            decreases b.measure(),
        ))]
        while let Some(task) = b.tasks.pop() {
            b.step(task)?;
        }
        let start = b.pop()?;
        if !b.entries.is_empty() {
            return Err(BuildError::Malformed);
        }
        let mut insts = b.insts;
        let ranges = own_sets(&mut insts, &ir.ranges)?;
        let nfa = Self {
            insts,
            ranges,
            start,
            looks,
        }
        .match_last()?;
        if !nfa.check(e) {
            return Err(BuildError::Malformed);
        }
        Ok(nfa)
    }

    /// Whether the NFA reads any lookaround's row.
    // Verus (P4): proven to say no only of an NFA none of whose
    // instructions is a lookaround (`Nfa::no_looks`); the closure's
    // parameter and result types written out, for its postcondition.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            !r ==> self.no_looks(),
    ))]
    pub(crate) fn has_looks(&self) -> bool {
        self.insts.iter().any(
            #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (*i is Look)))]
            |i: &Inst| -> bool { matches!(i, Inst::Look { .. }) },
        )
    }

    /// Moves the `Match` instruction from 0 to the end, renumbering the
    /// rest, so that instruction 0 is the first built and `Match` is last.
    // Verus (P3b): `self` bound mutably in the body, where the parameter
    // was `mut self` (not supported); the instructions after the first
    // moved out by `split_off(1)`, where they were by
    // `drain(1..).collect()` (this Verus's vstd specifies neither `Drain`
    // nor `drain`), and renumbered through `iter_mut()`, where it was
    // `&mut insts` (whose iterator vstd does not specify). `n - 1` cannot
    // underflow: `Match` is instruction 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.insts@.len() >= 1,
        ensures
            r matches Ok(n) ==> n.looks == self.looks,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn match_last(self) -> Result<Self, BuildError> {
        let mut this = self;
        let n = Pc::try_from(this.insts.len()).map_err(|_| BuildError::Malformed)?;
        // Instruction i > 0 becomes i - 1; `Match` (0) becomes n - 1.
        let map = |pc: Pc| if pc == 0 { n - 1 } else { pc - 1 };
        let mut insts: Vec<Inst> = this.insts.split_off(1);
        for inst in insts.iter_mut() {
            *inst = match *inst {
                Inst::Set { first, len, next } => Inst::Set {
                    first,
                    len,
                    next: map(next),
                },
                Inst::Split(a, b) => Inst::Split(map(a), map(b)),
                Inst::Assert(k, next) => Inst::Assert(k, map(next)),
                Inst::Look { index, next } => Inst::Look {
                    index,
                    next: map(next),
                },
                Inst::Match => Inst::Match,
            };
        }
        insts.push(Inst::Match);
        Ok(Self {
            insts,
            ranges: this.ranges,
            start: map(this.start),
            looks: this.looks,
        })
    }

    /// The validator: every target names an instruction, every set lies
    /// within `ranges` and its intervals are in order, within the code
    /// points and not touching (`ordered`), every lookaround read is
    /// numbered below [`Nfa::looks`], the only `Match` is the last
    /// instruction, the start is in range, and there are at most
    /// `2 · expanded_size` instructions.
    // Verus (P2): proven to hold only of an NFA of at most 2·E instructions,
    // the bound L3's steps rest on (`pikevm::l3_bound`). For the verifier,
    // the instructions are counted by `zip` where `enumerate` counted them,
    // the last index is `checked_sub`'s, and the sets' order is `ordered`'s
    // loop where it was `windows(2)` (none of which vstd specifies).
    // Verus (P4): proven to hold only of an NFA that has `Nfa::wf`
    // (`lang.rs`), what the DFA's construction is proven from. For that,
    // the instructions are checked in a loop by index, where they were by
    // `(0..n).zip(&self.insts).all(..)`, whose closure can carry no fact
    // out; the targets are compared in place, where a closure `ok` did;
    // and `ordered` checks each interval as well as their order.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r ==> self.insts@.len() <= 2 * expanded_size,
            r ==> self.wf(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn check(&self, expanded_size: u64) -> bool {
        let n = self.insts.len();
        let within = u64::try_from(n).is_ok_and(
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r ==> n <= 2 * expanded_size,
            ))]
            |n: u64| -> bool { n <= expanded_size.saturating_mul(2) },
        );
        if !(within && (self.start as usize) < n && self.insts.last() == Some(&Inst::Match)) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_insts_len(&self.insts);
            crate::trusted::axiom_interval_vec_len(&self.ranges);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == self.insts@.len(),
                forall|p: Pc| (p as int) < i ==> self.inst_wf(p),
                forall|j: int| 0 <= j < i ==> #[trigger] self.set_ordered(j),
        ))]
        for i in 0..n {
            let ok = match self.insts[i] {
                Inst::Set { first, len, next } => {
                    (next as usize) < n
                        && (first as usize).checked_add(len as usize).is_some_and(
                            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                                    ensures r == (end <= self.ranges@.len())
                                ))]
                            |end: usize| -> bool { end <= self.ranges.len() },
                        )
                        && ordered(self.set(first, len))
                }
                Inst::Split(a, b) => (a as usize) < n && (b as usize) < n,
                Inst::Assert(_, next) => (next as usize) < n,
                Inst::Look { index, next } => (next as usize) < n && index < self.looks,
                Inst::Match => n.checked_sub(1) == Some(i),
            };
            if !ok {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if i <= u32::MAX {
                    assert(self.inst_wf(i as Pc));
                }
                assert(self.set_ordered(i as int));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p: Pc| self.has(p) implies #[trigger] self.inst_wf(p) by {}
        }
        true
    }

    /// The intervals of a `Set` instruction.
    // Verus (P4): proven to be the specification's (`Nfa::spec_set`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == self.spec_set(first, len),
    ))]
    pub(crate) fn set(&self, first: u32, len: u32) -> &[(u32, u32)] {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_interval_vec_len(&self.ranges);
            assert(self.ranges@.len() == self.ranges.len());
        }
        let first = first as usize;
        self.ranges
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    /// The number of instructions.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.insts@.len()))]
    pub(crate) fn len(&self) -> usize {
        self.insts.len()
    }

    /// The bytes the NFA holds on the heap.
    #[cfg(test)]
    pub(crate) fn heap_bytes(&self) -> usize {
        self.insts.capacity() * core::mem::size_of::<Inst>()
            + self.ranges.capacity() * core::mem::size_of::<(u32, u32)>()
    }
}

/// The intervals of the sets `insts` read, copied from the IR's `ranges`,
/// each of the IR's slots once (the copies a repetition makes share it),
/// and the instructions renumbered to them. An NFA holds no other: a set
/// node of the IR is compiled into the pattern's NFA or into the NFA of
/// the one body it lies in (nested bodies have NFAs of their own), so the
/// NFAs of a pattern hold no more intervals in all than its set nodes,
/// whatever its number of lookarounds, rather than the IR's every one each
/// (`look.rs`, "The intervals").
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(insts)@.len() == old(insts)@.len(),
))]
fn own_sets(insts: &mut [Inst], ranges: &[(u32, u32)]) -> Result<Vec<(u32, u32)>, BuildError> {
    // The slots read, in the order first met, each with its new first.
    let mut slots: BTreeMap<(u32, u32), u32> = BTreeMap::new();
    let mut order: Vec<(u32, u32)> = Vec::new();
    let mut total = 0u32;
    for inst in insts.iter() {
        if let Inst::Set { first, len, .. } = *inst {
            if let btree_map::Entry::Vacant(e) = slots.entry((first, len)) {
                e.insert(total);
                order.push((first, len));
                total = total.checked_add(len).ok_or(BuildError::Malformed)?;
            }
        }
    }
    let mut own: Vec<(u32, u32)> = Vec::with_capacity(usize::try_from(total).unwrap_or(0));
    for &(first, len) in &order {
        let from = first as usize;
        let set = ranges
            .get(from..from.saturating_add(len as usize))
            .ok_or(BuildError::Malformed)?;
        own.extend_from_slice(set);
    }
    for inst in insts.iter_mut() {
        if let Inst::Set { first, len, .. } = inst {
            *first = slots
                .get(&(*first, *len))
                .copied()
                .ok_or(BuildError::Malformed)?;
        }
    }
    Ok(own)
}

/// Whether the intervals `set` are a set's as the automata read it (the
/// NFA's validator): each written low end first and within the code
/// points, and each ending at least two before the next begins, so that
/// they come in order and no two touch.
// Verus (P4): proven to decide the specification's `ordered` (`lang.rs`).
// It refuses intervals that touch and an interval past U+10FFFF, which it
// let through before: the DFA's alphabet is wrong for both (METRICS.md,
// P4, "Findings"), and no set of the IR's has either. Each interval's own
// order is checked here, where the validator checked it in a second pass.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == crate::lang::ordered(set@),
))]
fn ordered(set: &[(u32, u32)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0 <= set@[k].1 <= 0x10_FFFF,
            forall|j: int, k: int|
                0 <= j < k < i ==> (#[trigger] set@[j]).1 + 1 < (#[trigger] set@[k]).0,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        let (lo, hi) = set[i];
        if lo > hi || hi > crate::set::MAX {
            return false;
        }
        // The one before ends within the code points: no overflow.
        if i > 0 && set[i - 1].1 + 1 >= lo {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `c` lies in the sorted, disjoint intervals `set`: a binary
/// search.
// Verus (P1): proven to return; `binary_search_by` is std's, TRUSTED to
// return without a panic for a comparator that does (`trusted.rs`).
// (P4): proven to say whether an interval of a set's holds `c`
// (`lang::in_set`), given the intervals as the validator checks them
// (`lang::ordered`); `binary_search_by` is TRUSTED to search a slice
// sorted as its comparator orders it, as its documentation says. For
// that the comparator is bound first, its parameter and result types
// written out, so that its postcondition can be stated and the slice
// shown sorted by it before the call.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        crate::lang::ordered(set@) ==> r == crate::lang::in_set(set@, c),
))]
pub(crate) fn set_contains(set: &[(u32, u32)], c: u32) -> bool {
    let by = {
        #[cfg_attr(verus_keep_ghost, verus_spec(o =>
            ensures
                o == (if p.1 < c {
                    core::cmp::Ordering::Less
                } else if p.0 > c {
                    core::cmp::Ordering::Greater
                } else {
                    core::cmp::Ordering::Equal
                }),
        ))]
        |p: &(u32, u32)| -> core::cmp::Ordering {
            let (lo, hi) = *p;
            if hi < c {
                core::cmp::Ordering::Less
            } else if lo > c {
                core::cmp::Ordering::Greater
            } else {
                core::cmp::Ordering::Equal
            }
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if crate::lang::ordered(set@) {
            crate::lang::lemma_ordered_search(set@, c);
            let a = crate::lang::ends_before(set@, c) as int;
            let b = if a < set@.len() && set@[a].0 <= c { a + 1 } else { a };
            assert(crate::trusted::searched_at(set@, by, a, b));
        }
    }
    set.binary_search_by(by).is_ok()
}

// Verus only (P3b): the construction's invariant and measure, and their
// lemmas, erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Builder<'_> {
    /// The IR has its shape (`Ir::wf`), and `Match` has been emitted.
    spec fn wf(&self) -> bool {
        &&& self.ir.wf()
        &&& self.insts@.len() >= 1
    }

    /// The same IR, direction and lookarounds as `before`, and no fewer
    /// instructions.
    spec fn same(&self, before: &Self) -> bool {
        &&& self.ir == before.ir
        &&& self.reverse == before.reverse
        &&& self.looks == before.looks
        &&& self.insts@.len() >= before.insts@.len()
    }

    /// What a task weighs.
    spec fn weight(&self, t: Task) -> nat {
        task_weight(self.ir.children@, self.reverse, weight_base(self.ir), t)
    }

    /// The construction's measure: the weights of the tasks left.
    spec fn measure(&self) -> nat {
        task_measure(self.ir.children@, self.reverse, weight_base(self.ir), self.tasks@)
    }
}

/// What `body` and `body_as_written` return: the NFA of the body of the
/// lookaround node `look`, of at most 2·E_m instructions for E_m the body's
/// entry of `sizes`, reading the lookarounds numbered below the node's own.
pub(crate) open spec fn body_built(ir: &Ir, look: u32, sizes: Seq<u64>, n: Nfa) -> bool {
    &&& look < ir.nodes@.len()
    &&& match ir.nodes@[look as int].kind {
        IrKind::Look { index, body, .. } => {
            &&& body < sizes.len()
            &&& n.insts@.len() <= 2 * sizes[body as int]
            &&& n.looks == index
        },
        _ => false,
    }
}

/// The base of the weights: above twice any child list's length (a list
/// lies within `children`) and twice any repetition's bound, plus four.
spec fn weight_base(ir: &Ir) -> nat {
    2 * ir.children@.len() + 2 * (u32::MAX as nat) + 4
}

/// A node to compile weighs b^(node + 1).
pub(crate) open spec fn weigh(b: nat, node: u32) -> nat {
    pow(b as int, (node + 1) as nat) as nat
}

/// Child `j`, in the order the code runs, of the list of `len` children at
/// `first`: the written order, or the opposite one when reversing.
spec fn nth_child(children: Seq<u32>, reverse: bool, first: u32, len: u32, j: int) -> u32 {
    if reverse {
        children[first + (len - 1 - j)]
    } else {
        children[first + j]
    }
}

/// A concatenation's task with `idx` children left to compile: one, and
/// each of them its weight and one.
spec fn concat_weight(children: Seq<u32>, reverse: bool, b: nat, first: u32, len: u32, idx: nat) -> nat
    decreases idx,
{
    if idx == 0 {
        1
    } else {
        concat_weight(children, reverse, b, first, len, (idx - 1) as nat)
            + weigh(b, nth_child(children, reverse, first, len, idx - 1)) + 1
    }
}

/// What a task weighs: a node b^(node + 1); a concatenation what its
/// children left weigh, and one; a repetition's task one more than its
/// copies left, each a body's weight and one.
spec fn task_weight(children: Seq<u32>, reverse: bool, b: nat, t: Task) -> nat {
    match t {
        Task::Build { node, .. } => weigh(b, node),
        Task::Concat { first, len, idx } => concat_weight(children, reverse, b, first, len, idx as nat),
        Task::Alt { .. } => 1,
        Task::Optional { body, left, min, .. } => (copies(left + 1 + min, weigh(b, body)) + 2) as nat,
        Task::Mandatory { body, left } => (copies(left as int, weigh(b, body)) + 1) as nat,
        Task::Loop { body, min, .. } => (copies(min as int, weigh(b, body)) + 2) as nat,
    }
}

/// The weights of a stack of tasks.
spec fn task_measure(children: Seq<u32>, reverse: bool, b: nat, s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        task_measure(children, reverse, b, s.drop_last()) + task_weight(children, reverse, b, s.last())
    }
}

/// Pushing adds the weight pushed.
proof fn lemma_push(children: Seq<u32>, reverse: bool, b: nat, s: Seq<Task>, t: Task)
    ensures
        task_measure(children, reverse, b, s.push(t))
            == task_measure(children, reverse, b, s) + task_weight(children, reverse, b, t),
{
    assert(s.push(t).drop_last() =~= s);
}

/// b^(n + 1) = b · b^n, and b^n >= 1.
pub(crate) proof fn lemma_pow_next(b: nat, n: nat)
    requires
        b >= 2,
    ensures
        pow(b as int, n) >= 1,
        pow(b as int, n + 1) == b * pow(b as int, n),
{
    lemma_pow_positive(b as int, n);
    reveal(pow);
}

/// A child below `node` weighs from 1 to b^node.
pub(crate) proof fn lemma_weigh_below(b: nat, c: u32, node: u32)
    requires
        b >= 2,
        c < node,
    ensures
        1 <= weigh(b, c) <= pow(b as int, node as nat),
{
    lemma_pow_increases(b, (c + 1) as nat, node as nat);
    lemma_pow_positive(b as int, (c + 1) as nat);
}

/// k copies of a body weighing w <= p, each one more, and a little, weigh
/// less than b·p, for 2k + 4 <= b.
proof fn lemma_room(b: nat, w: int, p: int, k: int)
    requires
        0 <= w <= p,
        1 <= p,
        0 <= k,
        2 * k + 4 <= b,
    ensures
        k * (w + 1) + w + 2 < b * p,
        k * (w + 1) + 1 < b * p,
        1 + k * p < b * p,
        w < b * p,
{
    assert(k * (w + 1) <= k * (p + 1)) by (nonlinear_arith)
        requires
            0 <= w <= p,
            0 <= k;
    assert(k * (p + 1) + p + 2 < b * p) by (nonlinear_arith)
        requires
            1 <= p,
            0 <= k,
            2 * k + 4 <= b;
    assert(1 + k * p < b * p) by (nonlinear_arith)
        requires
            1 <= p,
            0 <= k,
            2 * k + 4 <= b;
}

/// k copies of a body weighing w, each one more: a repetition's copies
/// left (a function, so that equal counts give equal weights).
spec fn copies(k: int, w: nat) -> int {
    k * (w + 1)
}

/// The copies of a repetition and its body weigh less than the node's
/// b·p, for a body weighing w <= p and 2k + 4 <= b.
proof fn lemma_copies(b: nat, w: nat, p: int, k: int)
    requires
        w <= p,
        1 <= p,
        0 <= k,
        2 * k + 4 <= b,
    ensures
        0 <= copies(k, w),
        copies(k, w) + w + 2 < b * p,
        0 < b * p,
{
    lemma_room(b, w as int, p, k);
    assert(0 <= k * (w + 1)) by (nonlinear_arith)
        requires
            0 <= k,
            0 <= w;
}

/// One copy more weighs a body and one more.
proof fn lemma_copies_succ(k: int, w: nat)
    requires
        0 <= k,
    ensures
        0 <= copies(k, w),
        copies(k + 1, w) == copies(k, w) + w + 1,
{
    lemma_succ_mul(k, w as int + 1);
    assert(0 <= k * (w + 1)) by (nonlinear_arith)
        requires
            0 <= k,
            0 <= w;
}

/// (x + 1) · y = x · y + y.
proof fn lemma_succ_mul(x: int, y: int)
    ensures
        (x + 1) * y == x * y + y,
{
    assert((x + 1) * y == x * y + y) by (nonlinear_arith);
}

/// A concatenation's children, below it, weigh at most b^node each.
proof fn lemma_concat(children: Seq<u32>, reverse: bool, b: nat, first: u32, len: u32, idx: nat, node: u32)
    requires
        b >= 2,
        idx <= len,
        list_below(first, len, node as int, children),
    ensures
        concat_weight(children, reverse, b, first, len, idx) <= 1 + idx * (pow(b as int, node as nat) + 1),
    decreases idx,
{
    if idx > 0 {
        lemma_concat(children, reverse, b, first, len, (idx - 1) as nat, node);
        if reverse {
            assert(children[first + (len - 1 - (idx - 1))] < node);
        } else {
            assert(children[first + (idx - 1)] < node);
        }
        let p = pow(b as int, node as nat);
        let c = nth_child(children, reverse, first, len, idx - 1);
        lemma_weigh_below(b, c, node);
        lemma_succ_mul(idx - 1, p + 1);
        assert(concat_weight(children, reverse, b, first, len, idx)
            == concat_weight(children, reverse, b, first, len, (idx - 1) as nat) + weigh(b, c) + 1);
        assert(((idx - 1) + 1) * (p + 1) == idx * (p + 1));
    } else {
        assert(idx * (pow(b as int, node as nat) + 1) == 0) by (nonlinear_arith)
            requires
                idx == 0;
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::lower;
    use crate::options::Options;
    use crate::parse::parse;
    use alloc::vec;

    fn nfa(p: &str) -> (Nfa, u32) {
        let o = Options::default();
        let ir = lower(&parse(p, &o).unwrap(), &o).unwrap();
        let nfa = Nfa::new(&ir).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
        (nfa, ir.expanded_size)
    }

    #[test]
    fn instructions_are_at_most_twice_e() {
        for p in [
            "",
            "a",
            "ab",
            "a|b|c|d|e",
            "(?:|||)",
            "a*",
            "a+",
            "a?",
            "a{0}",
            "a{3}",
            "a{2,5}",
            "a{0,5}",
            "a{4,}",
            "(?:a|b|c){3,7}",
            "(?:(?:a|b|c|d)*){2,4}",
            "(?:a{2,3}){2,3}",
            "^(?:[a-z]+\\.)*[a-z]{2,}$",
            "(a)(b)(c)|(d)",
            "\\b(?:x|y)\\B$",
        ] {
            let (n, e) = nfa(p);
            assert!(n.len() <= 2 * e as usize, "{p:?}: {} > 2 * {e}", n.len());
            assert!(n.check(u64::from(e)), "{p:?}");
        }
    }

    #[test]
    fn shapes() {
        // `a` is a set and the match.
        let (n, _) = nfa("a");
        assert_eq!(n.insts.len(), 2);
        assert!(matches!(
            n.insts[n.start as usize],
            Inst::Set { next: 1, .. }
        ));
        // The empty pattern is the match alone.
        let (n, _) = nfa("");
        assert_eq!(n.insts, [Inst::Match]);
        assert_eq!(n.start, 0);
        // `a*`: a split looping through one copy of the set.
        let (n, _) = nfa("a*");
        assert_eq!(n.insts.len(), 3);
        let Inst::Split(body, out) = n.insts[n.start as usize] else {
            panic!("{n:?}")
        };
        assert_eq!(out as usize, n.len() - 1);
        assert_eq!(
            n.insts[body as usize],
            Inst::Set {
                first: 0,
                len: 1,
                next: n.start
            }
        );
        // `a{3}`: three copies of one set, which is stored once.
        let (n, _) = nfa("a{3}");
        assert_eq!(n.insts.len(), 4);
        assert_eq!(n.ranges.len(), 1);
    }

    #[test]
    fn backreferences_are_not_regular() {
        let o = Options::default();
        for p in ["(a)\\1", "(?=(a))\\1", "(?<n>a)\\k<n>"] {
            let ir = lower(&parse(p, &o).unwrap(), &o).unwrap();
            assert_eq!(Nfa::new(&ir).unwrap_err(), BuildError::NotRegular, "{p:?}");
        }
    }

    /// The strings an NFA without assertions or lookarounds accepts whole
    /// (anchored at both ends), among those over `alphabet` up to `max`
    /// code points: by simulation over the instructions, closing over
    /// splits only.
    fn language(n: &Nfa, alphabet: &[char], max: usize) -> Vec<alloc::string::String> {
        let closure = |seeds: &[Pc]| -> Vec<Pc> {
            let mut seen = alloc::vec![false; n.len()];
            let mut stack: Vec<Pc> = seeds.to_vec();
            let mut out = Vec::new();
            while let Some(pc) = stack.pop() {
                if core::mem::replace(&mut seen[pc as usize], true) {
                    continue;
                }
                match n.insts[pc as usize] {
                    Inst::Split(a, b) => stack.extend([a, b]),
                    _ => out.push(pc),
                }
            }
            out
        };
        let mut out = Vec::new();
        let mut frontier: Vec<(alloc::string::String, Vec<Pc>)> =
            alloc::vec![(alloc::string::String::new(), closure(&[n.start]))];
        for _ in 0..=max {
            let mut next = Vec::new();
            for (s, state) in &frontier {
                if state.iter().any(|&pc| n.insts[pc as usize] == Inst::Match) {
                    out.push(s.clone());
                }
                for &c in alphabet {
                    let moved: Vec<Pc> = state
                        .iter()
                        .filter_map(|&pc| match n.insts[pc as usize] {
                            Inst::Set { first, len, next }
                                if set_contains(n.set(first, len), c as u32) =>
                            {
                                Some(next)
                            }
                            _ => None,
                        })
                        .collect();
                    if !moved.is_empty() {
                        let mut t = s.clone();
                        t.push(c);
                        next.push((t, closure(&moved)));
                    }
                }
            }
            frontier = next;
        }
        out.sort();
        out
    }

    /// A lookaround compiles to one `Look` instruction in the pattern's
    /// NFA; its body to an NFA of its own, reversed for a lookahead (the
    /// reversed strings of the body's language), as written for a
    /// lookbehind, reading only the lookarounds nested in it.
    #[test]
    fn lookaround_bodies_and_their_reversal() {
        let o = Options::default();
        let p = "x(?=a(?:bc|d)*e?)(?<=a(?:bc|d)*e?)(?!(?<=q)z)";
        let ir = lower(&parse(p, &o).unwrap(), &o).unwrap();
        assert_eq!(ir.lookarounds, 4);
        let main = Nfa::new(&ir).unwrap();
        assert_eq!(main.looks, 4);
        let looks: Vec<u32> = main
            .insts
            .iter()
            .filter_map(|i| match *i {
                Inst::Look { index, .. } => Some(index),
                _ => None,
            })
            .collect();
        assert_eq!(looks.len(), 3, "{main:?}");
        assert!(main.check(u64::from(ir.expanded_size)));
        let sizes = ir.sizes();
        assert_eq!(sizes[ir.root as usize], u64::from(ir.expanded_size));
        let mut bodies: Vec<(u32, bool, Nfa)> = Vec::new();
        for (i, node) in ir.nodes.iter().enumerate() {
            if let IrKind::Look {
                index,
                behind,
                body,
                ..
            } = node.kind
            {
                let n = Nfa::body(&ir, i as u32, &sizes).unwrap();
                assert_eq!(n.looks, index);
                assert!(n.check(sizes[body as usize]));
                bodies.push((index, behind, n));
            }
        }
        bodies.sort_by_key(|b| b.0);
        let alphabet = ['a', 'b', 'c', 'd', 'e'];
        let forward = language(&bodies[1].2, &alphabet, 5);
        let reversed = language(&bodies[0].2, &alphabet, 5);
        // The lookahead's (index 0, numbered first) and the lookbehind's
        // (index 1) bodies are the same; one NFA is the other reversed.
        assert!(!bodies[0].1 && bodies[1].1);
        assert!(forward.contains(&"abcde".into()) && forward.contains(&"ad".into()));
        let mut flipped: Vec<alloc::string::String> =
            forward.iter().map(|s| s.chars().rev().collect()).collect();
        flipped.sort();
        assert_eq!(reversed, flipped);
        // The negative lookahead reads the lookbehind nested in it.
        let outer = &bodies[3];
        assert_eq!(outer.2.looks, 3);
        assert!(outer
            .2
            .insts
            .iter()
            .any(|i| matches!(i, Inst::Look { index: 2, .. })));
    }

    #[test]
    fn the_validator_rejects_bad_automata() {
        let (good, e) = nfa("a|b");
        let e = u64::from(e);
        assert!(good.check(e));
        let mut bad = good.clone();
        bad.start = 99;
        assert!(!bad.check(e));
        let mut bad = good.clone();
        bad.insts[0] = Inst::Split(0, 99);
        assert!(!bad.check(e));
        let mut bad = good.clone();
        bad.insts[0] = Inst::Set {
            first: 5,
            len: 1,
            next: 0,
        };
        assert!(!bad.check(e));
        let mut bad = good.clone();
        bad.insts.insert(0, Inst::Match);
        assert!(!bad.check(e));
        assert!(!good.check(0));
        // A set as the automata read it: each interval low end first and
        // within the code points, in order, and no two touching (the
        // DFA's alphabet is wrong for intervals that touch: with
        // `[(0, 5), (6, 9)]` it took U+0006, where the empty piece between
        // them begins, for a code point of the class outside the set).
        let set = |ranges: &[(u32, u32)]| Nfa {
            insts: vec![
                Inst::Set {
                    first: 0,
                    len: ranges.len() as u32,
                    next: 1,
                },
                Inst::Match,
            ],
            ranges: ranges.to_vec(),
            start: 0,
            looks: 0,
        };
        assert!(set(&[(0, 5), (7, 9)]).check(1));
        assert!(set(&[(0, 5), (7, 0x10_FFFF)]).check(1));
        assert!(!set(&[(0, 5), (6, 9)]).check(1), "touching");
        assert!(!set(&[(0, 5), (5, 9)]).check(1), "overlapping");
        assert!(!set(&[(7, 9), (0, 5)]).check(1), "out of order");
        assert!(!set(&[(5, 0)]).check(1), "high end first");
        assert!(!set(&[(0, 0x11_0000)]).check(1), "past U+10FFFF");
        assert!(!set(&[(0, u32::MAX), (7, 9)]).check(1), "past U+10FFFF");
    }

    #[test]
    fn set_membership() {
        let s = [(0x30, 0x39), (0x41, 0x5A), (0x10000, 0x10FFFF)];
        for (c, want) in [
            (0x2F, false),
            (0x30, true),
            (0x39, true),
            (0x3A, false),
            (0x41, true),
            (0x5B, false),
            (0xFFFF, false),
            (0x1F600, true),
        ] {
            assert_eq!(set_contains(&s, c), want, "{c:#x}");
        }
        assert!(!set_contains(&[], 0));
    }
}
