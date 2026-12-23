//! Verus only (the proof track, P4; `docs/VERIFICATION.md`, link 6): the
//! simulation, the subset construction's tables against the NFA's threads;
//! compiled only when the verifier sets `verus_keep_ghost`, never by plain
//! rustc.
//!
//! A theorem about NFAs and tables alone, with no code in it. For one
//! search ([`Sim`]: an NFA, an alphabet that models its sets, the needs
//! that cover its assertions, and a text), the state the tables are in at
//! boundary k of the text is the state of the instructions
//! [`Sim::state`], what a DFA state keeps of the closure over splits of
//! the simulation's seeds there (`Nfa::seeds`), with the kind of the code
//! point before ([`Sim::kept_kind`]). Three facts carry it:
//!
//! - **the kinds** decide every assertion the NFA has as the code points
//!   do (`lemma_kinds`), so the closure the construction takes at a
//!   boundary is the NFA's there (`Nfa::lemma_closure_agree`), and of the
//!   state's instructions it holds what the threads hold, splits apart
//!   (`Nfa::lemma_closure_of_kept`): [`lemma_sim_kept`];
//! - **the classes** decide every set as the code points do
//!   (`Classes::models`), so what the construction moves to on a class is
//!   what the threads step to over a code point of it
//!   ([`lemma_sim_moved`]), and the next state's instructions are the
//!   next boundary's ([`lemma_sim_next`]);
//! - **the dead state** is final: once a state holds no instruction, no
//!   later boundary's threads hold `Match` ([`lemma_sim_dead`]).
//!
//! [`lemma_sim_run`] is then the induction along the text: what the table
//! computes from boundary k on is whether the threads hold `Match` at some
//! boundary from k on, and `Nfa::lemma_threads_match` (or its anchored
//! form) makes that the NFA's search ([`lemma_sim_decide`]).

use super::*;
use crate::lang::{after, ah_at, before, lh_at};

verus! {

/// One search simulated: an NFA, its sets' indices, the alphabet, the
/// sets, the needs, whether the start instruction is in every state, and
/// the text.
pub(super) ghost struct Sim {
    pub nfa: Nfa,
    pub set_of: Seq<u32>,
    pub classes: Classes,
    pub sets: Seq<Seq<(u32, u32)>>,
    pub needs: Needs,
    pub unanchored: bool,
    pub text: Seq<char>,
}

impl Sim {
    /// What the simulation needs of its parts: the hypotheses of
    /// `lemma_tables_decide` on the NFA, the alphabet and the needs, but
    /// one. That the NFA reads no lookaround (`Nfa::no_looks`) is not
    /// needed: where no row holds (`no_rows`), a lookaround never steps,
    /// in the NFA's runs as in the construction's closure, which is taken
    /// with no lookaround holding (`Abs::boundary`).
    pub(super) open spec fn ok(&self) -> bool {
        &&& self.nfa.wf()
        &&& self.classes.models(self.sets, self.needs)
        &&& set_of_ok(self.nfa, self.set_of, self.sets)
        &&& needs_cover(self.nfa, self.needs)
    }

    /// The subset construction's specification for this search.
    pub(super) open spec fn abs(&self) -> Abs {
        abs_of(self.nfa, self.set_of, self.classes, self.needs, self.unanchored)
    }

    /// The class of the code point after boundary `k`.
    pub(super) open spec fn class(&self, k: int) -> int {
        self.classes.alphabet.spec_class(self.text[k])
    }

    /// The kind the state at boundary `k` keeps: the input's start, or
    /// the kind of the class read before.
    pub(super) open spec fn kept_kind(&self, k: int) -> u8 {
        if k == 0 {
            self.abs().first_kind
        } else {
            self.abs().kept_kind[self.class(k - 1)]
        }
    }

    /// The kind read at boundary `k`: the kind of the class after it, or
    /// the input's end.
    pub(super) open spec fn read_kind(&self, k: int) -> u8 {
        if k >= self.text.len() {
            self.abs().end_kind
        } else {
            self.abs().input_kind[self.class(k)]
        }
    }

    /// The seeds of the search at boundary `k` (`Nfa::seeds`).
    pub(super) open spec fn seeds(&self, k: nat) -> ISet<Pc> {
        self.nfa.seeds(self.text, no_rows(), self.unanchored, k)
    }

    /// The threads of the search at boundary `k` (`Nfa::threads`).
    pub(super) open spec fn threads(&self, k: nat) -> ISet<Pc> {
        self.nfa.threads(self.text, no_rows(), self.unanchored, k)
    }

    /// The instructions of the DFA's state at boundary `k`: the seeds
    /// closed over splits, the splits left out.
    pub(super) open spec fn state(&self, k: nat) -> ISet<Pc> {
        self.nfa.kept(self.nfa.closure(ISet::empty(), ISet::empty(), self.seeds(k)))
    }

    /// The closure the construction takes of the state at boundary `k`,
    /// between the kind kept and the kind read there.
    pub(super) open spec fn boundary(&self, k: nat) -> ISet<Pc> {
        self.abs().boundary(self.state(k), self.kept_kind(k as int), self.read_kind(k as int))
    }

    /// Whether the threads hold `Match` at some boundary from `k` on.
    pub(super) open spec fn matched_from(&self, k: nat) -> bool {
        exists|j: nat| k <= j <= self.text.len() && #[trigger] self.nfa.matched(self.threads(j))
    }
}

/// **The kinds at a boundary** decide every assertion the NFA has as the
/// code points on either side do (`lemma_kinds`, for the kinds the
/// alphabet gives the two classes, each one its code points may have).
proof fn lemma_sim_kinds(sim: Sim, k: nat)
    requires
        sim.ok(),
        k <= sim.text.len(),
    ensures
        forall|p: Pc|
            sim.nfa.has(p) ==> match #[trigger] sim.nfa.insts@[p as int] {
                Inst::Assert(a, _) => ahk(sim.kept_kind(k as int), sim.read_kind(k as int)).contains(a) == ah_at(
                    sim.text,
                    k as int,
                ).contains(a),
                _ => true,
            },
{
    let text = sim.text;
    let needs = sim.needs;
    let kind = sim.classes.kind@;
    let b = before(text, k as int);
    let f = after(text, k as int);
    let kb = if k > 0 {
        kind[sim.class(k - 1)]
    } else {
        0u8
    };
    let ka = if k < text.len() {
        kind[sim.class(k as int)]
    } else {
        0u8
    };
    if k > 0 {
        assert(kind_ok(needs, kb, text[k - 1]));
    }
    if k < text.len() {
        assert(kind_ok(needs, ka, text[k as int]));
    }
    assert(sim.kept_kind(k as int) == needs.spec_before(
        if b is None {
            K_START
        } else {
            kb
        },
    ));
    assert(sim.read_kind(k as int) == needs.spec_after(
        if f is None {
            K_END
        } else {
            ka
        },
    ));
    assert forall|p: Pc| sim.nfa.has(p) implies match #[trigger] sim.nfa.insts@[p as int] {
        Inst::Assert(a, _) => ahk(sim.kept_kind(k as int), sim.read_kind(k as int)).contains(a) == ah_at(
            sim.text,
            k as int,
        ).contains(a),
        _ => true,
    } by {
        match sim.nfa.insts@[p as int] {
            Inst::Assert(a, _) => {
                assert(needs.covers(a));
                lemma_kinds(needs, a, b, f, kb, ka);
            },
            _ => {},
        }
    }
}

/// The closure the construction takes at boundary `k`, of any
/// instructions, is the NFA's closure there: the two agree on every
/// assertion the NFA has ([`lemma_sim_kinds`]), and no lookaround holds
/// in either.
proof fn lemma_sim_closure(sim: Sim, k: nat, s: ISet<Pc>)
    requires
        sim.ok(),
        k <= sim.text.len(),
    ensures
        sim.abs().boundary(s, sim.kept_kind(k as int), sim.read_kind(k as int)) == sim.nfa.closure(
            ah_at(sim.text, k as int),
            lh_at(no_rows(), k as int),
            s,
        ),
{
    lemma_sim_kinds(sim, k);
    sim.nfa.lemma_closure_agree(
        ahk(sim.kept_kind(k as int), sim.read_kind(k as int)),
        ISet::empty(),
        ah_at(sim.text, k as int),
        lh_at(no_rows(), k as int),
        s,
    );
}

/// **The state holds the threads.** The closure the construction takes of
/// the state at boundary `k` holds the instructions the threads hold
/// there, splits apart (`Nfa::lemma_closure_of_kept`).
proof fn lemma_sim_kept(sim: Sim, k: nat)
    requires
        sim.ok(),
        k <= sim.text.len(),
    ensures
        sim.nfa.kept(sim.boundary(k)) == sim.nfa.kept(sim.threads(k)),
{
    lemma_sim_closure(sim, k, sim.state(k));
    sim.nfa.lemma_closure_of_kept(ah_at(sim.text, k as int), lh_at(no_rows(), k as int), sim.seeds(k));
}

/// Sets that keep the same instructions hold `Match` together: it is no
/// split.
proof fn lemma_matched_kept(nfa: Nfa, a: ISet<Pc>, b: ISet<Pc>)
    requires
        nfa.kept(a) == nfa.kept(b),
    ensures
        nfa.matched(a) == nfa.matched(b),
{
    if nfa.matched(a) {
        let p = choose|p: Pc| a.contains(p) && #[trigger] nfa.is_match(p);
        assert(nfa.kept(a).contains(p));
        assert(nfa.kept(b).contains(p));
    }
    if nfa.matched(b) {
        let p = choose|p: Pc| b.contains(p) && #[trigger] nfa.is_match(p);
        assert(nfa.kept(b).contains(p));
        assert(nfa.kept(a).contains(p));
    }
}

/// The construction's closure at boundary `k` holds `Match` exactly when
/// the threads do.
proof fn lemma_sim_matched(sim: Sim, k: nat)
    requires
        sim.ok(),
        k <= sim.text.len(),
    ensures
        sim.nfa.matched(sim.boundary(k)) == sim.nfa.matched(sim.threads(k)),
{
    lemma_sim_kept(sim, k);
    lemma_matched_kept(sim.nfa, sim.boundary(k), sim.threads(k));
}

/// **The classes decide the sets.** A `Set` instruction's bitmap holds the
/// class of the code point after boundary `k` exactly when its set holds
/// the code point (`set_of_ok`, `Classes::models`); and its target is an
/// instruction (`Nfa::wf`).
proof fn lemma_sim_set(sim: Sim, p: Pc, k: nat)
    requires
        sim.ok(),
        k < sim.text.len(),
        sim.nfa.has(p),
    ensures
        match sim.nfa.insts@[p as int] {
            Inst::Set { first, len, next } => {
                &&& sim.nfa.has(next)
                &&& sim.abs().holds_class(p, sim.class(k as int)) <==> in_set(
                    sim.nfa.spec_set(first, len),
                    sim.text[k as int] as u32,
                )
            },
            _ => true,
        },
{
    match sim.nfa.insts@[p as int] {
        Inst::Set { first, len, next } => {
            assert(sim.nfa.inst_wf(p));
            let i = sim.set_of[p as int] as int;
            let ch = sim.text[k as int];
            assert(0 <= i < sim.sets.len());
            assert(sim.sets[i] == sim.nfa.spec_set(first, len));
            assert(class_bit(sim.classes.holds@[i], sim.classes.alphabet.spec_class(ch)) <==> in_set(
                sim.sets[i],
                ch as u32,
            ));
        },
        _ => {},
    }
}

/// **A step on a class is a step over its code point.** What the
/// construction moves to from its closure at boundary `k`, on the class of
/// the code point after it, is what the threads step to over that code
/// point: the two hold the same `Set` instructions ([`lemma_sim_kept`]),
/// and each holds the class exactly when it holds the code point
/// ([`lemma_sim_set`]).
proof fn lemma_sim_moved(sim: Sim, k: nat)
    requires
        sim.ok(),
        k < sim.text.len(),
    ensures
        sim.abs().moved(sim.boundary(k), sim.class(k as int)) == sim.nfa.moved(
            sim.threads(k),
            sim.text[k as int],
        ),
{
    let nfa = sim.nfa;
    let abs = sim.abs();
    let b = sim.boundary(k);
    let t = sim.threads(k);
    let c = sim.class(k as int);
    let ch = sim.text[k as int];
    let m1 = abs.moved(b, c);
    let m2 = nfa.moved(t, ch);
    lemma_sim_kept(sim, k);
    assert forall|q: Pc| m1.contains(q) implies m2.contains(q) by {
        let p = choose|p: Pc|
            b.contains(p) && nfa.has(p) && (#[trigger] nfa.insts@[p as int] matches Inst::Set { next, .. } && next
                == q) && abs.holds_class(p, c);
        lemma_sim_set(sim, p, k);
        assert(nfa.kept(b).contains(p));
        assert(nfa.kept(t).contains(p));
        assert(nfa.consumes(p, ch, q));
    }
    assert forall|q: Pc| m2.contains(q) implies m1.contains(q) by {
        let p = choose|p: Pc| t.contains(p) && #[trigger] nfa.consumes(p, ch, q);
        lemma_sim_set(sim, p, k);
        assert(nfa.kept(t).contains(p));
        assert(nfa.kept(b).contains(p));
        assert(b.contains(p) && nfa.has(p) && (nfa.insts@[p as int] matches Inst::Set { next, .. } && next == q)
            && abs.holds_class(p, c));
    }
    assert(m1 =~= m2);
}

/// **The next state is the next boundary's.** The instructions the
/// construction gives the state after the state at boundary `k` reads the
/// class of the code point after it are the state's at boundary `k + 1`:
/// the seeds there are what the threads step to and the start instruction
/// (unless anchored), as the construction's are what it moves to and its
/// extra.
proof fn lemma_sim_next(sim: Sim, k: nat)
    requires
        sim.ok(),
        k < sim.text.len(),
    ensures
        sim.abs().next(sim.state(k), sim.kept_kind(k as int), sim.class(k as int)) == sim.state((k + 1) as nat),
{
    lemma_sim_moved(sim, k);
    let k1 = (k + 1) as nat;
    assert((k1 - 1) as nat == k);
    assert(sim.seeds(k1) == sim.nfa.moved(sim.threads(k), sim.text[k as int]).union(sim.abs().extra));
}

/// The first state's instructions are the state's at the first boundary.
proof fn lemma_sim_first(sim: Sim)
    ensures
        sim.abs().first() == sim.state(0),
{
}

/// A state that holds `Match` is at a boundary whose threads hold it: the
/// closure over splits lies within the closure at the boundary.
proof fn lemma_sim_state_matched(sim: Sim, k: nat)
    requires
        sim.nfa.matched(sim.state(k)),
    ensures
        sim.nfa.matched(sim.threads(k)),
{
    let nfa = sim.nfa;
    let p = choose|p: Pc| sim.state(k).contains(p) && #[trigger] nfa.is_match(p);
    nfa.lemma_closure_splits_within(ah_at(sim.text, k as int), lh_at(no_rows(), k as int), sim.seeds(k));
    assert(sim.threads(k).contains(p));
}

/// **The dead state is final.** Once the state at a boundary holds no
/// instruction, the threads hold `Match` at no boundary from there on.
/// The construction's closure of no instruction holds none, so the
/// threads there hold nothing but splits: no `Match`, and no set to step
/// from, so the next boundary's seeds are the start instruction at most;
/// and the closure over splits of the start instruction lies within this
/// boundary's state, where it is seeded too, so the next state holds no
/// instruction either.
proof fn lemma_sim_dead(sim: Sim, k: nat, j: nat)
    requires
        sim.ok(),
        k <= j <= sim.text.len(),
        sim.state(k) =~= ISet::empty(),
    ensures
        !sim.nfa.matched(sim.threads(j)),
    decreases j - k,
{
    let nfa = sim.nfa;
    let e = ISet::<Assertion>::empty();
    let l = ISet::<u32>::empty();
    lemma_sim_kept(sim, k);
    assert(sim.boundary(k) =~= ISet::empty());
    assert(nfa.kept(sim.threads(k)) =~= ISet::empty());
    if j == k {
        if nfa.matched(sim.threads(k)) {
            let p = choose|p: Pc| sim.threads(k).contains(p) && #[trigger] nfa.is_match(p);
            assert(nfa.kept(sim.threads(k)).contains(p));
        }
    } else {
        let k1 = (k + 1) as nat;
        let start = iset![nfa.start];
        assert((k1 - 1) as nat == k);
        let moved = nfa.moved(sim.threads(k), sim.text[k as int]);
        assert forall|q: Pc| !moved.contains(q) by {
            if moved.contains(q) {
                let p = choose|p: Pc| sim.threads(k).contains(p) && #[trigger] nfa.consumes(p, sim.text[k as int], q);
                assert(nfa.kept(sim.threads(k)).contains(p));
            }
        }
        let c1 = nfa.closure(e, l, sim.seeds(k1));
        if sim.unanchored {
            assert(sim.seeds(k).contains(nfa.start));
            nfa.lemma_closure_mono(e, l, sim.seeds(k1), e, l, sim.seeds(k));
        } else {
            assert(sim.seeds(k1) =~= ISet::empty());
        }
        assert forall|q: Pc| !sim.state(k1).contains(q) by {
            if sim.state(k1).contains(q) {
                assert(c1.contains(q));
                if sim.unanchored {
                    assert(sim.state(k).contains(q));
                }
            }
        }
        assert(sim.state(k1) =~= ISet::empty());
        lemma_sim_dead(sim, k1, j);
    }
}

/// **The induction along the text.** From a state `s` that is the state
/// of boundary `k` (`Abs::target` of the kind kept and the instructions
/// there), the table's verdict on the rest of the classes is whether the
/// threads hold `Match` at some boundary from `k` on. The accepting state
/// is the state of instructions that hold `Match`, which the threads at
/// `k` then hold; the dead state is final ([`lemma_sim_dead`]); any other
/// state answers at the input's end by whether its closure there holds
/// `Match`, as the threads do ([`lemma_sim_matched`]), and before it goes,
/// on the class read, to the accepting state if the closure holds `Match`,
/// else to the state of boundary `k + 1` ([`lemma_sim_next`]).
proof fn lemma_sim_run(
    sim: Sim,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    syms: Seq<int>,
    k: nat,
    s: u16,
)
    requires
        sim.ok(),
        sim.abs().tables(table, eoi, start, sem),
        syms.len() == sim.text.len(),
        forall|i: int| 0 <= i < syms.len() ==> syms[i] == sim.class(i),
        k <= sim.text.len(),
        sim.abs().target(s, sim.kept_kind(k as int), sim.state(k), sem),
    ensures
        table_run(table, eoi, sim.abs().classes(), s, syms, k as int) == sim.matched_from(k),
    decreases sim.text.len() - k,
{
    let nfa = sim.nfa;
    let abs = sim.abs();
    let n = abs.classes();
    let len = sim.text.len();
    if s == 1 {
        assert(nfa.matched(sim.state(k)));
        lemma_sim_state_matched(sim, k);
        assert(sim.matched_from(k));
    } else if s == 0 {
        assert(sim.state(k) =~= ISet::empty());
        assert forall|j: nat| k <= j <= len implies !#[trigger] nfa.matched(sim.threads(j)) by {
            lemma_sim_dead(sim, k, j);
        }
        assert(!sim.matched_from(k));
    } else {
        assert(sem[s - 2].0 == sim.kept_kind(k as int));
        assert(sem[s - 2].1 == sim.state(k));
        lemma_sim_matched(sim, k);
        if k >= len {
            assert(eoi[s as int] == nfa.matched(abs.boundary(sem[s - 2].1, sem[s - 2].0, abs.end_kind)));
            assert(eoi[s as int] == nfa.matched(sim.threads(k)));
            assert(table_run(table, eoi, n, s, syms, k as int) == eoi[s as int]);
            assert(sim.matched_from(k) == nfa.matched(sim.threads(k)));
        } else {
            let c = sim.class(k as int);
            assert(syms[k as int] == c);
            assert(0 <= c < n);
            let t = cell(table, n, s as int, c);
            assert(table_run(table, eoi, n, s, syms, k as int) == table_run(table, eoi, n, t, syms, k as int + 1));
            assert(sim.read_kind(k as int) == abs.input_kind[c]);
            if nfa.matched(sim.threads(k)) {
                assert(t == 1);
                assert(sim.matched_from(k));
            } else {
                let k1 = (k + 1) as nat;
                lemma_sim_next(sim, k);
                assert(abs.target(t, abs.kept_kind[c], abs.next(sem[s - 2].1, sem[s - 2].0, c), sem));
                assert(sim.kept_kind(k1 as int) == abs.kept_kind[c]);
                lemma_sim_run(sim, table, eoi, start, sem, syms, k1, t);
                if sim.matched_from(k) {
                    let j = choose|j: nat| k <= j <= len && #[trigger] nfa.matched(sim.threads(j));
                    assert(k1 <= j);
                    assert(sim.matched_from(k1));
                }
                if sim.matched_from(k1) {
                    let j = choose|j: nat| k1 <= j <= len && #[trigger] nfa.matched(sim.threads(j));
                    assert(k <= j <= len && nfa.matched(sim.threads(j)));
                }
            }
        }
    }
}

/// **The simulation.** The table's verdict on the classes of the text,
/// from the first state, is whether the NFA matches somewhere in it: it
/// is whether the threads hold `Match` at some boundary
/// ([`lemma_sim_run`]), which decides the search
/// (`Nfa::lemma_threads_match`; for a search whose states do not all hold
/// the start instruction, of an NFA anchored at the input's start,
/// `Nfa::lemma_threads_match_anchored`).
pub(super) proof fn lemma_sim_decide(
    sim: Sim,
    table: Seq<u16>,
    eoi: Seq<bool>,
    start: u16,
    sem: Seq<(u8, ISet<Pc>)>,
    syms: Seq<int>,
)
    requires
        sim.ok(),
        sim.unanchored || sim.nfa.start_anchored(),
        sim.abs().tables(table, eoi, start, sem),
        syms.len() == sim.text.len(),
        forall|i: int| 0 <= i < syms.len() ==> syms[i] == sim.class(i),
    ensures
        table_run(table, eoi, sim.classes.alphabet.n_classes() as int, start, syms, 0) == sim.nfa.matches(
            sim.text,
            no_rows(),
        ),
{
    lemma_sim_first(sim);
    lemma_sim_run(sim, table, eoi, start, sem, syms, 0, start);
    if sim.unanchored {
        sim.nfa.lemma_threads_match(sim.text, no_rows());
    } else {
        sim.nfa.lemma_threads_match_anchored(sim.text, no_rows());
    }
    if sim.nfa.matches(sim.text, no_rows()) {
        let k = choose|k: nat|
            k <= sim.text.len() && #[trigger] sim.nfa.matched(
                sim.nfa.threads(sim.text, no_rows(), sim.unanchored, k),
            );
        assert(0 <= k <= sim.text.len() && sim.nfa.matched(sim.threads(k)));
    }
    if sim.matched_from(0) {
        let j = choose|j: nat| 0 <= j <= sim.text.len() && #[trigger] sim.nfa.matched(sim.threads(j));
        assert(sim.nfa.matched(sim.nfa.threads(sim.text, no_rows(), sim.unanchored, j)));
    }
}

/// **The construction's tables are closed** (`tables_closed`): every
/// entry is the dead state, the accepting state or a state of `sem`
/// (`Abs::target`), the start state too, and the dead and the accepting
/// state's rows and verdicts are their own.
pub(super) proof fn lemma_sim_closed(abs: Abs, table: Seq<u16>, eoi: Seq<bool>, start: u16, sem: Seq<(u8, ISet<Pc>)>)
    requires
        abs.tables(table, eoi, start, sem),
    ensures
        tables_closed(table, eoi, abs.classes(), start),
{
    let n = abs.classes();
    let q = 2 + sem.len();
    assert(table.len() == eoi.len() * n);
    assert forall|i: int| 0 <= i < table.len() implies (#[trigger] table[i] as int) < eoi.len() by {
        let s = i / n;
        let c = i % n;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, n);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(i, n);
        assert(0 <= s < q) by (nonlinear_arith)
            requires
                0 <= i < q * n,
                n >= 1,
                i == n * s + c,
                0 <= c < n,
        ;
        assert(s * n + c == i) by (nonlinear_arith)
            requires
                i == n * s + c,
        ;
        assert(cell(table, n, s, c) == table[i]);
    }
}

} // verus!
