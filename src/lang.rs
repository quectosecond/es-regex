//! Verus only (the proof track, P4; `docs/VERIFICATION.md`): the language
//! of an NFA, as a specification over its instructions, compiled only when
//! the verifier sets `verus_keep_ghost`, never by plain rustc.
//!
//! **The specification** is [`Nfa::accepts`]: a run of the NFA over the
//! text, a sequence of configurations (an instruction and a boundary of
//! the text) each stepping to the next ([`Nfa::step`]), from the start
//! instruction at one boundary to `Match` at another. A `Set` instruction
//! steps over one code point of its set; a split, an assertion that holds
//! at the boundary and a lookaround whose row holds there step in place.
//! [`Nfa::matches`], the unanchored search `Regex::is_match` answers, is a
//! run between any two boundaries. Assertions are decided as ECMA-262
//! decides them (§22.2.2.4), from the code points on either side of the
//! boundary ([`assertion_holds`]); a lookaround is a truth value at a
//! boundary, given from outside (`looks`), as the rows of `look.rs` give
//! it. A run may read the text right to left (`rev`), as the NFA of a
//! lookahead's reversed body is read.
//!
//! **The theory** the DFA's proof rests on: the instructions reached in
//! place at one boundary ([`Nfa::closure`]), with its three laws (it holds
//! its seeds, it is closed under a step in place, and it is the least such
//! set); and the threads of a simulation ([`Nfa::threads`]), the
//! instructions alive at each boundary of a search read left to right,
//! which hold `Match` at some boundary exactly when the NFA matches
//! ([`Nfa::lemma_threads_match`]).

use crate::ir::Assertion;
use crate::nfa::{Inst, Nfa, Pc};
use vstd::prelude::*;

verus! {

/// Whether the code point `c` lies in one of the intervals `set`.
pub(crate) open spec fn in_set(set: Seq<(u32, u32)>, c: u32) -> bool {
    exists|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 <= c && c <= set[i].1
}

/// A set's intervals as the NFA's validator checks them: each written low
/// end first and within the code points (at most U+10FFFF), and each
/// ending at least two before the next begins: in order, and no two
/// touching. A binary search over them needs the order; the DFA's alphabet
/// needs that no two touch (`docs/VERIFICATION.md`, P4).
pub(crate) open spec fn ordered(set: Seq<(u32, u32)>) -> bool {
    &&& forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0 <= set[i].1 <= 0x10_FFFF
    &&& forall|i: int, j: int|
        0 <= i < j < set.len() ==> (#[trigger] set[i]).1 + 1 < (#[trigger] set[j]).0
}

/// The instructions a sequence holds, as a set.
pub(crate) open spec fn pcs(s: Seq<Pc>) -> ISet<Pc> {
    ISet::new(|p: Pc| s.contains(p))
}

/// How many of the intervals end before `c`.
pub(crate) open spec fn ends_before(set: Seq<(u32, u32)>, c: u32) -> nat
    decreases set.len(),
{
    if set.len() == 0 {
        0
    } else {
        ends_before(set.drop_last(), c) + if set.last().1 < c {
            1nat
        } else {
            0nat
        }
    }
}

/// Ordered intervals are sorted for a search of `c`: those that end
/// before it first, as many as [`ends_before`] counts, then the one that
/// holds it if any does, then those that begin after it.
pub(crate) proof fn lemma_ordered_search(set: Seq<(u32, u32)>, c: u32)
    requires
        ordered(set),
    ensures
        ({
            let a = ends_before(set, c) as int;
            let b = if a < set.len() && set[a].0 <= c { a + 1 } else { a };
            &&& 0 <= a <= b <= set.len()
            &&& forall|i: int| 0 <= i < a ==> (#[trigger] set[i]).1 < c
            &&& forall|i: int| a <= i < b ==> (#[trigger] set[i]).0 <= c <= set[i].1
            &&& forall|i: int| b <= i < set.len() ==> (#[trigger] set[i]).0 > c
            &&& (a < b <==> in_set(set, c))
        }),
    decreases set.len(),
{
    if set.len() > 0 {
        let t = set.drop_last();
        assert(forall|i: int| 0 <= i < t.len() ==> t[i] == set[i]);
        lemma_ordered_search(t, c);
    }
}

/// IsWordChar without `i` (§22.2.2.9.3, basicWordChars): the 63 ASCII
/// letters, digits and `_`.
pub(crate) open spec fn is_word(c: char) -> bool {
    let u = c as u32;
    (0x30 <= u && u <= 0x39) || (0x41 <= u && u <= 0x5A) || u == 0x5F || (0x61 <= u && u <= 0x7A)
}

/// The two code points that are word characters under `u` with `i` only
/// (extraWordChars): U+017F and U+212A.
pub(crate) open spec fn is_extra_word(c: char) -> bool {
    c as u32 == 0x17F || c as u32 == 0x212A
}

/// LineTerminator (§12.3): LF, CR, LS, PS.
pub(crate) open spec fn is_line_terminator(c: char) -> bool {
    let u = c as u32;
    u == 0x0A || u == 0x0D || u == 0x2028 || u == 0x2029
}

/// The code point before boundary `at` of `text`, if there is one.
pub(crate) open spec fn before(text: Seq<char>, at: int) -> Option<char> {
    if 0 < at <= text.len() {
        Some(text[at - 1])
    } else {
        None
    }
}

/// The code point after boundary `at` of `text`, if there is one.
pub(crate) open spec fn after(text: Seq<char>, at: int) -> Option<char> {
    if 0 <= at < text.len() {
        Some(text[at])
    } else {
        None
    }
}

/// A neighbour that is a word character.
pub(crate) open spec fn word_side(c: Option<char>) -> bool {
    match c {
        Some(x) => is_word(x),
        None => false,
    }
}

/// A neighbour that is a word character under `i`.
pub(crate) open spec fn word_i_side(c: Option<char>) -> bool {
    match c {
        Some(x) => is_word(x) || is_extra_word(x),
        None => false,
    }
}

/// A neighbour that is an end of the input or a line terminator.
pub(crate) open spec fn line_side(c: Option<char>) -> bool {
    match c {
        Some(x) => is_line_terminator(x),
        None => true,
    }
}

/// Whether assertion `a` holds at a boundary between the code points
/// `before` and `after` (§22.2.2.4, with the `m` flag resolved in the
/// assertion): what `pikevm::Boundary::holds` computes.
pub(crate) open spec fn assertion_holds(a: Assertion, before: Option<char>, after: Option<char>) -> bool {
    match a {
        Assertion::InputStart => before is None,
        Assertion::InputEnd => after is None,
        Assertion::LineStart => line_side(before),
        Assertion::LineEnd => line_side(after),
        Assertion::WordBoundary => word_side(before) != word_side(after),
        Assertion::NotWordBoundary => word_side(before) == word_side(after),
        Assertion::WordBoundaryIgnoreCase => word_i_side(before) != word_i_side(after),
        Assertion::NotWordBoundaryIgnoreCase => word_i_side(before) == word_i_side(after),
    }
}

/// The assertions that hold at boundary `at` of `text`.
pub(crate) open spec fn ah_at(text: Seq<char>, at: int) -> ISet<Assertion> {
    ISet::new(|a: Assertion| assertion_holds(a, before(text, at), after(text, at)))
}

/// The lookarounds that hold at boundary `at`, by their rows `looks`.
pub(crate) open spec fn lh_at(looks: spec_fn(u32, int) -> bool, at: int) -> ISet<u32> {
    ISet::new(|x: u32| looks(x, at))
}

/// The boundary a pass over `text` is at once it has read `k` code
/// points: `k`, or, reading right to left (`rev`), `k` from the end.
pub(crate) open spec fn pass_at(text: Seq<char>, rev: bool, k: nat) -> int {
    if rev {
        text.len() - k
    } else {
        k as int
    }
}

/// How many code points a pass has read when it is at boundary `at`
/// ([`pass_at`]'s inverse).
pub(crate) open spec fn pass_read_at(text: Seq<char>, rev: bool, at: int) -> nat {
    if rev {
        (text.len() - at) as nat
    } else {
        at as nat
    }
}

/// The code point a pass reads after it has read `k`: the one after its
/// boundary, or, reading right to left, the one before it.
pub(crate) open spec fn pass_read(text: Seq<char>, rev: bool, k: nat) -> char {
    if rev {
        text[text.len() - 1 - k]
    } else {
        text[k as int]
    }
}

/// The rows of a pattern without lookarounds: none holds anywhere
/// (`pikevm::NoRows`).
pub(crate) open spec fn no_rows() -> spec_fn(u32, int) -> bool {
    |x: u32, at: int| false
}

impl Nfa {
    /// Whether `p` is an instruction.
    pub(crate) open spec fn has(&self, p: Pc) -> bool {
        (p as int) < self.insts@.len()
    }

    /// Whether `p` is a `Match` instruction.
    pub(crate) open spec fn is_match(&self, p: Pc) -> bool {
        self.has(p) && self.insts@[p as int] is Match
    }

    /// The intervals of a `Set` instruction, as [`Nfa::set`] reads them:
    /// none if they do not lie within `ranges`.
    pub(crate) open spec fn spec_set(&self, first: u32, len: u32) -> Seq<(u32, u32)> {
        if first + len <= self.ranges@.len() {
            self.ranges@.subrange(first as int, first + len)
        } else {
            Seq::empty()
        }
    }

    /// What the validator ([`Nfa::check`]) checks of the instructions:
    /// the start and every target is an instruction, every set lies within
    /// `ranges` and is [`ordered`], every lookaround read is numbered
    /// below [`Nfa::looks`], and `Match` is the last instruction only.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.has(self.start)
        &&& forall|p: Pc| self.has(p) ==> #[trigger] self.inst_wf(p)
        // Every set in order, by index: also the set of an instruction
        // numbered past `u32::MAX`, which no target names and no run
        // reaches, but whose set the DFA's construction gathers, by index,
        // for its alphabet.
        &&& forall|i: int| 0 <= i < self.insts@.len() ==> #[trigger] self.set_ordered(i)
    }

    /// The set of the instruction at index `i`, if it is a `Set`, is
    /// [`ordered`] ([`Nfa::wf`]).
    pub(crate) open spec fn set_ordered(&self, i: int) -> bool {
        match self.insts@[i] {
            Inst::Set { first, len, .. } => ordered(self.spec_set(first, len)),
            _ => true,
        }
    }

    /// What the validator checks of instruction `p` ([`Nfa::wf`]).
    pub(crate) open spec fn inst_wf(&self, p: Pc) -> bool {
        self.has(p) && match self.insts@[p as int] {
            Inst::Set { first, len, next } => {
                &&& self.has(next)
                &&& first + len <= self.ranges@.len()
                &&& ordered(self.spec_set(first, len))
            },
            Inst::Split(x, y) => self.has(x) && self.has(y),
            Inst::Assert(_, next) => self.has(next),
            Inst::Look { index, next } => self.has(next) && index < self.looks,
            Inst::Match => p as int == self.insts@.len() - 1,
        }
    }

    /// Whether the NFA reads no lookaround's row: none of its instructions
    /// is a lookaround.
    pub(crate) open spec fn no_looks(&self) -> bool {
        forall|i: int| 0 <= i < self.insts@.len() ==> !(#[trigger] self.insts@[i] is Look)
    }

    /// Whether the `Set` instruction `p` steps over the code point `c` to
    /// `q`.
    pub(crate) open spec fn consumes(&self, p: Pc, c: char, q: Pc) -> bool {
        &&& self.has(p) && self.has(q)
        &&& match self.insts@[p as int] {
            Inst::Set { first, len, next } => q == next && in_set(self.spec_set(first, len), c as u32),
            _ => false,
        }
    }

    /// A step in place, at a boundary where the assertions `ah` and the
    /// lookarounds `lh` hold: from `p` to `q` through a split, an
    /// assertion that holds or a lookaround that holds.
    pub(crate) open spec fn eps(&self, ah: ISet<Assertion>, lh: ISet<u32>, p: Pc, q: Pc) -> bool {
        &&& self.has(p) && self.has(q)
        &&& match self.insts@[p as int] {
            Inst::Split(x, y) => q == x || q == y,
            Inst::Assert(a, next) => q == next && ah.contains(a),
            Inst::Look { index, next } => q == next && lh.contains(index),
            _ => false,
        }
    }

    /// One step of the NFA over `text`, whose lookarounds' rows are
    /// `looks`: from instruction `p` at boundary `i` to instruction `q` at
    /// boundary `j`. A set steps over the code point after the boundary,
    /// or before it when reading right to left (`rev`); the rest step in
    /// place.
    pub(crate) open spec fn step(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        p: Pc,
        i: int,
        q: Pc,
        j: int,
    ) -> bool {
        &&& 0 <= i <= text.len()
        &&& if rev {
            ||| (0 < i && j == i - 1 && self.consumes(p, text[i - 1], q))
            ||| (j == i && self.eps(ah_at(text, i), lh_at(looks, i), p, q))
        } else {
            ||| (i < text.len() && j == i + 1 && self.consumes(p, text[i], q))
            ||| (j == i && self.eps(ah_at(text, i), lh_at(looks, i), p, q))
        }
    }

    /// A run: configurations, an instruction and a boundary each, every
    /// one stepping to the next.
    pub(crate) open spec fn run(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        r: Seq<(Pc, int)>,
    ) -> bool {
        &&& r.len() > 0
        &&& forall|k: int|
            0 <= k < r.len() - 1 ==> self.step(
                text,
                looks,
                rev,
                (#[trigger] r[k]).0,
                r[k].1,
                r[k + 1].0,
                r[k + 1].1,
            )
    }

    /// **The NFA's language.** Whether the NFA accepts `text` between
    /// boundaries `i` and `j`: a run from the start instruction at `i` to
    /// `Match` at `j`.
    pub(crate) open spec fn accepts(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        i: int,
        j: int,
    ) -> bool {
        exists|r: Seq<(Pc, int)>|
            {
                &&& #[trigger] self.run(text, looks, rev, r)
                &&& r[0] == (self.start, i)
                &&& 0 <= i <= text.len()
                &&& r.last().1 == j
                &&& self.is_match(r.last().0)
            }
    }

    /// Whether the NFA matches somewhere in `text`, read left to right:
    /// the unanchored search, [`Nfa::accepts`] between some two
    /// boundaries.
    pub(crate) open spec fn matches(&self, text: Seq<char>, looks: spec_fn(u32, int) -> bool) -> bool {
        exists|i: int, j: int| #[trigger] self.accepts(text, looks, false, i, j)
    }

    // -----------------------------------------------------------------
    // The closure at one boundary.

    /// A path of steps in place.
    pub(crate) open spec fn eps_path(&self, ah: ISet<Assertion>, lh: ISet<u32>, path: Seq<Pc>) -> bool {
        &&& path.len() > 0
        &&& forall|k: int| 0 <= k < path.len() - 1 ==> self.eps(ah, lh, #[trigger] path[k], path[k + 1])
    }

    /// Whether `q` is reached from `p` by steps in place (none, if they
    /// are the same).
    pub(crate) open spec fn eps_reach(&self, ah: ISet<Assertion>, lh: ISet<u32>, p: Pc, q: Pc) -> bool {
        exists|path: Seq<Pc>| #[trigger] self.eps_path(ah, lh, path) && path[0] == p && path.last() == q
    }

    /// The closure of `seeds` at a boundary where the assertions `ah` and
    /// the lookarounds `lh` hold: the instructions reached from them by
    /// steps in place. With neither set holding anything, the closure over
    /// splits only.
    pub(crate) open spec fn closure(&self, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>) -> ISet<Pc> {
        ISet::new(|q: Pc| self.has(q) && exists|p: Pc| seeds.contains(p) && #[trigger] self.eps_reach(ah, lh, p, q))
    }

    /// The instructions of `s` that a DFA state keeps: all but the splits.
    pub(crate) open spec fn kept(&self, s: ISet<Pc>) -> ISet<Pc> {
        ISet::new(|q: Pc| s.contains(q) && self.has(q) && !(self.insts@[q as int] is Split))
    }

    /// Whether `s` holds a `Match` instruction.
    pub(crate) open spec fn matched(&self, s: ISet<Pc>) -> bool {
        exists|p: Pc| s.contains(p) && #[trigger] self.is_match(p)
    }

    /// The `Set` instructions of `s`.
    pub(crate) open spec fn sets_of(&self, s: ISet<Pc>) -> ISet<Pc> {
        ISet::new(|q: Pc| s.contains(q) && self.has(q) && self.insts@[q as int] is Set)
    }

    /// Where the `Set` instructions of `threads` that hold `c` step to.
    pub(crate) open spec fn moved(&self, threads: ISet<Pc>, c: char) -> ISet<Pc> {
        ISet::new(|q: Pc| exists|p: Pc| threads.contains(p) && #[trigger] self.consumes(p, c, q))
    }

    /// The closure holds its seeds that are instructions.
    pub(crate) proof fn lemma_closure_seed(&self, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>, p: Pc)
        requires
            seeds.contains(p),
            self.has(p),
        ensures
            self.closure(ah, lh, seeds).contains(p),
    {
        let path = seq![p];
        assert(self.eps_path(ah, lh, path) && path[0] == p && path.last() == p);
        assert(self.eps_reach(ah, lh, p, p));
    }

    /// The closure is closed under a step in place.
    pub(crate) proof fn lemma_closure_step(&self, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>, p: Pc, q: Pc)
        requires
            self.closure(ah, lh, seeds).contains(p),
            self.eps(ah, lh, p, q),
        ensures
            self.closure(ah, lh, seeds).contains(q),
    {
        let s = choose|s: Pc| seeds.contains(s) && #[trigger] self.eps_reach(ah, lh, s, p);
        let path = choose|path: Seq<Pc>| #[trigger] self.eps_path(ah, lh, path) && path[0] == s && path.last() == p;
        let longer = path.push(q);
        assert forall|k: int| 0 <= k < longer.len() - 1 implies self.eps(ah, lh, #[trigger] longer[k], longer[k + 1]) by {
            if k < path.len() - 1 {
                assert(self.eps(ah, lh, path[k], path[k + 1]));
            }
        }
        assert(self.eps_path(ah, lh, longer) && longer[0] == s && longer.last() == q);
        assert(self.eps_reach(ah, lh, s, q));
    }

    /// The closure is the least set that holds the seeds and is closed
    /// under a step in place: any such set `x` holds it.
    pub(crate) proof fn lemma_closure_least(&self, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>, x: ISet<Pc>)
        requires
            forall|p: Pc| seeds.contains(p) && self.has(p) ==> x.contains(p),
            forall|p: Pc, q: Pc| x.contains(p) && #[trigger] self.eps(ah, lh, p, q) ==> x.contains(q),
        ensures
            self.closure(ah, lh, seeds).subset_of(x),
    {
        assert forall|q: Pc| self.closure(ah, lh, seeds).contains(q) implies x.contains(q) by {
            let s = choose|s: Pc| seeds.contains(s) && #[trigger] self.eps_reach(ah, lh, s, q);
            let path = choose|path: Seq<Pc>| #[trigger] self.eps_path(ah, lh, path) && path[0] == s && path.last() == q;
            self.lemma_path_within(ah, lh, x, path, path.len() - 1);
        }
    }

    /// Every instruction of a path from a member of a closed set `x` is in
    /// `x`, when the path's end is an instruction.
    proof fn lemma_path_within(&self, ah: ISet<Assertion>, lh: ISet<u32>, x: ISet<Pc>, path: Seq<Pc>, k: int)
        requires
            self.eps_path(ah, lh, path),
            0 <= k < path.len(),
            self.has(path.last()),
            self.has(path[0]) ==> x.contains(path[0]),
            forall|p: Pc, q: Pc| x.contains(p) && #[trigger] self.eps(ah, lh, p, q) ==> x.contains(q),
        ensures
            x.contains(path[k]),
        decreases k,
    {
        if k == 0 {
            if path.len() > 1 {
                assert(self.eps(ah, lh, path[0], path[1]));
            }
        } else {
            self.lemma_path_within(ah, lh, x, path, k - 1);
            assert(self.eps(ah, lh, path[k - 1], path[k - 1 + 1]));
        }
    }

    /// The closure grows with its seeds and with the steps in place: where
    /// every step at one boundary is a step at another, and every seed
    /// that is an instruction is a seed there, the first closure lies
    /// within the second. From the three laws, with no path.
    pub(crate) proof fn lemma_closure_mono(
        &self,
        ah: ISet<Assertion>,
        lh: ISet<u32>,
        seeds: ISet<Pc>,
        ah2: ISet<Assertion>,
        lh2: ISet<u32>,
        seeds2: ISet<Pc>,
    )
        requires
            forall|p: Pc| seeds.contains(p) && self.has(p) ==> seeds2.contains(p),
            forall|p: Pc, q: Pc| #[trigger] self.eps(ah, lh, p, q) ==> self.eps(ah2, lh2, p, q),
        ensures
            self.closure(ah, lh, seeds).subset_of(self.closure(ah2, lh2, seeds2)),
    {
        let x = self.closure(ah2, lh2, seeds2);
        assert forall|p: Pc| seeds.contains(p) && self.has(p) implies x.contains(p) by {
            self.lemma_closure_seed(ah2, lh2, seeds2, p);
        }
        assert forall|p: Pc, q: Pc| x.contains(p) && #[trigger] self.eps(ah, lh, p, q) implies x.contains(q) by {
            self.lemma_closure_step(ah2, lh2, seeds2, p, q);
        }
        self.lemma_closure_least(ah, lh, seeds, x);
    }

    /// The closure over splits only lies within the closure at any
    /// boundary: a split steps in place whatever holds there.
    pub(crate) proof fn lemma_closure_splits_within(&self, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>)
        ensures
            self.closure(ISet::empty(), ISet::empty(), seeds).subset_of(self.closure(ah, lh, seeds)),
    {
        let e = ISet::<Assertion>::empty();
        let l = ISet::<u32>::empty();
        assert forall|p: Pc, q: Pc| #[trigger] self.eps(e, l, p, q) implies self.eps(ah, lh, p, q) by {}
        self.lemma_closure_mono(e, l, seeds, ah, lh, seeds);
    }

    // -----------------------------------------------------------------
    // The threads of a search read left to right.

    /// The instructions a search over `text` starts its closure from at
    /// boundary `k`: the start instruction (at every boundary if
    /// `unanchored`, else at the first only), and where the threads of the
    /// boundary before step to over the code point between.
    pub(crate) open spec fn seeds(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        unanchored: bool,
        k: nat,
    ) -> ISet<Pc>
        decreases k, 0nat,
    {
        if k == 0 {
            iset![self.start]
        } else {
            self.moved(self.threads(text, looks, unanchored, (k - 1) as nat), text[k - 1]).union(
                if unanchored {
                    iset![self.start]
                } else {
                    ISet::empty()
                },
            )
        }
    }

    /// The threads of a search over `text` at boundary `k`: the closure of
    /// its seeds there, with the boundary's assertions and lookarounds.
    pub(crate) open spec fn threads(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        unanchored: bool,
        k: nat,
    ) -> ISet<Pc>
        decreases k, 1nat,
    {
        self.closure(ah_at(text, k as int), lh_at(looks, k as int), self.seeds(text, looks, unanchored, k))
    }

    /// Whether every run from the start instruction meets `^` (the
    /// input's start) before it steps over a code point or reaches
    /// `Match`: at a boundary where `^` does not hold, the closure of the
    /// start instruction holds neither a set nor `Match`, whatever else
    /// holds there. What [`crate::dfa::anchored`] decides, reading left to
    /// right.
    pub(crate) open spec fn start_anchored(&self) -> bool {
        forall|ah: ISet<Assertion>, lh: ISet<u32>, q: Pc|
            !ah.contains(Assertion::InputStart) && #[trigger] self.closure(ah, lh, iset![self.start]).contains(q)
                ==> !(self.insts@[q as int] is Set) && !(self.insts@[q as int] is Match)
    }

    /// Whether a run read left to right leads from the start instruction
    /// at boundary `i` to `p` at boundary `k`.
    pub(crate) open spec fn reaches(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        i: int,
        p: Pc,
        k: int,
    ) -> bool {
        exists|r: Seq<(Pc, int)>|
            #[trigger] self.run(text, looks, false, r) && r[0] == (self.start, i) && r.last() == (p, k)
    }

    /// The instructions a search's runs reach at boundary `k`: from the
    /// start instruction at a boundary up to `k` (any if `unanchored`,
    /// else the first).
    pub(crate) open spec fn reached(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        unanchored: bool,
        k: nat,
    ) -> ISet<Pc> {
        ISet::new(
            |p: Pc|
                self.has(p) && exists|i: int|
                    0 <= i <= k && (unanchored || i == 0) && #[trigger] self.reaches(text, looks, i, p, k as int),
        )
    }

    /// A run and one more step are a run.
    proof fn lemma_run_push(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        r: Seq<(Pc, int)>,
        q: Pc,
        j: int,
    )
        requires
            self.run(text, looks, false, r),
            self.step(text, looks, false, r.last().0, r.last().1, q, j),
        ensures
            self.run(text, looks, false, r.push((q, j))),
    {
        let longer = r.push((q, j));
        assert forall|k: int| 0 <= k < longer.len() - 1 implies self.step(
            text,
            looks,
            false,
            (#[trigger] longer[k]).0,
            longer[k].1,
            longer[k + 1].0,
            longer[k + 1].1,
        ) by {
            if k < r.len() - 1 {
                assert(self.step(text, looks, false, r[k].0, r[k].1, r[k + 1].0, r[k + 1].1));
            }
        }
    }

    /// What a run reaches, and one more step from there, a run reaches.
    proof fn lemma_reaches_step(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        i: int,
        p: Pc,
        k: int,
        q: Pc,
        j: int,
    )
        requires
            self.reaches(text, looks, i, p, k),
            self.step(text, looks, false, p, k, q, j),
        ensures
            self.reaches(text, looks, i, q, j),
    {
        let r = choose|r: Seq<(Pc, int)>|
            #[trigger] self.run(text, looks, false, r) && r[0] == (self.start, i) && r.last() == (p, k);
        self.lemma_run_push(text, looks, r, q, j);
        let longer = r.push((q, j));
        assert(longer[0] == r[0]);
        assert(longer.last() == (q, j));
    }

    /// **The threads are reached** (the simulation is sound): every thread
    /// at boundary `k` ends a run from the start instruction at a boundary
    /// up to `k`, the first if the search is not `unanchored`. By
    /// induction on `k`, and at each boundary by the closure's being the
    /// least set: the seeds are reached (the start instruction by the run
    /// of no step, the others by the run to a thread of the boundary
    /// before and the step over the code point between), and what a step
    /// in place reaches from a reached instruction is reached.
    proof fn lemma_threads_sound(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        unanchored: bool,
        k: nat,
    )
        requires
            k <= text.len(),
        ensures
            self.threads(text, looks, unanchored, k).subset_of(self.reached(text, looks, unanchored, k)),
        decreases k,
    {
        let ah = ah_at(text, k as int);
        let lh = lh_at(looks, k as int);
        let seeds = self.seeds(text, looks, unanchored, k);
        let x = self.reached(text, looks, unanchored, k);
        if k > 0 {
            self.lemma_threads_sound(text, looks, unanchored, (k - 1) as nat);
        }
        assert forall|p: Pc| seeds.contains(p) && self.has(p) implies x.contains(p) by {
            if p == self.start && (k == 0 || unanchored) {
                let r = seq![(self.start, k as int)];
                assert(self.run(text, looks, false, r) && r[0] == (self.start, k as int) && r.last() == (
                    p,
                    k as int,
                ));
                assert(self.reaches(text, looks, k as int, p, k as int));
            } else {
                let prev = self.threads(text, looks, unanchored, (k - 1) as nat);
                assert(self.moved(prev, text[k - 1]).contains(p));
                let o = choose|o: Pc| prev.contains(o) && #[trigger] self.consumes(o, text[k - 1], p);
                assert(self.reached(text, looks, unanchored, (k - 1) as nat).contains(o));
                let i = choose|i: int|
                    0 <= i <= k - 1 && (unanchored || i == 0) && #[trigger] self.reaches(text, looks, i, o, k - 1);
                assert(self.step(text, looks, false, o, k - 1, p, k as int));
                self.lemma_reaches_step(text, looks, i, o, k - 1, p, k as int);
            }
        }
        assert forall|p: Pc, q: Pc| x.contains(p) && #[trigger] self.eps(ah, lh, p, q) implies x.contains(q) by {
            let i = choose|i: int|
                0 <= i <= k && (unanchored || i == 0) && #[trigger] self.reaches(text, looks, i, p, k as int);
            assert(self.step(text, looks, false, p, k as int, q, k as int));
            self.lemma_reaches_step(text, looks, i, p, k as int, q, k as int);
        }
        self.lemma_closure_least(ah, lh, seeds, x);
    }

    /// Threads that hold `Match` at a boundary of the text are a match:
    /// the run that reaches it ([`Nfa::lemma_threads_sound`]) is an
    /// accepting run.
    proof fn lemma_threads_accept(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        unanchored: bool,
        k: nat,
    )
        requires
            k <= text.len(),
            self.matched(self.threads(text, looks, unanchored, k)),
        ensures
            self.matches(text, looks),
    {
        let t = self.threads(text, looks, unanchored, k);
        let p = choose|p: Pc| t.contains(p) && #[trigger] self.is_match(p);
        self.lemma_threads_sound(text, looks, unanchored, k);
        assert(self.reached(text, looks, unanchored, k).contains(p));
        let i = choose|i: int|
            0 <= i <= k && (unanchored || i == 0) && #[trigger] self.reaches(text, looks, i, p, k as int);
        let r = choose|r: Seq<(Pc, int)>|
            #[trigger] self.run(text, looks, false, r) && r[0] == (self.start, i) && r.last() == (p, k as int);
        assert(self.accepts(text, looks, false, i, k as int));
    }

    /// **A run stays in the threads** (the simulation is complete): every
    /// configuration of a run read left to right from the start
    /// instruction, at any boundary if the search is `unanchored`, else at
    /// the first, has its instruction among the threads at its boundary.
    /// By induction along the run: the start instruction is a seed where
    /// the run starts, a step in place stays in the closure, and a step
    /// over a code point lands on a seed of the next boundary. The run's
    /// last instruction is to be one (as `Match` is): then every one is,
    /// each stepping to the next.
    proof fn lemma_run_in_threads(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        unanchored: bool,
        r: Seq<(Pc, int)>,
        m: int,
    )
        requires
            self.run(text, looks, false, r),
            r[0].0 == self.start,
            0 <= r[0].1 <= text.len(),
            unanchored || r[0].1 == 0,
            self.has(r.last().0),
            0 <= m < r.len(),
        ensures
            0 <= r[m].1 <= text.len(),
            self.threads(text, looks, unanchored, r[m].1 as nat).contains(r[m].0),
        decreases m,
    {
        if m == 0 {
            if r.len() > 1 {
                assert(self.step(text, looks, false, r[0].0, r[0].1, r[1].0, r[1].1));
            }
            let k = r[0].1 as nat;
            let seeds = self.seeds(text, looks, unanchored, k);
            assert(seeds.contains(self.start));
            self.lemma_closure_seed(ah_at(text, k as int), lh_at(looks, k as int), seeds, self.start);
        } else {
            self.lemma_run_in_threads(text, looks, unanchored, r, m - 1);
            let p = r[m - 1].0;
            let i = r[m - 1].1;
            let q = r[m].0;
            let j = r[m].1;
            assert(self.step(text, looks, false, r[m - 1].0, r[m - 1].1, r[m - 1 + 1].0, r[m - 1 + 1].1));
            let k = i as nat;
            let t = self.threads(text, looks, unanchored, k);
            if j == i {
                self.lemma_closure_step(
                    ah_at(text, i),
                    lh_at(looks, i),
                    self.seeds(text, looks, unanchored, k),
                    p,
                    q,
                );
            } else {
                assert(self.consumes(p, text[i], q));
                assert(self.moved(t, text[i]).contains(q));
                let k1 = (k + 1) as nat;
                let seeds = self.seeds(text, looks, unanchored, k1);
                assert((k1 - 1) as nat == k);
                assert(seeds.contains(q));
                self.lemma_closure_seed(ah_at(text, k1 as int), lh_at(looks, k1 as int), seeds, q);
            }
        }
    }

    /// A run of an NFA anchored at the input's start, from the start
    /// instruction at a later boundary, stays at that boundary, in the
    /// closure of the start instruction there: `^` does not hold after a
    /// code point, so that closure holds no set to step over.
    proof fn lemma_anchored_run(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        r: Seq<(Pc, int)>,
        m: int,
    )
        requires
            self.start_anchored(),
            self.run(text, looks, false, r),
            r[0].0 == self.start,
            0 < r[0].1 <= text.len(),
            self.has(r.last().0),
            0 <= m < r.len(),
        ensures
            r[m].1 == r[0].1,
            self.closure(ah_at(text, r[0].1), lh_at(looks, r[0].1), iset![self.start]).contains(r[m].0),
        decreases m,
    {
        let i = r[0].1;
        let ah = ah_at(text, i);
        let lh = lh_at(looks, i);
        let c = self.closure(ah, lh, iset![self.start]);
        if m == 0 {
            if r.len() > 1 {
                assert(self.step(text, looks, false, r[0].0, r[0].1, r[1].0, r[1].1));
            }
            self.lemma_closure_seed(ah, lh, iset![self.start], self.start);
        } else {
            self.lemma_anchored_run(text, looks, r, m - 1);
            assert(self.step(text, looks, false, r[m - 1].0, r[m - 1].1, r[m - 1 + 1].0, r[m - 1 + 1].1));
            assert(before(text, i) is Some);
            assert(!ah.contains(Assertion::InputStart));
            assert(c.contains(r[m - 1].0));
            assert(!(self.insts@[r[m - 1].0 as int] is Set));
            self.lemma_closure_step(ah, lh, iset![self.start], r[m - 1].0, r[m].0);
        }
    }

    /// **The threads decide the search.** The NFA matches somewhere in
    /// `text` exactly when the threads of the unanchored search hold
    /// `Match` at some boundary.
    pub(crate) proof fn lemma_threads_match(&self, text: Seq<char>, looks: spec_fn(u32, int) -> bool)
        ensures
            self.matches(text, looks) <==> exists|k: nat|
                k <= text.len() && #[trigger] self.matched(self.threads(text, looks, true, k)),
    {
        if self.matches(text, looks) {
            let (i, j) = choose|i: int, j: int| #[trigger] self.accepts(text, looks, false, i, j);
            let r = choose|r: Seq<(Pc, int)>|
                {
                    &&& #[trigger] self.run(text, looks, false, r)
                    &&& r[0] == (self.start, i)
                    &&& 0 <= i <= text.len()
                    &&& r.last().1 == j
                    &&& self.is_match(r.last().0)
                };
            self.lemma_run_in_threads(text, looks, true, r, r.len() - 1);
            let k = j as nat;
            assert(self.threads(text, looks, true, k).contains(r.last().0));
            assert(k <= text.len() && self.matched(self.threads(text, looks, true, k)));
        }
        if exists|k: nat| k <= text.len() && #[trigger] self.matched(self.threads(text, looks, true, k)) {
            let k = choose|k: nat| k <= text.len() && #[trigger] self.matched(self.threads(text, looks, true, k));
            self.lemma_threads_accept(text, looks, true, k);
        }
    }

    /// For an NFA anchored at the input's start, the threads started at
    /// the first boundary alone decide the search.
    pub(crate) proof fn lemma_threads_match_anchored(&self, text: Seq<char>, looks: spec_fn(u32, int) -> bool)
        requires
            self.start_anchored(),
        ensures
            self.matches(text, looks) <==> exists|k: nat|
                k <= text.len() && #[trigger] self.matched(self.threads(text, looks, false, k)),
    {
        if self.matches(text, looks) {
            let (i, j) = choose|i: int, j: int| #[trigger] self.accepts(text, looks, false, i, j);
            let r = choose|r: Seq<(Pc, int)>|
                {
                    &&& #[trigger] self.run(text, looks, false, r)
                    &&& r[0] == (self.start, i)
                    &&& 0 <= i <= text.len()
                    &&& r.last().1 == j
                    &&& self.is_match(r.last().0)
                };
            if i > 0 {
                // An accepting run from a later boundary would end, with
                // `Match`, in the closure of the start instruction where
                // `^` does not hold: an anchored NFA has none.
                self.lemma_anchored_run(text, looks, r, r.len() - 1);
                let c = self.closure(ah_at(text, i), lh_at(looks, i), iset![self.start]);
                assert(before(text, i) is Some);
                assert(!ah_at(text, i).contains(Assertion::InputStart));
                assert(c.contains(r.last().0));
                assert(false);
            }
            self.lemma_run_in_threads(text, looks, false, r, r.len() - 1);
            let k = j as nat;
            assert(self.threads(text, looks, false, k).contains(r.last().0));
            assert(k <= text.len() && self.matched(self.threads(text, looks, false, k)));
        }
        if exists|k: nat| k <= text.len() && #[trigger] self.matched(self.threads(text, looks, false, k)) {
            let k = choose|k: nat| k <= text.len() && #[trigger] self.matched(self.threads(text, looks, false, k));
            self.lemma_threads_accept(text, looks, false, k);
        }
    }

    /// The threads started at the first boundary alone decide whether the
    /// NFA accepts from the text's start: `text` between boundary 0 and
    /// some boundary. What a search anchored at the input's start
    /// answers, of any NFA.
    pub(crate) proof fn lemma_threads_match_prefix(&self, text: Seq<char>, looks: spec_fn(u32, int) -> bool)
        ensures
            (exists|j: int| #[trigger] self.accepts(text, looks, false, 0, j)) <==> exists|k: nat|
                k <= text.len() && #[trigger] self.matched(self.threads(text, looks, false, k)),
    {
        if exists|j: int| #[trigger] self.accepts(text, looks, false, 0, j) {
            let j = choose|j: int| #[trigger] self.accepts(text, looks, false, 0, j);
            let r = choose|r: Seq<(Pc, int)>|
                {
                    &&& #[trigger] self.run(text, looks, false, r)
                    &&& r[0] == (self.start, 0int)
                    &&& 0 <= 0int <= text.len()
                    &&& r.last().1 == j
                    &&& self.is_match(r.last().0)
                };
            self.lemma_run_in_threads(text, looks, false, r, r.len() - 1);
            let k = j as nat;
            assert(self.threads(text, looks, false, k).contains(r.last().0));
            assert(k <= text.len() && self.matched(self.threads(text, looks, false, k)));
        }
        if exists|k: nat| k <= text.len() && #[trigger] self.matched(self.threads(text, looks, false, k)) {
            let k = choose|k: nat| k <= text.len() && #[trigger] self.matched(self.threads(text, looks, false, k));
            let t = self.threads(text, looks, false, k);
            let p = choose|p: Pc| t.contains(p) && #[trigger] self.is_match(p);
            self.lemma_threads_sound(text, looks, false, k);
            assert(self.reached(text, looks, false, k).contains(p));
            let i = choose|i: int|
                0 <= i <= k && (false || i == 0) && #[trigger] self.reaches(text, looks, i, p, k as int);
            let r = choose|r: Seq<(Pc, int)>|
                #[trigger] self.run(text, looks, false, r) && r[0] == (self.start, i) && r.last() == (p, k as int);
            assert(self.accepts(text, looks, false, 0, k as int));
        }
    }

    /// A search that starts at the first boundary only and has no thread
    /// at boundary `k` has none at any later one: nothing steps over a
    /// code point, and no thread starts.
    pub(crate) proof fn lemma_threads_none(&self, text: Seq<char>, looks: spec_fn(u32, int) -> bool, k: nat, j: nat)
        requires
            self.threads(text, looks, false, k) == ISet::<Pc>::empty(),
            k <= j,
        ensures
            self.threads(text, looks, false, j) == ISet::<Pc>::empty(),
        decreases j,
    {
        if j > k {
            self.lemma_threads_none(text, looks, k, (j - 1) as nat);
            let prev = self.threads(text, looks, false, (j - 1) as nat);
            assert(self.moved(prev, text[j - 1]) =~= ISet::<Pc>::empty());
            assert(self.seeds(text, looks, false, j) =~= ISet::<Pc>::empty());
            assert(self.threads(text, looks, false, j) =~= ISet::<Pc>::empty());
        }
    }

    // -----------------------------------------------------------------
    // The threads of a pass, read in either direction.

    /// The instructions a pass over `text` starts its closure from once
    /// it has read `k` code points, left to right or, with `rev`, right
    /// to left: the start instruction, at every boundary, and where the
    /// threads of the boundary read before step to over the code point
    /// between. Read left to right they are the seeds of the unanchored
    /// search ([`Nfa::seeds`]).
    pub(crate) open spec fn pass_seeds(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        k: nat,
    ) -> ISet<Pc>
        decreases k, 0nat,
    {
        if k == 0 {
            iset![self.start]
        } else {
            self.moved(
                self.pass_threads(text, looks, rev, (k - 1) as nat),
                pass_read(text, rev, (k - 1) as nat),
            ).union(iset![self.start])
        }
    }

    /// The threads of a pass over `text` once it has read `k` code
    /// points: the closure of its seeds at the boundary it is at
    /// ([`pass_at`]), with that boundary's assertions and lookarounds.
    pub(crate) open spec fn pass_threads(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        k: nat,
    ) -> ISet<Pc>
        decreases k, 1nat,
    {
        let i = pass_at(text, rev, k);
        self.closure(ah_at(text, i), lh_at(looks, i), self.pass_seeds(text, looks, rev, k))
    }

    /// Whether a run read in the direction `rev` leads from the start
    /// instruction at boundary `i` to `p` at boundary `j`.
    pub(crate) open spec fn pass_reaches(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        i: int,
        p: Pc,
        j: int,
    ) -> bool {
        exists|r: Seq<(Pc, int)>|
            #[trigger] self.run(text, looks, rev, r) && r[0] == (self.start, i) && r.last() == (p, j)
    }

    /// The instructions a pass's runs reach at boundary `j`, from the
    /// start instruction at any boundary of the text.
    pub(crate) open spec fn pass_reached(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        j: int,
    ) -> ISet<Pc> {
        ISet::new(
            |p: Pc|
                self.has(p) && exists|i: int|
                    0 <= i <= text.len() && #[trigger] self.pass_reaches(text, looks, rev, i, p, j),
        )
    }

    /// What a run reaches, and one more step from there, a run reaches,
    /// in either direction.
    proof fn lemma_pass_reaches_step(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        i: int,
        p: Pc,
        k: int,
        q: Pc,
        j: int,
    )
        requires
            self.pass_reaches(text, looks, rev, i, p, k),
            self.step(text, looks, rev, p, k, q, j),
        ensures
            self.pass_reaches(text, looks, rev, i, q, j),
    {
        let r = choose|r: Seq<(Pc, int)>|
            #[trigger] self.run(text, looks, rev, r) && r[0] == (self.start, i) && r.last() == (p, k);
        let longer = r.push((q, j));
        assert forall|m: int| 0 <= m < longer.len() - 1 implies self.step(
            text,
            looks,
            rev,
            (#[trigger] longer[m]).0,
            longer[m].1,
            longer[m + 1].0,
            longer[m + 1].1,
        ) by {
            if m < r.len() - 1 {
                assert(self.step(text, looks, rev, r[m].0, r[m].1, r[m + 1].0, r[m + 1].1));
            }
        }
        assert(self.run(text, looks, rev, longer));
        assert(longer[0] == r[0]);
        assert(longer.last() == (q, j));
    }

    /// **A pass's threads are reached:** every thread of a pass that has
    /// read `k` code points ends a run, in the pass's direction, from the
    /// start instruction at some boundary. As [`Nfa::lemma_threads_sound`],
    /// by induction on `k` and the closure's being the least set.
    proof fn lemma_pass_sound(&self, text: Seq<char>, looks: spec_fn(u32, int) -> bool, rev: bool, k: nat)
        requires
            k <= text.len(),
        ensures
            self.pass_threads(text, looks, rev, k).subset_of(
                self.pass_reached(text, looks, rev, pass_at(text, rev, k)),
            ),
        decreases k,
    {
        let at = pass_at(text, rev, k);
        let ah = ah_at(text, at);
        let lh = lh_at(looks, at);
        let seeds = self.pass_seeds(text, looks, rev, k);
        let x = self.pass_reached(text, looks, rev, at);
        if k > 0 {
            self.lemma_pass_sound(text, looks, rev, (k - 1) as nat);
        }
        assert forall|p: Pc| seeds.contains(p) && self.has(p) implies x.contains(p) by {
            if p == self.start {
                let r = seq![(self.start, at)];
                assert(self.run(text, looks, rev, r) && r[0] == (self.start, at) && r.last() == (p, at));
                assert(self.pass_reaches(text, looks, rev, at, p, at));
            } else {
                let k0 = (k - 1) as nat;
                let at0 = pass_at(text, rev, k0);
                let c = pass_read(text, rev, k0);
                let prev = self.pass_threads(text, looks, rev, k0);
                assert(self.moved(prev, c).contains(p));
                let o = choose|o: Pc| prev.contains(o) && #[trigger] self.consumes(o, c, p);
                assert(self.pass_reached(text, looks, rev, at0).contains(o));
                let i = choose|i: int|
                    0 <= i <= text.len() && #[trigger] self.pass_reaches(text, looks, rev, i, o, at0);
                assert(self.step(text, looks, rev, o, at0, p, at));
                self.lemma_pass_reaches_step(text, looks, rev, i, o, at0, p, at);
            }
        }
        assert forall|p: Pc, q: Pc| x.contains(p) && #[trigger] self.eps(ah, lh, p, q) implies x.contains(q) by {
            let i = choose|i: int| 0 <= i <= text.len() && #[trigger] self.pass_reaches(text, looks, rev, i, p, at);
            assert(self.step(text, looks, rev, p, at, q, at));
            self.lemma_pass_reaches_step(text, looks, rev, i, p, at, q, at);
        }
        self.lemma_closure_least(ah, lh, seeds, x);
    }

    /// **A run stays in a pass's threads:** every configuration of a run
    /// read in the pass's direction from the start instruction, at any
    /// boundary, has its instruction among the pass's threads at its
    /// boundary. As [`Nfa::lemma_run_in_threads`], by induction along
    /// the run.
    proof fn lemma_run_in_pass(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        r: Seq<(Pc, int)>,
        m: int,
    )
        requires
            self.run(text, looks, rev, r),
            r[0].0 == self.start,
            0 <= r[0].1 <= text.len(),
            self.has(r.last().0),
            0 <= m < r.len(),
        ensures
            0 <= r[m].1 <= text.len(),
            self.pass_threads(text, looks, rev, pass_read_at(text, rev, r[m].1)).contains(r[m].0),
        decreases m,
    {
        if m == 0 {
            if r.len() > 1 {
                assert(self.step(text, looks, rev, r[0].0, r[0].1, r[1].0, r[1].1));
            }
            let k = pass_read_at(text, rev, r[0].1);
            let at = pass_at(text, rev, k);
            let seeds = self.pass_seeds(text, looks, rev, k);
            assert(seeds.contains(self.start));
            self.lemma_closure_seed(ah_at(text, at), lh_at(looks, at), seeds, self.start);
        } else {
            self.lemma_run_in_pass(text, looks, rev, r, m - 1);
            let p = r[m - 1].0;
            let i = r[m - 1].1;
            let q = r[m].0;
            let j = r[m].1;
            assert(self.step(text, looks, rev, r[m - 1].0, r[m - 1].1, r[m - 1 + 1].0, r[m - 1 + 1].1));
            let k = pass_read_at(text, rev, i);
            let t = self.pass_threads(text, looks, rev, k);
            if j == i {
                self.lemma_closure_step(ah_at(text, i), lh_at(looks, i), self.pass_seeds(text, looks, rev, k), p, q);
            } else {
                let c = pass_read(text, rev, k);
                assert(self.consumes(p, c, q));
                assert(self.moved(t, c).contains(q));
                let k1 = (k + 1) as nat;
                assert(k1 == pass_read_at(text, rev, j));
                let seeds = self.pass_seeds(text, looks, rev, k1);
                assert((k1 - 1) as nat == k);
                assert(seeds.contains(q));
                self.lemma_closure_seed(ah_at(text, j), lh_at(looks, j), seeds, q);
            }
        }
    }

    /// **The threads decide a pass's row.** The threads of a pass that
    /// has read `k` code points hold `Match` exactly when the NFA, read
    /// in the pass's direction, accepts the text from some boundary to
    /// the one the pass is at: for a lookbehind's body read left to
    /// right, some `s[i..j]` that ends at the boundary; for a
    /// lookahead's, built reversed and read right to left, some
    /// `s[j..i]` that starts there.
    pub(crate) proof fn lemma_pass_threads(
        &self,
        text: Seq<char>,
        looks: spec_fn(u32, int) -> bool,
        rev: bool,
        k: nat,
    )
        requires
            k <= text.len(),
        ensures
            self.matched(self.pass_threads(text, looks, rev, k)) <==> exists|i: int| #[trigger]
                self.accepts(text, looks, rev, i, pass_at(text, rev, k)),
    {
        let at = pass_at(text, rev, k);
        let t = self.pass_threads(text, looks, rev, k);
        if self.matched(t) {
            let p = choose|p: Pc| t.contains(p) && #[trigger] self.is_match(p);
            self.lemma_pass_sound(text, looks, rev, k);
            assert(self.pass_reached(text, looks, rev, at).contains(p));
            let i = choose|i: int| 0 <= i <= text.len() && #[trigger] self.pass_reaches(text, looks, rev, i, p, at);
            let r = choose|r: Seq<(Pc, int)>|
                #[trigger] self.run(text, looks, rev, r) && r[0] == (self.start, i) && r.last() == (p, at);
            assert(self.accepts(text, looks, rev, i, at));
        }
        if exists|i: int| #[trigger] self.accepts(text, looks, rev, i, at) {
            let i = choose|i: int| #[trigger] self.accepts(text, looks, rev, i, at);
            let r = choose|r: Seq<(Pc, int)>|
                {
                    &&& #[trigger] self.run(text, looks, rev, r)
                    &&& r[0] == (self.start, i)
                    &&& 0 <= i <= text.len()
                    &&& r.last().1 == at
                    &&& self.is_match(r.last().0)
                };
            self.lemma_run_in_pass(text, looks, rev, r, r.len() - 1);
            assert(pass_read_at(text, rev, at) == k);
            assert(t.contains(r.last().0));
        }
    }

    /// Two boundaries that agree on every assertion and lookaround the NFA
    /// reads give the same closure.
    pub(crate) proof fn lemma_closure_agree(
        &self,
        ah: ISet<Assertion>,
        lh: ISet<u32>,
        ah2: ISet<Assertion>,
        lh2: ISet<u32>,
        seeds: ISet<Pc>,
    )
        requires
            forall|p: Pc|
                self.has(p) ==> match #[trigger] self.insts@[p as int] {
                    Inst::Assert(a, _) => ah.contains(a) == ah2.contains(a),
                    Inst::Look { index, .. } => lh.contains(index) == lh2.contains(index),
                    _ => true,
                },
        ensures
            self.closure(ah, lh, seeds) == self.closure(ah2, lh2, seeds),
    {
        // A step in place at one boundary is one at the other: a split
        // reads neither, and what an assertion or a lookaround reads is
        // the same at both. So each closure lies within the other.
        assert forall|p: Pc, q: Pc| #[trigger] self.eps(ah, lh, p, q) implies self.eps(ah2, lh2, p, q) by {
            let _ = self.insts@[p as int];
        }
        assert forall|p: Pc, q: Pc| #[trigger] self.eps(ah2, lh2, p, q) implies self.eps(ah, lh, p, q) by {
            let _ = self.insts@[p as int];
        }
        self.lemma_closure_mono(ah, lh, seeds, ah2, lh2, seeds);
        self.lemma_closure_mono(ah2, lh2, seeds, ah, lh, seeds);
        assert(self.closure(ah, lh, seeds) =~= self.closure(ah2, lh2, seeds));
    }

    /// A DFA state keeps enough: the closure at a boundary of what a state
    /// keeps of its seeds' closure over splits holds the same instructions
    /// other than splits as the closure of the seeds themselves.
    pub(crate) proof fn lemma_closure_of_kept(&self, ah: ISet<Assertion>, lh: ISet<u32>, seeds: ISet<Pc>)
        ensures
            self.kept(self.closure(ah, lh, self.kept(self.closure(ISet::empty(), ISet::empty(), seeds))))
                == self.kept(self.closure(ah, lh, seeds)),
    {
        let e = ISet::<Assertion>::empty();
        let l = ISet::<u32>::empty();
        // The closure over splits, what a state keeps of it, the closure
        // of that at the boundary, and the closure of the seeds there.
        let c0 = self.closure(e, l, seeds);
        let k0 = self.kept(c0);
        let c1 = self.closure(ah, lh, k0);
        let c2 = self.closure(ah, lh, seeds);
        // The state's closure lies within the seeds': what the state
        // keeps is in the closure over splits, which is within the
        // seeds' closure, and that is closed under a step.
        self.lemma_closure_splits_within(ah, lh, seeds);
        assert forall|p: Pc| k0.contains(p) && self.has(p) implies c2.contains(p) by {
            assert(c0.contains(p));
        }
        assert forall|p: Pc, q: Pc| c2.contains(p) && #[trigger] self.eps(ah, lh, p, q) implies c2.contains(q) by {
            self.lemma_closure_step(ah, lh, seeds, p, q);
        }
        self.lemma_closure_least(ah, lh, k0, c2);
        // The seeds' closure lies within the two others together, which
        // hold the seeds and are closed under a step: a step from the
        // state's closure stays in it; a step from a split of the closure
        // over splits stays in that; and an instruction of the closure
        // over splits that is no split is one the state keeps, a seed of
        // the state's closure.
        let x = c0.union(c1);
        assert forall|p: Pc| seeds.contains(p) && self.has(p) implies x.contains(p) by {
            self.lemma_closure_seed(e, l, seeds, p);
        }
        assert forall|p: Pc, q: Pc| x.contains(p) && #[trigger] self.eps(ah, lh, p, q) implies x.contains(q) by {
            if c1.contains(p) {
                self.lemma_closure_step(ah, lh, k0, p, q);
            } else if self.insts@[p as int] is Split {
                assert(self.eps(e, l, p, q));
                self.lemma_closure_step(e, l, seeds, p, q);
            } else {
                assert(k0.contains(p));
                self.lemma_closure_seed(ah, lh, k0, p);
                self.lemma_closure_step(ah, lh, k0, p, q);
            }
        }
        self.lemma_closure_least(ah, lh, seeds, x);
        assert forall|q: Pc| self.kept(c2).contains(q) implies self.kept(c1).contains(q) by {
            if !c1.contains(q) {
                assert(x.contains(q));
                assert(k0.contains(q));
                self.lemma_closure_seed(ah, lh, k0, q);
            }
        }
        assert(self.kept(c1) =~= self.kept(c2));
    }
}

} // verus!
