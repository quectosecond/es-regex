//! Sets of Unicode scalar values as sorted, disjoint, merged intervals.
//!
//! Every character set of the IR is one of these (`ARCHITECTURE.md`, "IR"):
//! literals, classes, `.`, `\d`, `\s`, `\w`, `\p{...}`, and under `i` their
//! closures under case folding (`unicode/mod.rs`). The universe is the
//! Unicode scalar values, 0 to 0x10FFFF without the surrogates
//! U+D800..U+DFFF: the subject is a `&str`, which never holds a surrogate,
//! so no set holds one either. `all()` is two intervals, a complement is
//! taken within them, and construction clips the surrogate block, so a
//! lone surrogate escape such as `\uD800`, or a class range inside the
//! block, is the empty set: it matches nothing, as `[]` does. The AST keeps
//! the escape's value.

// Some operations (membership) serve only the tests; and the table
// generator (`tools/ucd-gen`) includes this file for `SPACE` alone.
#![cfg_attr(not(test), allow(dead_code))]

use alloc::vec::Vec;

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The largest code point.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX: u32 = 0x10_FFFF;

/// The first surrogate code point, which no set holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const SURROGATE_FIRST: u32 = 0xD800;

/// The last surrogate code point.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const SURROGATE_LAST: u32 = 0xDFFF;

/// `\d`: DecimalDigit (§22.2.2.9, CharacterClassEscape :: d).
// Verus (P3b): spelt &'static, the lifetime it has anyway, since this
// Verus turns a constant into a function, where it cannot be elided; its
// value is not brought into the proof (external_body), which this Verus
// cannot coerce from an array in a constant: the proof takes it as some
// slice, and claims nothing of what it holds.
#[allow(clippy::redundant_static_lifetimes)]
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) const DIGIT: &'static [(u32, u32)] = &[(0x30, 0x39)];

/// `\w` without `i`: WordCharacters is basicWordChars, the 63 ASCII
/// letters, digits and `_` (§22.2.2.9.3).
// Verus (P3b): spelt &'static, the lifetime it has anyway, since this
// Verus turns a constant into a function, where it cannot be elided.
// (P4): its value is brought into the proof as a postcondition, proven of
// the array written here: its intervals are `spec_word` (below), which the
// alphabet's proof reads (`dfa.rs`). A constant with a postcondition is
// read by compiled code only, never by a specification, which is why the
// intervals are restated; the restatement is checked, not trusted.
#[allow(clippy::redundant_static_lifetimes)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ensures WORD@ =~= spec_word()))]
pub(crate) const WORD: &'static [(u32, u32)] =
    &[(0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A)];

/// `\w` under `u` with `i`: WordCharacters is basicWordChars and
/// extraWordChars, the code points outside it whose Canonicalize (simple
/// case folding) is in it: U+017F (LATIN SMALL LETTER LONG S, which folds to
/// `s`) and U+212A (KELVIN SIGN, which folds to `k`), in Unicode 17.0.0. A
/// test checks this against the folding tables (`unicode/tests.rs`).
// Verus (P3b): spelt &'static, the lifetime it has anyway, since this
// Verus turns a constant into a function, where it cannot be elided.
// (P4): its value is brought into the proof as a postcondition, proven of
// the array written here: its intervals are `spec_word_ignore_case`
// (below), which the alphabet's proof reads (`dfa.rs`). A constant with a
// postcondition is read by compiled code only, never by a specification,
// which is why the intervals are restated; the restatement is checked, not
// trusted.
#[allow(clippy::redundant_static_lifetimes)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ensures WORD_IGNORE_CASE@ =~= spec_word_ignore_case()))]
pub(crate) const WORD_IGNORE_CASE: &'static [(u32, u32)] = &[
    (0x30, 0x39),
    (0x41, 0x5A),
    (0x5F, 0x5F),
    (0x61, 0x7A),
    (0x17F, 0x17F),
    (0x212A, 0x212A),
];

/// `\s`: WhiteSpace and LineTerminator (§22.2.2.9, CharacterClassEscape ::
/// s; ECMA-262 §12.2 and §12.3), merged and sorted.
///
/// WhiteSpace is TAB, VT, FF, ZWNBSP (U+FEFF) and every code point of
/// General_Category Zs ("USP"). In Unicode 17.0.0, Zs is U+0020, U+00A0,
/// U+1680, U+2000..U+200A, U+202F, U+205F and U+3000
/// (`extracted/DerivedGeneralCategory.txt`, 17 code points), hard-coded here;
/// the table generator (`tools/ucd-gen`) checks this list against that file
/// whenever it runs, and so do the tests when the file is present.
/// LineTerminator is LF, CR, LS (U+2028) and PS (U+2029).
// Verus (P3b): spelt &'static, the lifetime it has anyway, since this
// Verus turns a constant into a function, where it cannot be elided; its
// value is not brought into the proof (external_body), which this Verus
// cannot coerce from an array in a constant: the proof takes it as some
// slice, and claims nothing of what it holds.
#[allow(clippy::redundant_static_lifetimes)]
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) const SPACE: &'static [(u32, u32)] = &[
    (0x09, 0x0D), // TAB, LF, VT, FF, CR
    (0x20, 0x20),
    (0xA0, 0xA0),
    (0x1680, 0x1680),
    (0x2000, 0x200A),
    (0x2028, 0x2029), // LS, PS
    (0x202F, 0x202F),
    (0x205F, 0x205F),
    (0x3000, 0x3000),
    (0xFEFF, 0xFEFF),
];

/// LineTerminator (§12.3): what `.` excludes without `s`, and what `^` and
/// `$` see under `m`.
// Verus (P3b): spelt &'static, the lifetime it has anyway, since this
// Verus turns a constant into a function, where it cannot be elided.
// (P4): its value is brought into the proof as a postcondition, proven of
// the array written here: its intervals are `spec_line_terminator`
// (below), which the alphabet's proof reads (`dfa.rs`). A constant with a
// postcondition is read by compiled code only, never by a specification,
// which is why the intervals are restated; the restatement is checked, not
// trusted.
#[allow(clippy::redundant_static_lifetimes)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ensures LINE_TERMINATOR@ =~= spec_line_terminator()))]
pub(crate) const LINE_TERMINATOR: &'static [(u32, u32)] =
    &[(0x0A, 0x0A), (0x0D, 0x0D), (0x2028, 0x2029)];

// Verus only (P4): the intervals of the fixed sets the DFA's alphabet is
// refined by, as specifications: each constant above is proven to hold
// exactly these; erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {

/// The intervals of [`WORD`].
pub(crate) open spec fn spec_word() -> Seq<(u32, u32)> {
    seq![(0x30u32, 0x39u32), (0x41u32, 0x5Au32), (0x5Fu32, 0x5Fu32), (0x61u32, 0x7Au32)]
}

/// The intervals of [`WORD_IGNORE_CASE`].
pub(crate) open spec fn spec_word_ignore_case() -> Seq<(u32, u32)> {
    seq![
        (0x30u32, 0x39u32),
        (0x41u32, 0x5Au32),
        (0x5Fu32, 0x5Fu32),
        (0x61u32, 0x7Au32),
        (0x17Fu32, 0x17Fu32),
        (0x212Au32, 0x212Au32),
    ]
}

/// The intervals of [`LINE_TERMINATOR`].
pub(crate) open spec fn spec_line_terminator() -> Seq<(u32, u32)> {
    seq![(0x0Au32, 0x0Au32), (0x0Du32, 0x0Du32), (0x2028u32, 0x2029u32)]
}

} // verus!

/// A set of Unicode scalar values: inclusive intervals, sorted, disjoint and
/// not adjacent (two intervals that touch are merged), each within
/// 0..=[`MAX`] and none meeting the surrogate block
/// [`SURROGATE_FIRST`]..=[`SURROGATE_LAST`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
// Verus (P3b): its derived `Clone` is taken by its specification in
// `trusted.rs` (this Verus gives a derived `Clone` none unless it is a copy).
#[cfg_attr(verus_keep_ghost, verus_verify, verifier::external_derive(Clone))]
pub(crate) struct CodePointSet {
    ranges: Vec<(u32, u32)>,
}

// Verus only (P3b): a set as the proof sees it, its intervals (`s@`), and
// the invariant its documentation states (`CodePointSet::wf`); erased by
// plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl View for CodePointSet {
    type V = Seq<(u32, u32)>;

    /// The intervals, in order.
    closed spec fn view(&self) -> Seq<(u32, u32)> {
        self.ranges@
    }
}

impl CodePointSet {
    /// The invariant: the intervals are a set's (`ranges_wf`).
    pub(crate) open spec fn wf(&self) -> bool {
        ranges_wf(self@)
    }

    /// The invariant as the type's (P3b, the class check): Verus checks it
    /// wherever a set is made, in the functions below, so that it holds of
    /// every set, a set read from a memo table included (lowering's
    /// property sets, whose map gives no facts of what it holds). The
    /// derived `Default` (the empty set, a set) and `Clone` (taken by its
    /// specification, `trusted.rs`) are not checked against it.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        ranges_wf(self.ranges@)
    }

    /// Every set has the invariant: the type's, as `wf` states it.
    pub(crate) proof fn lemma_wf(tracked &self)
        ensures
            self.wf(),
    {
        use_type_invariant(self);
    }
}

/// One interval of a set: `lo <= hi <= MAX`, clear of the surrogate block.
pub(crate) open spec fn interval_wf(r: (u32, u32)) -> bool {
    &&& r.0 <= r.1 <= MAX
    &&& (r.1 < SURROGATE_FIRST || r.0 > SURROGATE_LAST)
}

/// Every interval of `r` is one of a set's, in whatever order.
pub(crate) open spec fn all_intervals_wf(r: Seq<(u32, u32)>) -> bool {
    forall|k: int| 0 <= k < r.len() ==> #[trigger] interval_wf(r[k])
}

/// A set's intervals: each one an interval of a set, and each ending at
/// least two before the next begins (sorted, disjoint and not adjacent).
// Verus (upkeep): the order's trigger is the low end of an interval,
// `r[k].0`, where it was the interval, `r[k]`: an instance at `k` makes
// the term `r[k - 1]`, which matched again, down the sequence without end
// (a matching loop), so that a query that fails could not saturate (k04
// ran to the resource limit) and one that holds cost what the search's
// order happened to be. `r[k - 1].1` matches nothing.
pub(crate) open spec fn ranges_wf(r: Seq<(u32, u32)>) -> bool {
    &&& all_intervals_wf(r)
    &&& forall|k: int| 0 < k < r.len() ==> r[k - 1].1 + 1 < #[trigger] r[k].0
}

/// What `push_clipped(v, lo, hi)` leaves: `before` with at most two pieces
/// added, two only for an interval across the block; and when
/// `lo <= hi <= MAX`, each piece an interval of a set within `lo..=hi`, and
/// pieces added after a set's intervals that end before `lo` leave a set's
/// intervals.
pub(crate) open spec fn clipped(
    before: Seq<(u32, u32)>,
    after: Seq<(u32, u32)>,
    lo: u32,
    hi: u32,
) -> bool {
    &&& before.len() <= after.len() <= before.len() + 2
    &&& after.subrange(0, before.len() as int) == before
    &&& (hi < SURROGATE_FIRST || lo > SURROGATE_LAST) ==> after.len() <= before.len() + 1
    &&& lo <= hi <= MAX ==> forall|k: int| before.len() <= k < after.len() ==> {
        &&& #[trigger] interval_wf(after[k])
        &&& lo <= after[k].0
        &&& after[k].1 <= hi
    }
    &&& (lo <= hi <= MAX && ranges_wf(before) && (before.len() > 0 ==> before.last().1 + 1 < lo))
        ==> ranges_wf(after)
}

/// The same intervals in another order are each a set's still
/// (`normalize`, after `sort_unstable`).
proof fn lemma_permuted_intervals_wf(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>)
    requires
        a.to_multiset() == b.to_multiset(),
        all_intervals_wf(a),
    ensures
        all_intervals_wf(b),
{
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] interval_wf(b[k]) by {
        a.to_multiset_ensures();
        b.to_multiset_ensures();
        assert(b.contains(b[k]));
        assert(b.to_multiset().count(b[k]) > 0);
        assert(a.to_multiset().count(b[k]) > 0);
        assert(a.contains(b[k]));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == b[k];
        assert(interval_wf(a[j]));
    }
}

/// An interval appended: the intervals before it kept, and a set's
/// intervals still if it is one of a set's past their last.
proof fn lemma_pushed(s: Seq<(u32, u32)>, x: (u32, u32))
    ensures
        s.push(x).subrange(0, s.len() as int) == s,
        all_intervals_wf(s) && interval_wf(x) ==> all_intervals_wf(s.push(x)),
        ranges_wf(s) && interval_wf(x) && (s.len() > 0 ==> s.last().1 + 1 < x.0) ==> ranges_wf(
            s.push(x),
        ),
{
    assert(s.push(x).subrange(0, s.len() as int) =~= s);
}

/// `push_clipped` on intervals each a set's leaves only such intervals
/// (`from_ranges`).
proof fn lemma_clipped_all(before: Seq<(u32, u32)>, after: Seq<(u32, u32)>, lo: u32, hi: u32)
    requires
        clipped(before, after, lo, hi),
        lo <= hi <= MAX,
        all_intervals_wf(before),
    ensures
        all_intervals_wf(after),
{
    assert forall|k: int| 0 <= k < after.len() implies #[trigger] interval_wf(after[k]) by {
        if k < before.len() {
            assert(after.subrange(0, before.len() as int)[k] == after[k]);
        }
    }
}

/// `o` with its last interval extended to `hi`, if that is further: what
/// the merge (`normalize`, `union`) makes of an interval that overlaps or
/// touches the last.
pub(crate) open spec fn merge_last(o: Seq<(u32, u32)>, hi: u32) -> Seq<(u32, u32)> {
    o.update(o.len() - 1, (o.last().0, if hi < o.last().1 { o.last().1 } else { hi }))
}

/// One step of the merge (`normalize`, `union`): `(lo, hi)` merged into
/// the last interval, which it overlaps or touches, or appended past it.
/// The intervals stay a set's.
proof fn lemma_merge_step(o0: Seq<(u32, u32)>, o1: Seq<(u32, u32)>, lo: u32, hi: u32)
    requires
        ranges_wf(o0),
        interval_wf((lo, hi)),
        ({
            ||| {
                &&& o0.len() > 0
                &&& lo <= o0.last().1 + 1
                &&& o1 == merge_last(o0, hi)
            }
            ||| {
                &&& (o0.len() == 0 || o0.last().1 + 1 < lo)
                &&& o1 == o0.push((lo, hi))
            }
        }),
    ensures
        ranges_wf(o1),
        o1.len() <= o0.len() + 1,
{
    if o1.len() == o0.len() + 1 {
        lemma_pushed(o0, (lo, hi));
    } else {
        let n = o0.len() - 1;
        assert(interval_wf(o0[n]));
        assert forall|k: int| 0 <= k < o1.len() implies #[trigger] interval_wf(o1[k]) by {
            if k < n {
                assert(o1[k] == o0[k]);
            }
        }
        assert forall|k: int| 0 < k < o1.len() implies o1[k - 1].1 + 1 < (#[trigger] o1[k]).0 by {
            assert(o1[k - 1] == o0[k - 1]);
            if k < n {
                assert(o1[k] == o0[k]);
            }
        }
    }
}
} // verus!

/// Pushes `lo..=hi` (with `lo <= hi <= MAX`) onto `v` without its
/// surrogates: as it is, as one piece on either side of the block, as two,
/// or not at all.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        clipped(old(v)@, final(v)@, lo, hi),
))]
fn push_clipped(v: &mut Vec<(u32, u32)>, lo: u32, hi: u32) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s0 = v@; }
    if hi < SURROGATE_FIRST || lo > SURROGATE_LAST {
        v.push((lo, hi));
        #[cfg(verus_keep_ghost)]
        proof! { lemma_pushed(s0, (lo, hi)); }
        return;
    }
    if lo < SURROGATE_FIRST {
        v.push((lo, SURROGATE_FIRST - 1));
        #[cfg(verus_keep_ghost)]
        proof! { lemma_pushed(s0, (lo, (SURROGATE_FIRST - 1) as u32)); }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s1 = v@; }
    if hi > SURROGATE_LAST {
        v.push((SURROGATE_LAST + 1, hi));
        #[cfg(verus_keep_ghost)]
        proof! { lemma_pushed(s1, ((SURROGATE_LAST + 1) as u32, hi)); }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(v@.subrange(0, s0.len() as int) =~= s0); }
}

// Verus (P3b): the functions below without a receiver carry the marker
// `verus_impl_method_marker` before their `verus_spec`, as `verus_verify` on
// the impl block would add it: without it, a postcondition on an associated
// function without a receiver makes this Verus report `cannot find
// function` (its `ensures` names the function without `Self::`), and
// `verus_verify` on the block, with `cfg_attr` on the methods, reports
// `Multiple #[verus_spec] attributes`. The marker is removed by `verus_spec`
// and never reaches rustc.
impl CodePointSet {
    /// The empty set.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() == 0,
            r.wf(),
    ))]
    pub(crate) const fn new() -> Self {
        Self { ranges: Vec::new() }
    }

    /// Every Unicode scalar value: two intervals, either side of the
    /// surrogates.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() == 2,
            r.wf(),
    ))]
    pub(crate) fn all() -> Self {
        Self {
            ranges: alloc::vec![(0, SURROGATE_FIRST - 1), (SURROGATE_LAST + 1, MAX)],
        }
    }

    /// The set of the given intervals, in any order, overlapping or not.
    /// Intervals with `lo > hi` are ignored, bounds above [`MAX`] are
    /// clamped and surrogates are dropped, so that the result keeps the
    /// invariant whatever it is given.
    // Verus (P3b): a set, of at most two intervals for each given (one cut
    // in two by the surrogate block).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            r@.len() <= 2 * ranges@.len(),
    ))]
    pub(crate) fn from_ranges(ranges: &[(u32, u32)]) -> Self {
        let mut v = Vec::with_capacity(ranges.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == ranges@.len(),
                v@.len() <= 2 * it.index(),
                all_intervals_wf(v@),
        ))]
        for &(lo, hi) in ranges {
            if lo <= hi && lo <= MAX {
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost s0 = v@; }
                push_clipped(&mut v, lo, hi.min(MAX));
                #[cfg(verus_keep_ghost)]
                proof! { lemma_clipped_all(s0, v@, lo, if MAX < hi { MAX } else { hi }); }
            }
        }
        Self::normalize(v)
    }

    /// Sorts and merges `v`, whose intervals already satisfy
    /// `lo <= hi <= MAX` and avoid the surrogates, into a set.
    // Verus (P3b): no longer than `v`, and a set if `v`'s intervals are a
    // set's in any order: the merge keeps the intervals it makes sorted,
    // disjoint and not adjacent whatever the order it is given (each
    // interval is appended past the last or merged into it), and
    // `sort_unstable` permutes the intervals. (P3b, the class check: it
    // requires them a set's, as the type invariant does of what it makes;
    // its one caller, `from_ranges`, clips them so.)
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            all_intervals_wf(v@),
        ensures
            r@.len() <= v@.len(),
            r.wf(),
    ))]
    fn normalize(mut v: Vec<(u32, u32)>) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost v0 = v@; }
        v.sort_unstable();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost v1 = v@; }
        #[cfg(verus_keep_ghost)]
        proof! { if all_intervals_wf(v0) { lemma_permuted_intervals_wf(v0, v1); } }
        let mut out: Vec<(u32, u32)> = Vec::with_capacity(v.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == v1,
                v1.len() == v0.len(),
                all_intervals_wf(v0) ==> all_intervals_wf(v1),
                out@.len() <= it.index(),
                all_intervals_wf(v0) ==> ranges_wf(out@),
        ))]
        for (lo, hi) in v {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost o0 = out@; }
            match out.last_mut() {
                // Overlapping or adjacent: `lo <= last.1 + 1`, written so as
                // not to overflow (`last.1 <= MAX`). Pieces on either side of
                // the surrogate block are never adjacent, so they stay apart.
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => out.push((lo, hi)),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if all_intervals_wf(v0) {
                    assert(interval_wf((lo, hi)));
                    if o0.len() > 0 && lo <= o0.last().1 + 1 {
                        assert(out@ == merge_last(o0, hi));
                    } else {
                        assert(out@ == o0.push((lo, hi)));
                    }
                    lemma_merge_step(o0, out@, lo, hi);
                }
            }
        }
        Self { ranges: out }
    }

    /// The intervals, sorted, disjoint and not adjacent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == self@,
    ))]
    pub(crate) fn ranges(&self) -> &[(u32, u32)] {
        &self.ranges
    }

    /// Whether the set is empty.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self@.len() == 0),
    ))]
    pub(crate) fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    /// Whether `cp` is in the set: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn contains(&self, cp: u32) -> bool {
        // The first interval whose end is >= cp is the only candidate.
        let i = self.ranges.partition_point(|&(_, hi)| hi < cp);
        self.ranges.get(i).is_some_and(|&(lo, _)| lo <= cp)
    }

    /// The union, by one merge of the two sorted lists.
    // Verus (P3b): no longer than the two together, and a set if both are
    // (the merge keeps what it makes a set whatever the order it takes the
    // intervals in, as `normalize`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() <= self@.len() + other@.len(),
            self.wf() && other.wf() ==> r.wf(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn union(&self, other: &Self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_interval_vec_len(&self.ranges);
            crate::trusted::axiom_interval_vec_len(&other.ranges);
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let mut v: Vec<(u32, u32)> = Vec::with_capacity(self.ranges.len() + other.ranges.len());
        // Verus (P3b): the two lists read by index, where they were read by
        // two `peekable` iterators, which vstd does not specify.
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self@.len(),
                j <= other@.len(),
                v@.len() <= i + j,
                self.wf() && other.wf() ==> ranges_wf(v@),
            decreases self@.len() + other@.len() - i - j,
        ))]
        loop {
            let next = match (self.ranges.get(i), other.ranges.get(j)) {
                (Some(x), Some(y)) => {
                    if x <= y {
                        i += 1;
                        x
                    } else {
                        j += 1;
                        y
                    }
                }
                (Some(x), None) => {
                    i += 1;
                    x
                }
                (None, Some(y)) => {
                    j += 1;
                    y
                }
                (None, None) => break,
            };
            let &(lo, hi) = next;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost o0 = v@; }
            match v.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => v.push((lo, hi)),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.wf() && other.wf() {
                    assert(interval_wf((lo, hi)));
                    if o0.len() > 0 && lo <= o0.last().1 + 1 {
                        assert(v@ == merge_last(o0, hi));
                    } else {
                        assert(v@ == o0.push((lo, hi)));
                    }
                    lemma_merge_step(o0, v@, lo, hi);
                }
            }
        }
        Self { ranges: v }
    }

    /// The intersection, by one walk over both lists.
    // Verus (P3b): no longer than the two together (each step drops an
    // interval of one), and a set if both are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() <= self@.len() + other@.len(),
            self.wf() && other.wf() ==> r.wf(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn intersection(&self, other: &Self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_interval_vec_len(&self.ranges);
            crate::trusted::axiom_interval_vec_len(&other.ranges);
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let mut v = Vec::new();
        let (mut i, mut j) = (0, 0);
        // Verus (P3b): the last piece ends before the next interval of one
        // list or the other begins, so that the next piece starts past it.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self@.len(),
                j <= other@.len(),
                v@.len() <= i + j,
                self.wf() && other.wf() ==> {
                    &&& ranges_wf(v@)
                    &&& v@.len() > 0 ==> {
                        ||| (i < self@.len() ==> v@.last().1 + 1 < self@[i as int].0)
                        ||| (j < other@.len() ==> v@.last().1 + 1 < other@[j as int].0)
                    }
                },
            decreases self@.len() + other@.len() - i - j,
        ))]
        while let (Some(&(alo, ahi)), Some(&(blo, bhi))) = (self.ranges.get(i), other.ranges.get(j))
        {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost (i0, j0, o0) = (i as int, j as int, v@); }
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.wf() && other.wf() {
                    assert(interval_wf(self@[i0]));
                    assert(interval_wf(other@[j0]));
                    if i0 + 1 < self@.len() {
                        assert(self@[i0].1 + 1 < self@[i0 + 1].0);
                    }
                    if j0 + 1 < other@.len() {
                        assert(other@[j0].1 + 1 < other@[j0 + 1].0);
                    }
                }
            }
            let (lo, hi) = (alo.max(blo), ahi.min(bhi));
            if lo <= hi {
                v.push((lo, hi));
                #[cfg(verus_keep_ghost)]
                proof! { lemma_pushed(o0, (lo, hi)); }
            }
            // Drop the interval that ends first; the other may overlap the
            // next one of its partner.
            if ahi < bhi {
                i += 1;
            } else {
                j += 1;
            }
        }
        // Pieces of disjoint, non-adjacent inputs are disjoint and
        // non-adjacent themselves, so `v` is already a set.
        Self { ranges: v }
    }

    /// The complement within the scalar values: the gaps between the
    /// intervals within 0..=[`MAX`], with the surrogates taken out.
    // Verus (P3b): at most two intervals more than twice the set's, and for
    // a set, a set at most two intervals longer: its gaps, one more than its
    // intervals, of which at most one meets the surrogate block and is cut
    // in two (`split`, a ghost).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() <= 2 * self@.len() + 2,
            self.wf() ==> r.wf() && r@.len() <= self@.len() + 2,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn complement(&self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_interval_vec_len(&self.ranges);
            use_type_invariant(self);
        }
        // Verus (P3b): the type written out, for the loop invariant.
        let mut v: Vec<(u32, u32)> = Vec::with_capacity(self.ranges.len() + 2);
        let mut next = 0u32; // the smallest code point not yet covered
        let mut done = false;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost mut split: bool = false; }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == self@.len(),
                v@.len() <= 2 * it.index(),
                self.wf() ==> ranges_wf(v@),
                self.wf() ==> v@.len() <= it.index() + if split { 1int } else { 0int },
            invariant_except_break
                !done,
                next <= MAX,
                it.index() == 0 ==> next == 0,
                it.index() > 0 ==> next == self@[it.index() - 1].1 + 1,
                self.wf() ==> (v@.len() > 0 ==> v@.last().1 + 1 < next),
                self.wf() ==> (split ==> next > SURROGATE_LAST),
            ensures
                v@.len() <= 2 * self@.len(),
                self.wf() ==> ranges_wf(v@),
                self.wf() ==> v@.len() <= self@.len() + if split { 1int } else { 0int },
                !done ==> next <= MAX,
                !done && self.wf() ==> (v@.len() > 0 ==> v@.last().1 + 1 < next),
                !done && self.wf() ==> (split ==> next > SURROGATE_LAST),
        ))]
        for &(lo, hi) in &self.ranges {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((lo, hi) == self@[it.index()]);
                if self.wf() {
                    assert(interval_wf(self@[it.index()]));
                    if it.index() > 0 {
                        assert(self@[it.index() - 1].1 + 1 < self@[it.index()].0);
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost s0 = v@; }
            if lo > next {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if next <= SURROGATE_LAST && lo - 1 >= SURROGATE_FIRST {
                        split = true;
                    }
                }
                push_clipped(&mut v, next, lo - 1);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if v@.len() == s0.len() {
                    assert(v@ =~= v@.subrange(0, s0.len() as int));
                } else {
                    assert(self.wf() ==> interval_wf(v@[v@.len() - 1]));
                }
            }
            if hi >= MAX {
                done = true;
                break;
            }
            next = hi + 1;
        }
        if !done {
            push_clipped(&mut v, next, MAX);
        }
        // Gaps in order, each clipped into pieces in order: sorted, and
        // separated by the set's intervals or by the surrogate block.
        Self { ranges: v }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn set(r: &[(u32, u32)]) -> CodePointSet {
        CodePointSet::from_ranges(r)
    }

    /// The scalar values below and above the surrogates.
    const ALL: &[(u32, u32)] = &[(0, 0xD7FF), (0xE000, MAX)];

    /// The invariant every set must keep.
    fn check(s: &CodePointSet) {
        for w in s.ranges().windows(2) {
            assert!(w[0].1.saturating_add(1) < w[1].0, "{s:?}");
        }
        for &(lo, hi) in s.ranges() {
            assert!(lo <= hi && hi <= MAX, "{s:?}");
            assert!(hi < SURROGATE_FIRST || lo > SURROGATE_LAST, "{s:?}");
        }
    }

    #[test]
    fn normalize_sorts_merges_and_drops() {
        let s = set(&[(10, 20), (0, 5), (6, 9), (30, 40), (35, 50), (7, 7), (9, 3)]);
        assert_eq!(s.ranges(), &[(0, 20), (30, 50)]);
        check(&s);
        let s = set(&[(0x10_FFF0, 0x20_0000), (0x11_0000, 0x11_0001)]);
        assert_eq!(s.ranges(), &[(0x10_FFF0, MAX)]);
        assert!(set(&[]).is_empty());
    }

    /// Construction clips the surrogate block, whatever overlaps it.
    #[test]
    fn surrogates_are_never_members() {
        assert!(set(&[(0xD800, 0xD800)]).is_empty());
        assert!(set(&[(0xDFFF, 0xDFFF)]).is_empty());
        assert!(set(&[(0xD800, 0xDFFF)]).is_empty());
        assert!(set(&[(0xDA00, 0xDB00), (0xDC00, 0xDC00)]).is_empty());
        assert_eq!(set(&[(0xD7FF, 0xD800)]).ranges(), &[(0xD7FF, 0xD7FF)]);
        assert_eq!(set(&[(0xDFFF, 0xE000)]).ranges(), &[(0xE000, 0xE000)]);
        assert_eq!(
            set(&[(0xD000, 0xF000)]).ranges(),
            &[(0xD000, 0xD7FF), (0xE000, 0xF000)]
        );
        assert_eq!(set(&[(0, MAX)]).ranges(), ALL);
        assert_eq!(set(&[(0, MAX)]), CodePointSet::all());
        // The two pieces either side of the block never merge.
        assert_eq!(
            set(&[(0xD7FF, 0xD7FF), (0xE000, 0xE000)]).ranges(),
            &[(0xD7FF, 0xD7FF), (0xE000, 0xE000)]
        );
        for cp in [0xD800, 0xDBFF, 0xDC00, 0xDFFF] {
            assert!(!CodePointSet::all().contains(cp), "{cp:#X}");
        }
        check(&CodePointSet::all());
    }

    #[test]
    fn contains() {
        let s = set(&[(10, 20), (30, 30), (MAX, MAX)]);
        for (cp, want) in [
            (0, false),
            (9, false),
            (10, true),
            (15, true),
            (20, true),
            (21, false),
            (30, true),
            (31, false),
            (MAX - 1, false),
            (MAX, true),
        ] {
            assert_eq!(s.contains(cp), want, "{cp}");
        }
        assert!(!CodePointSet::new().contains(0));
    }

    #[test]
    fn union() {
        let a = set(&[(0, 5), (20, 30), (50, 60)]);
        let b = set(&[(6, 10), (25, 40), (70, 70)]);
        let u = a.union(&b);
        assert_eq!(u.ranges(), &[(0, 10), (20, 40), (50, 60), (70, 70)]);
        check(&u);
        assert_eq!(a.union(&CodePointSet::new()), a);
        assert_eq!(CodePointSet::new().union(&a), a);
        assert_eq!(a.union(&CodePointSet::all()), CodePointSet::all());
        let lo = set(&[(0, 0xD7FF)]);
        let hi = set(&[(0xE000, MAX)]);
        assert_eq!(lo.union(&hi), CodePointSet::all());
        check(&lo.union(&hi));
    }

    #[test]
    fn intersection() {
        let a = set(&[(0, 5), (20, 30), (50, 60)]);
        let b = set(&[(3, 22), (28, 55), (60, 100)]);
        let i = a.intersection(&b);
        assert_eq!(
            i.ranges(),
            &[(3, 5), (20, 22), (28, 30), (50, 55), (60, 60)]
        );
        check(&i);
        assert!(a.intersection(&CodePointSet::new()).is_empty());
        assert_eq!(a.intersection(&CodePointSet::all()), a);
        assert!(a.intersection(&a.complement()).is_empty());
    }

    #[test]
    fn complement() {
        assert_eq!(CodePointSet::new().complement(), CodePointSet::all());
        assert!(CodePointSet::all().complement().is_empty());
        let s = set(&[(0, 9), (20, 29), (MAX, MAX)]);
        assert_eq!(
            s.complement().ranges(),
            &[(10, 19), (30, 0xD7FF), (0xE000, MAX - 1)]
        );
        let s = set(&[(5, 5)]);
        assert_eq!(
            s.complement().ranges(),
            &[(0, 4), (6, 0xD7FF), (0xE000, MAX)]
        );
        assert_eq!(s.complement().complement(), s);
        check(&s.complement());
        // `[^a]`: the intervals skip the block.
        let s = set(&[(0x61, 0x61)]);
        assert_eq!(
            s.complement().ranges(),
            &[(0, 0x60), (0x62, 0xD7FF), (0xE000, MAX)]
        );
        // A gap that ends or starts at the block.
        let s = set(&[(0xE000, MAX)]);
        assert_eq!(s.complement().ranges(), &[(0, 0xD7FF)]);
        let s = set(&[(0, 0xD7FF)]);
        assert_eq!(s.complement().ranges(), &[(0xE000, MAX)]);
        let s = set(&[(0xD000, 0xD7FF), (0xE000, 0xE0FF)]);
        assert_eq!(s.complement().ranges(), &[(0, 0xCFFF), (0xE100, MAX)]);
        check(&s.complement());
    }

    /// The operations agree with a bitmap over a small universe, on sets
    /// drawn from a fixed pseudo-random sequence; and over a window around
    /// the surrogate block, where every set must leave the block empty.
    #[test]
    fn agrees_with_a_bitmap() {
        const N: u32 = 64;
        let mut seed = 0x9E37_79B9_7F4A_7C15_u64;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for base in [0, SURROGATE_FIRST - N / 2, SURROGATE_LAST - N / 2] {
            let window = set(&[(base, base + N - 1)]);
            let scalar = |cp: u32| !(SURROGATE_FIRST..=SURROGATE_LAST).contains(&cp);
            for _ in 0..500 {
                let mut make = || {
                    let mut r = vec![];
                    for _ in 0..(next() % 6) {
                        let lo = base + (next() % u64::from(N)) as u32;
                        let len = (next() % 8) as u32;
                        r.push((lo, (lo + len).min(base + N - 1)));
                    }
                    (set(&r), r)
                };
                let ((a, ra), (b, rb)) = (make(), make());
                let (u, i) = (a.union(&b), a.intersection(&b));
                // The complement within the window: the full complement
                // cut to it.
                let c = a.complement().intersection(&window);
                for s in [&a, &b, &u, &i, &c] {
                    check(s);
                }
                let in_raw =
                    |r: &[(u32, u32)], cp: u32| r.iter().any(|&(lo, hi)| lo <= cp && cp <= hi);
                for cp in base..base + N {
                    let (ia, ib) = (a.contains(cp), b.contains(cp));
                    assert_eq!(ia, in_raw(&ra, cp) && scalar(cp));
                    assert_eq!(ib, in_raw(&rb, cp) && scalar(cp));
                    assert_eq!(u.contains(cp), ia || ib);
                    assert_eq!(i.contains(cp), ia && ib);
                    assert_eq!(c.contains(cp), !ia && scalar(cp));
                }
            }
        }
    }

    #[test]
    fn fixed_sets_are_sets() {
        for r in [DIGIT, WORD, WORD_IGNORE_CASE, SPACE, LINE_TERMINATOR] {
            assert_eq!(set(r).ranges(), r, "a fixed set must be normalized already");
        }
        // \s: 4 + 17 Zs + 4 line terminators = 25 code points, with TAB, VT
        // and FF among WhiteSpace and LF and CR among the line terminators.
        let n: u32 = SPACE.iter().map(|&(lo, hi)| hi - lo + 1).sum();
        assert_eq!(n, 25);
        assert_eq!(WORD.iter().map(|&(lo, hi)| hi - lo + 1).sum::<u32>(), 63);
    }
}
