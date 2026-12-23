//! Verus only (the proof track, `docs/VERIFICATION.md`): what the proof
//! takes on trust about `core` and `alloc`, compiled only when the verifier
//! sets `verus_keep_ghost`, never by plain rustc.
//!
//! Each item states a property of the standard library that this release
//! of Verus's `vstd` does not specify, and is trusted, not proven. They are
//! the trust list's "assumed specifications" (`docs/VERIFICATION.md`, "What
//! it trusts"); everything else the proof uses is either proven or one of
//! the few functions taken by their contracts, marked TRUSTED where they
//! are. Each says no more than the function's documentation does, and most
//! say only that it returns: a call to a function Verus does not know is
//! an error, so even a function whose result the proof does not need is
//! named here, with no postcondition.

use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

/// A `&str` holds at most `isize::MAX` code points: no allocation, and so
/// no `str`, exceeds `isize::MAX` bytes (the `Layout` rules of `core`), and
/// a code point takes at least one byte of UTF-8. vstd models a `str` as
/// its code points with no bound on their number. The matchers' counters
/// of code points and boundaries rest on it.
#[verifier::external_body]
pub(crate) proof fn axiom_str_len(s: &str)
    ensures
        s@.len() <= isize::MAX,
{
}

/// A `&str` holds at most `isize::MAX` bytes, for the same reason (P3):
/// the parser's byte offsets rest on it.
#[verifier::external_body]
pub(crate) proof fn axiom_str_bytes(s: &str)
    ensures
        s.spec_bytes().len() <= isize::MAX,
{
}

/// What `<[T]>::binary_search_by` asks of the slice (P4): it is sorted
/// as the comparator orders it, the elements the comparator can only call
/// `Less` first (those before `a`), then those it can only call `Equal`
/// (from `a` to before `b`), then those it can only call `Greater`.
pub open spec fn searched_at<'a, T: 'a, F: FnMut(&'a T) -> core::cmp::Ordering>(
    s: Seq<T>,
    f: F,
    a: int,
    b: int,
) -> bool {
    &&& 0 <= a <= b <= s.len()
    &&& forall|i: int|
        0 <= i < a ==> !call_ensures(f, (&#[trigger] s[i],), core::cmp::Ordering::Equal)
            && !call_ensures(f, (&s[i],), core::cmp::Ordering::Greater)
    &&& forall|i: int|
        a <= i < b ==> !call_ensures(f, (&#[trigger] s[i],), core::cmp::Ordering::Less)
            && !call_ensures(f, (&s[i],), core::cmp::Ordering::Greater)
    &&& forall|i: int|
        b <= i < s.len() ==> !call_ensures(f, (&#[trigger] s[i],), core::cmp::Ordering::Less)
            && !call_ensures(f, (&s[i],), core::cmp::Ordering::Equal)
}

/// `<[T]>::binary_search_by` returns, without a panic, for a comparator
/// that does (`nfa::set_contains`). (P4) Its result, as its documentation
/// gives it for a slice sorted as the comparator orders it
/// ([`searched_at`]): `Ok` of an element the comparator calls `Equal` if
/// there is one, else `Err` of where one would be inserted. Of a slice
/// that is not so sorted, nothing.
pub assume_specification<'a, T, F: FnMut(&'a T) -> core::cmp::Ordering> [<[T]>::binary_search_by::<F>] (
    s: &'a [T],
    f: F,
) -> (r: Result<usize, usize>)
    requires
        forall|x: &'a T| call_requires(f, (x,)),
    ensures
        forall|a: int, b: int| #[trigger] searched_at(s@, f, a, b) ==> match r {
            Ok(i) => a <= i < b,
            Err(i) => a == b && i == a,
        },
;

/// `Option::is_none_or`: true for `None`, else `f` of the value.
pub assume_specification<T> [Option::<T>::is_none_or] (
    o: Option<T>,
    f: impl FnOnce(T) -> bool,
) -> (r: bool)
    requires
        o is Some ==> call_requires(f, (o->Some_0,)),
    ensures
        o is None ==> r,
        o is Some ==> call_ensures(f, (o->Some_0,), r),
;

/// `Option::is_some_and`: false for `None`, else `f` of the value.
pub assume_specification<T> [Option::<T>::is_some_and] (
    o: Option<T>,
    f: impl FnOnce(T) -> bool,
) -> (r: bool)
    requires
        o is Some ==> call_requires(f, (o->Some_0,)),
    ensures
        o is None ==> !r,
        o is Some ==> call_ensures(f, (o->Some_0,), r),
;

/// `Option<&T>::copied`: the value copied, or `None`.
pub assume_specification<'a, T: Copy> [Option::<&'a T>::copied] (o: Option<&'a T>) -> (r: Option<T>)
    ensures
        o is None ==> r is None,
        o is Some ==> r == Some(*o.unwrap()),
;

/// What `<[T]>::partition_point` asks of the slice (P4): it is
/// partitioned by the predicate at `k`, the elements of which the
/// predicate can only say true first (those before `k`), then those of
/// which it can only say false.
pub open spec fn partitioned_at<T, P: FnMut(&T) -> bool>(s: Seq<T>, pred: P, k: int) -> bool {
    &&& 0 <= k <= s.len()
    &&& forall|i: int| 0 <= i < k ==> !call_ensures(pred, (&#[trigger] s[i],), false)
    &&& forall|i: int| k <= i < s.len() ==> !call_ensures(pred, (&#[trigger] s[i],), true)
}

/// `<[T]>::partition_point` returns, without a panic, for a predicate
/// that does (`dfa::Alphabet::class`), an index of the slice or its length
/// (P3b: the backreference product inserts at it; it said nothing of the
/// result before). (P4) Its result, as its documentation gives it for a
/// slice partitioned by the predicate ([`partitioned_at`]): the index of
/// the first element of the second part. Of a slice that is not
/// partitioned, nothing more.
pub assume_specification<T, P: FnMut(&T) -> bool> [<[T]>::partition_point::<P>] (
    s: &[T],
    pred: P,
) -> (r: usize)
    requires
        forall|x: &T| call_requires(pred, (x,)),
    ensures
        r <= s@.len(),
        forall|k: int| #[trigger] partitioned_at(s@, pred, k) ==> r == k,
;

/// `Vec::try_reserve_exact`: the contents are unchanged (it only reserves).
pub assume_specification<T, A: core::alloc::Allocator> [alloc::vec::Vec::<T, A>::try_reserve_exact] (
    v: &mut alloc::vec::Vec<T, A>,
    additional: usize,
) -> (r: Result<(), alloc::collections::TryReserveError>)
    ensures
        final(v)@ == old(v)@,
;

/// `Layout` and `LayoutError`, as opaque types (`look::with_rows`).
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLayout(core::alloc::Layout);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLayoutError(core::alloc::LayoutError);

/// `Layout::array` returns, without a panic (`look::with_rows`, the layout
/// reported when an allocation fails).
pub assume_specification<T> [core::alloc::Layout::array::<T>] (n: usize) -> Result<core::alloc::Layout, core::alloc::LayoutError>;

/// `Layout::new` returns, without a panic.
pub assume_specification<T> [core::alloc::Layout::new::<T>] () -> core::alloc::Layout;

/// `handle_alloc_error` does not return: it aborts (or calls the
/// allocation error hook, which may not return either).
pub assume_specification [alloc::alloc::handle_alloc_error] (layout: core::alloc::Layout) -> !
    ensures
        false,
;

/// `Result::unwrap_or`: the value, or `default`.
pub assume_specification<T, E> [Result::<T, E>::unwrap_or] (r: Result<T, E>, default: T) -> (t: T)
    ensures
        r is Ok ==> t == r->Ok_0,
        r is Err ==> t == default,
;

/// `Chars::count` returns, without a panic (`look::Looks::run_in`, n);
/// nothing is proven of its result.
pub assume_specification<'a> [<core::str::Chars<'a> as core::iter::Iterator>::count] (it: core::str::Chars<'a>) -> usize;

/// `Result::or_else`: the value, or `op` of the error.
pub assume_specification<T, E, F, O: FnOnce(E) -> Result<T, F>> [Result::<T, E>::or_else::<F, O>] (
    r: Result<T, E>,
    op: O,
) -> (o: Result<T, F>)
    requires
        r is Err ==> call_requires(op, (r->Err_0,)),
    ensures
        r is Ok ==> o == Ok::<T, F>(r->Ok_0),
        r is Err ==> call_ensures(op, (r->Err_0,), o),
;

// L0 (`literal.rs`): `str`'s searches, each taken to return without a panic.

/// `Pattern`, as a trait of `core`, declared (no specification).
#[verifier::external_trait_specification]
pub trait ExPattern: Sized {
    type ExternalTraitSpecificationFor: core::str::pattern::Pattern;
}

/// `Searcher` and `ReverseSearcher`, the same (`str::ends_with`'s bound).
#[verifier::external_trait_specification]
pub unsafe trait ExSearcher<'a> {
    type ExternalTraitSpecificationFor: core::str::pattern::Searcher<'a>;
}

#[verifier::external_trait_specification]
pub unsafe trait ExReverseSearcher<'a>: core::str::pattern::Searcher<'a> {
    type ExternalTraitSpecificationFor: core::str::pattern::ReverseSearcher<'a>;
}

/// `str::find`: the index of a match is within the string, so at most
/// `isize::MAX` (`Literal::is_match`, the gap's `i + first.len()`).
pub assume_specification<P: core::str::pattern::Pattern> [str::find::<P>] (s: &str, p: P) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= isize::MAX,
;

/// `str::contains`, `str::starts_with`, `str::ends_with`.
pub assume_specification<P: core::str::pattern::Pattern> [str::contains::<P>] (s: &str, p: P) -> bool;

pub assume_specification<P: core::str::pattern::Pattern> [str::starts_with::<P>] (s: &str, p: P) -> bool;

pub assume_specification<P: core::str::pattern::Pattern> [str::ends_with::<P>] (s: &str, p: P) -> bool
    where
        for<'a> P::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>,
;

/// `str::get`: what `SliceIndex::get` of the index gives, as vstd's
/// `<[T]>::get` is specified (P3; it said nothing of the result before):
/// for a range of bytes, the slice exactly when its ends are within the
/// string and on character boundaries, holding those bytes.
pub assume_specification<I: core::slice::SliceIndex<str>> [str::get::<I>] (s: &str, i: I) -> (r: Option<&<I as core::slice::SliceIndex<str>>::Output>)
    ensures
        call_ensures(<I as core::slice::SliceIndex<str>>::get, (i, s), r),
;

/// `String::len`: a length in bytes, at most `isize::MAX` (no allocation
/// is longer).
pub assume_specification [alloc::string::String::len] (s: &alloc::string::String) -> (r: usize)
    ensures
        r <= isize::MAX,
;

/// `CharIndices`, as an opaque type, and `str::char_indices`.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCharIndices<'a>(core::str::CharIndices<'a>);

pub assume_specification [str::char_indices] (s: &str) -> core::str::CharIndices<'_>;

/// `Rev::nth`: some `Option`.
pub assume_specification<I: core::iter::DoubleEndedIterator> [<core::iter::Rev<I> as core::iter::Iterator>::nth] (
    it: &mut core::iter::Rev<I>,
    n: usize,
) -> Option<<I as core::iter::Iterator>::Item>;

/// `Result::is_ok_and`: false for an error, else `f` of the value
/// (`Nfa::check`).
pub assume_specification<T, E> [Result::<T, E>::is_ok_and] (
    r: Result<T, E>,
    f: impl FnOnce(T) -> bool,
) -> (b: bool)
    requires
        r is Ok ==> call_requires(f, (r->Ok_0,)),
    ensures
        r is Err ==> !b,
        r is Ok ==> call_ensures(f, (r->Ok_0,), b),
;

// P3: the parser (`parse.rs`) and what it calls.

/// `Option::filter`: the value if `predicate` holds of it, else `None`
/// (`Parser::node`).
pub assume_specification<T, P: FnOnce(&T) -> bool> [Option::<T>::filter::<P>] (
    o: Option<T>,
    predicate: P,
) -> (r: Option<T>)
    requires
        o is Some ==> call_requires(predicate, (&o->Some_0,)),
    ensures
        r is Some ==> r == o && call_ensures(predicate, (&o->Some_0,), true),
        r is None ==> o is None || call_ensures(predicate, (&o->Some_0,), false),
;

/// `Option::map_or`: `default` for `None`, else `f` of the value.
pub assume_specification<T, U, F: FnOnce(T) -> U> [Option::<T>::map_or::<U, F>] (
    o: Option<T>,
    default: U,
    f: F,
) -> (r: U)
    requires
        o is Some ==> call_requires(f, (o->Some_0,)),
    ensures
        o is None ==> r == default,
        o is Some ==> call_ensures(f, (o->Some_0,), r),
;

/// `Option::get_or_insert_with` returns, without a panic, calling `f` only
/// for `None` (the group names' Unicode tables, decoded once).
pub assume_specification<T, F: FnOnce() -> T> [Option::<T>::get_or_insert_with::<F>] (
    o: &mut Option<T>,
    f: F,
) -> &mut T
    requires
        *old(o) is None ==> call_requires(f, ()),
;

/// `bool::then_some`: `Some(t)` if true, else `None`.
pub assume_specification<T> [bool::then_some::<T>] (b: bool, t: T) -> (r: Option<T>)
    ensures
        b ==> r == Some(t),
        !b ==> r is None,
;

/// `Ordering::then`: `self` unless it is `Equal`, then `other`.
pub assume_specification [core::cmp::Ordering::then] (
    a: core::cmp::Ordering,
    b: core::cmp::Ordering,
) -> (r: core::cmp::Ordering)
    ensures
        a == core::cmp::Ordering::Equal ==> r == b,
        a != core::cmp::Ordering::Equal ==> r == a,
;

/// `Ordering::then_with`: `self` unless it is `Equal`, then `f`'s.
pub assume_specification<F: FnOnce() -> core::cmp::Ordering> [core::cmp::Ordering::then_with::<F>] (
    a: core::cmp::Ordering,
    f: F,
) -> (r: core::cmp::Ordering)
    requires
        a == core::cmp::Ordering::Equal ==> call_requires(f, ()),
    ensures
        a == core::cmp::Ordering::Equal ==> call_ensures(f, (), r),
        a != core::cmp::Ordering::Equal ==> r == a,
;

/// `char::to_digit`: a digit below `radix`, for a radix of 2 to 36 (it
/// panics on any other).
pub assume_specification [char::to_digit] (c: char, radix: u32) -> (r: Option<u32>)
    requires
        2 <= radix <= 36,
    ensures
        r matches Some(d) ==> d < radix,
;

/// `char::from_u32` returns, without a panic.
pub assume_specification [char::from_u32] (i: u32) -> Option<char>;

/// `char::is_ascii_alphabetic`, `char::is_ascii_digit`,
/// `char::is_ascii_alphanumeric`, `u8::is_ascii`,
/// `u8::is_ascii_alphabetic` return, without a panic.
pub assume_specification [char::is_ascii_alphabetic] (c: &char) -> bool;

pub assume_specification [char::is_ascii_digit] (c: &char) -> bool;

pub assume_specification [char::is_ascii_alphanumeric] (c: &char) -> bool;

pub assume_specification [u8::is_ascii] (b: &u8) -> bool;

pub assume_specification [u8::is_ascii_alphabetic] (b: &u8) -> bool;

/// `u8::is_ascii_digit`: whether it is `0` to `9`.
pub assume_specification [u8::is_ascii_digit] (b: &u8) -> (r: bool)
    ensures
        r == (0x30 <= *b <= 0x39),
;

/// `str::trim_start_matches` returns, without a panic.
pub assume_specification<'a, P: core::str::pattern::Pattern> [str::trim_start_matches::<P>] (
    s: &'a str,
    p: P,
) -> &'a str;

/// `Utf8Error`, as an opaque type, and `core::str::from_utf8`, which
/// returns, without a panic.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtf8Error(core::str::Utf8Error);

pub assume_specification [core::str::from_utf8] (v: &[u8]) -> Result<&str, core::str::Utf8Error>;

/// `<[T]>::sort_by` returns, without a panic, for a comparator that does.
pub assume_specification<T, F: FnMut(&T, &T) -> core::cmp::Ordering> [<[T]>::sort_by::<F>] (
    s: &mut [T],
    compare: F,
)
    requires
        forall|a: &T, b: &T| call_requires(compare, (a, b)),
;

/// `<[T]>::contains` returns, without a panic.
pub assume_specification<T: PartialEq> [<[T]>::contains] (s: &[T], x: &T) -> bool;

/// `core::mem::take`: the value, `dest` left with its default.
pub assume_specification<T: Default> [core::mem::take::<T>] (dest: &mut T) -> (r: T)
    ensures
        r == *old(dest),
        call_ensures(T::default, (), *final(dest)),
;

/// `Bytes`, as an opaque type, and `str::bytes`, which returns.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBytes<'a>(core::str::Bytes<'a>);

pub assume_specification [str::bytes] (s: &str) -> core::str::Bytes<'_>;

// P3b: the rest of construction, a section for what several modules
// call, then one per module, so that a module's proof is read with what
// it trusts.

/// `<[T]>::sort_unstable` returns, without a panic, the slice's length
/// unchanged (it permutes the elements), and the same elements, as a
/// multiset (a permutation; P3b, the sets: `CodePointSet`'s `normalize`).
pub assume_specification<T: Ord> [<[T]>::sort_unstable] (s: &mut [T])
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
;

/// Whether `x` is equal, as `PartialEq` has it, to an element of `s`.
pub open spec fn has_equal<T: PartialEq>(s: Seq<T>, x: T) -> bool {
    exists|j: int| 0 <= j < s.len() && vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &#[trigger] s[j])
}

/// `Vec::dedup` returns, without a panic, no longer than it was (it removes
/// elements). (P4): it "removes consecutive repeated elements in the
/// vector according to the `PartialEq` trait implementation", so every
/// element it leaves is one the vector held, and, where `PartialEq` is an
/// equivalence as vstd specifies it, every element the vector held is
/// equal to one it leaves: the first of its run (the subset
/// construction's kinds of neighbours and the instructions a state moves
/// to, `dfa::subsets`).
pub assume_specification<T: PartialEq, A: core::alloc::Allocator> [alloc::vec::Vec::<T, A>::dedup] (v: &mut alloc::vec::Vec<T, A>)
    ensures
        final(v)@.len() <= old(v)@.len(),
        forall|j: int| 0 <= j < final(v)@.len() ==> old(v)@.contains(#[trigger] final(v)@[j]),
        vstd::laws_eq::obeys_eq::<T>() ==> forall|i: int|
            0 <= i < old(v)@.len() ==> has_equal(final(v)@, #[trigger] old(v)@[i]),
;

/// `<[T]>::to_vec`: a new vector of the slice's length, its elements
/// cloned.
pub assume_specification<T: Clone> [<[T]>::to_vec] (s: &[T]) -> (r: alloc::vec::Vec<T>)
    ensures
        r@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> cloned::<T>(s@[i], #[trigger] r@[i]),
;

/// `Vec::shrink_to_fit`: the contents unchanged (it only shrinks the
/// capacity).
pub assume_specification<T, A: core::alloc::Allocator> [alloc::vec::Vec::<T, A>::shrink_to_fit] (v: &mut alloc::vec::Vec<T, A>)
    ensures
        final(v)@ == old(v)@,
;

/// `<[T]>::split_last`: the last element and the ones before it, or `None`
/// for an empty slice (the NFA's alternations, the product's lists).
pub assume_specification<T> [<[T]>::split_last] (s: &[T]) -> (r: Option<(&T, &[T])>)
    ensures
        s@.len() == 0 ==> r is None,
        s@.len() > 0 ==> (r matches Some((last, init)) && *last == s@.last() && init@
            == s@.drop_last()),
;

/// A pair's clone is the pair of its elements' clones, as `core`'s `impl
/// Clone for (A, B)` makes it (P3b, the class check: lowering's intervals,
/// appended by `extend_from_slice`, which clones each). This vstd specifies
/// no tuple's `Clone`, and this Verus refuses a specification of one (a
/// built-in impl).
#[verifier::external_body]
pub(crate) proof fn axiom_pair_cloned<A: Clone, B: Clone>(p: (A, B), r: (A, B))
    requires
        cloned::<(A, B)>(p, r),
    ensures
        cloned::<A>(p.0, r.0),
        cloned::<B>(p.1, r.1),
{
}

/// `mem::drop` returns, without a panic (its body is empty: the value is
/// dropped as it goes out of scope; P3b, the class check: the languages
/// freed before the spine is built).
pub assume_specification<T> [core::mem::drop::<T>] (x: T);

/// `mem::replace`: the new value stored, the old one returned (look's
/// marking of an instruction seen, the product's frames).
pub assume_specification<T> [core::mem::replace::<T>] (dest: &mut T, src: T) -> (r: T)
    ensures
        *final(dest) == src,
        r == *old(dest),
;

/// `btree_map::Entry`, an entry of a `BTreeMap`, vacant or occupied;
/// `VacantEntry` and `OccupiedEntry` as opaque types.
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::external_type_specification]
pub struct ExBTreeEntry<'a, K, V, A>(alloc::collections::btree_map::Entry<'a, K, V, A>)
    where
        K: 'a,
        V: 'a,
        A: core::alloc::Allocator + core::clone::Clone;

#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBTreeVacantEntry<'a, K, V, A>(alloc::collections::btree_map::VacantEntry<'a, K, V, A>)
    where
        A: core::alloc::Allocator + core::clone::Clone;

#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBTreeOccupiedEntry<'a, K, V, A>(alloc::collections::btree_map::OccupiedEntry<'a, K, V, A>)
    where
        A: core::alloc::Allocator + core::clone::Clone;

/// What the proof says of an entry: the key it was made for, the map as it
/// was then, and the map as it is when the entry's borrow ends.
pub uninterp spec fn entry_key<'a, K, V, A: core::alloc::Allocator + Clone>(
    e: alloc::collections::btree_map::Entry<'a, K, V, A>,
) -> K;

pub uninterp spec fn entry_map<'a, K, V, A: core::alloc::Allocator + Clone>(
    e: alloc::collections::btree_map::Entry<'a, K, V, A>,
) -> Map<K, V>;

#[verifier::prophetic]
pub uninterp spec fn entry_final<'a, K, V, A: core::alloc::Allocator + Clone>(
    e: alloc::collections::btree_map::Entry<'a, K, V, A>,
) -> Map<K, V>;

/// `BTreeMap::entry`: the entry of `k` in the map (the NFA's sets, the
/// DFA's minimisation, the product's contexts).
pub assume_specification<'a, K: Ord, V, A: core::alloc::Allocator + Clone> [alloc::collections::BTreeMap::<K, V, A>::entry] (
    m: &'a mut alloc::collections::BTreeMap<K, V, A>,
    k: K,
) -> (e: alloc::collections::btree_map::Entry<'a, K, V, A>)
    ensures
        entry_key(e) == k,
        entry_map(e) == old(m)@,
        entry_final(e) == final(m)@,
;

// P3b, lowering (`ir.rs`).

/// `Option::transpose`: `None` is `Ok(None)`, `Some(Ok(x))` is
/// `Ok(Some(x))`, `Some(Err(e))` is `Err(e)`.
pub assume_specification<T, E> [Option::<Result<T, E>>::transpose] (o: Option<Result<T, E>>) -> (r: Result<Option<T>, E>)
    ensures
        o is None ==> r == Ok::<Option<T>, E>(None),
        o matches Some(Ok(x)) ==> r == Ok::<Option<T>, E>(Some(x)),
        o matches Some(Err(e)) ==> r == Err::<Option<T>, E>(e),
;


// P3b, the backreference product (`backref.rs`).

/// `Map::fold` returns, without a panic, for a function that does on every
/// accumulator and item (the map's own function was required to at `map`).
pub assume_specification<B, I: Iterator, F: FnMut(I::Item) -> B, Acc, G: FnMut(Acc, B) -> Acc> [<core::iter::Map<I, F> as Iterator>::fold::<Acc, G>] (
    it: core::iter::Map<I, F>,
    init: Acc,
    g: G,
) -> Acc
    requires
        forall|a: Acc, b: B| call_requires(g, (a, b)),
;

/// `Vec::retain` returns, without a panic, for a predicate that does, the
/// vector no longer than it was (it removes elements).
pub assume_specification<T, A: core::alloc::Allocator, F: FnMut(&T) -> bool> [alloc::vec::Vec::<T, A>::retain::<F>] (
    v: &mut alloc::vec::Vec<T, A>,
    f: F,
)
    requires
        forall|x: &T| call_requires(f, (x,)),
    ensures
        final(v)@.len() <= old(v)@.len(),
;

/// `find_map` on a slice's iterator returns, without a panic, for a
/// function that does.
pub assume_specification<'a, T, B, F: FnMut(&'a T) -> Option<B>> [<core::slice::Iter<'a, T> as Iterator>::find_map::<B, F>] (
    it: &mut core::slice::Iter<'a, T>,
    f: F,
) -> Option<B>
    where
        core::slice::Iter<'a, T>: Sized,
    requires
        forall|x: &'a T| call_requires(f, (x,)),
;

/// `<[T]>::binary_search_by_key` returns, without a panic, for a key
/// function that does (and keys whose comparison does: `u32` here); nothing
/// is proven of its result.
pub assume_specification<'a, T, B: Ord, F: FnMut(&'a T) -> B> [<[T]>::binary_search_by_key::<B, F>] (
    s: &'a [T],
    b: &B,
    f: F,
) -> Result<usize, usize>
    requires
        forall|x: &'a T| call_requires(f, (x,)),
;

/// `<[T]>::binary_search` returns, without a panic (for elements whose
/// comparison does: `u32` here); nothing is proven of its result.
pub assume_specification<T: Ord> [<[T]>::binary_search] (s: &[T], x: &T) -> Result<usize, usize>;

/// A type whose values take at least one byte: implemented, here and in
/// `backref.rs`, only for types that plainly do (an integer, a vector's
/// three words, a pair or an enum that holds one).
pub trait AtLeastOneByte {

}

impl AtLeastOneByte for u32 {

}

impl AtLeastOneByte for usize {

}

impl<T> AtLeastOneByte for alloc::vec::Vec<T> {

}

impl<A: AtLeastOneByte, B> AtLeastOneByte for (A, B) {

}

/// A vector of values of at least one byte holds at most `isize::MAX` of
/// them: no allocation exceeds `isize::MAX` bytes (the `Layout` rules of
/// `core`, as `axiom_str_len`; `Vec`'s documentation, "Guarantees"). vstd
/// models a vector as a sequence with no bound on its length. The
/// product's sums of two lengths, and its charges of one more than a
/// length, rest on it.
#[verifier::external_body]
pub(crate) proof fn axiom_vec_len<T: AtLeastOneByte>(v: &alloc::vec::Vec<T>)
    ensures
        v@.len() <= isize::MAX,
{
}

/// The same of a slice: a slice's size in bytes is at most `isize::MAX`
/// (`core::slice::from_raw_parts`, "Safety": the total size `len *
/// size_of::<T>()` must be no larger than `isize::MAX`; every slice
/// meets it). The count of a set's case classes charges one more than a
/// slice's length.
#[verifier::external_body]
pub(crate) proof fn axiom_slice_len<T: AtLeastOneByte>(s: &[T])
    ensures
        s@.len() <= isize::MAX,
{
}

/// `fold` on a slice's iterator returns, without a panic, for a function
/// that does on every accumulator and element.
pub assume_specification<'a, T, B, F: FnMut(B, &'a T) -> B> [<core::slice::Iter<'a, T> as Iterator>::fold::<B, F>] (
    it: core::slice::Iter<'a, T>,
    init: B,
    f: F,
) -> B
    requires
        forall|a: B, x: &'a T| call_requires(f, (a, x)),
;

/// `Entry::or_default`: a reference to the key's value, the default
/// inserted first if the key had none; the map is otherwise as it was. As
/// vstd's `BTreeMap::insert`, it says so only of a key type whose order
/// obeys the laws.
pub assume_specification<'a, K: Ord, V: Default, A: core::alloc::Allocator + Clone> [alloc::collections::btree_map::Entry::<'a, K, V, A>::or_default] (
    e: alloc::collections::btree_map::Entry<'a, K, V, A>,
) -> (r: &'a mut V)
    ensures
        vstd::laws_cmp::obeys_cmp::<K>() ==> {
            &&& entry_map(e).contains_key(entry_key(e)) ==> *r == entry_map(e)[entry_key(e)]
            &&& !entry_map(e).contains_key(entry_key(e)) ==> call_ensures(V::default, (), *r)
            &&& entry_final(e) == entry_map(e).insert(entry_key(e), *final(r))
        },
;

/// A map's owning iterator, as an opaque type (`backref.rs` takes its two
/// functions by contract, where they are marked).
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(A)]
pub struct ExBTreeIntoIter<K, V, A: core::alloc::Allocator + Clone>(
    alloc::collections::btree_map::IntoIter<K, V, A>,
);


// P3b, the NFA's construction (`nfa.rs`).

/// `VacantEntry::insert` returns, without a panic (`nfa::own_sets`).
pub assume_specification<'a, K: core::cmp::Ord, V, A: core::alloc::Allocator + core::clone::Clone> [alloc::collections::btree_map::VacantEntry::<'a, K, V, A>::insert] (
    e: alloc::collections::btree_map::VacantEntry<'a, K, V, A>,
    value: V,
) -> &'a mut V;

// P3b, the DFA's construction and minimisation (`dfa.rs`).

/// `u32::from(bool)`: 1 for true, 0 for false.
pub assume_specification [<u32 as core::convert::From<bool>>::from] (b: bool) -> (r: u32)
    ensures
        r == if b { 1u32 } else { 0u32 },
;

/// A slice of intervals holds at most `isize::MAX / 8` of them: no slice
/// exceeds `isize::MAX` bytes (the safety contract of
/// `core::slice::from_raw_parts`, which every slice meets), and an
/// interval, two `u32`s that do not overlap, takes at least 8. vstd models
/// a slice as a sequence with no bound on its length. The alphabet's work,
/// which counts two bounds per interval, rests on it.
#[verifier::external_body]
pub(crate) proof fn axiom_intervals_len(s: &[(u32, u32)])
    ensures
        s@.len() <= isize::MAX / 8,
{
}

/// An NFA holds at most `isize::MAX` instructions: no allocation exceeds
/// `isize::MAX` bytes (the `Layout` rules of `core`), and an instruction
/// takes at least one byte. vstd models a `Vec` as a sequence with no
/// bound on its length. The closures' counts of instructions visited, two
/// per instruction at most, rest on it.
#[verifier::external_body]
pub(crate) proof fn axiom_insts_len(insts: &alloc::vec::Vec<crate::nfa::Inst>)
    ensures
        insts@.len() <= isize::MAX,
{
}

/// A `BTreeMap` keyed by slices `&[T]` is looked up by a `[T]` as by a
/// key: `&[T]` borrows as `[T]` by dereference, and `Ord` for `&A`
/// compares what the references point to (core's `impl Ord for &A`). vstd
/// states it for a key looked up by its own type only. The construction's
/// distinct sets rest on it.
#[verifier::external_body]
pub(crate) proof fn axiom_slice_key_ordering()
    ensures
        vstd::std_specs::btree::borrowed_key_ordering_matches::<&[(u32, u32)], [(u32, u32)]>(),
{
}

/// `Vec::capacity` returns, without a panic; nothing is proven of its
/// result (the alphabet's refinement sizes two vectors by a third's).
pub assume_specification<T, A: core::alloc::Allocator> [alloc::vec::Vec::<T, A>::capacity] (v: &alloc::vec::Vec<T, A>) -> usize;

/// `<[T]>::fill` returns, without a panic, the slice's length unchanged
/// (it overwrites the elements; the closures' stamps, when the epoch
/// wraps), and (P4) every element a clone of the value: its documentation,
/// "Fills `self` with elements by cloning `value`". `cloned` is vstd's
/// relation of a value to its clones, as its own specifications of
/// `Vec::resize` and `vec![x; n]` state them; for a `u32` it is equality.
/// That a closure starts with no instruction visited when the epoch wraps
/// (`dfa::Closer::fresh`), and so what the closures compute, rest on it.
pub assume_specification<T: Clone> [<[T]>::fill] (s: &mut [T], value: T)
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|i: int| 0 <= i < final(s)@.len() ==> cloned::<T>(value, #[trigger] final(s)@[i]),
;

/// `usize::div_ceil` returns, without a panic, for a divisor other than 0
/// (it panics on 0); nothing is proven of its result (the minimisation's
/// words of outputs, which are read by `get`).
pub assume_specification [usize::div_ceil] (a: usize, b: usize) -> usize
    requires
        b > 0,
;

/// `<[T]>::sort_by_key` returns, without a panic, for a key function that
/// does on each element of the slice (the only values it is given), the
/// slice's length unchanged and the same elements, as a multiset (a
/// permutation; P3b, the class check: its backreferences, sorted, are
/// nodes still).
pub assume_specification<T, K: Ord, F: FnMut(&T) -> K> [<[T]>::sort_by_key::<K, F>] (s: &mut [T], f: F)
    requires
        forall|i: int| 0 <= i < old(s)@.len() ==> call_requires(f, (&old(s)@[i],)),
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
;


// P3b, the analysis and the plan (`analysis.rs`, `literal.rs`, `look.rs`,
// `lib.rs`).

/// `Iterator::position` of a slice's iterator returns, without a panic,
/// when the predicate may be called on any element (`analysis::gap`);
/// nothing is proven of its result.
pub assume_specification<'a, T, P> [<core::slice::Iter<'a, T> as core::iter::Iterator>::position::<P>] (
    it: &mut core::slice::Iter<'a, T>,
    predicate: P,
) -> Option<usize>
    where
        core::slice::Iter<'a, T>: Sized,
        P: FnMut(&'a T) -> bool,
    requires
        forall|x: &'a T| call_requires(predicate, (x,)),
;

/// A `Vec<T>` borrowed as a slice `[T]` is ordered as the vector: `Vec`'s
/// `Ord` compares its elements as the slice's does, as `Borrow` requires
/// of the two (`analysis::fixed`, a map keyed by intervals, searched by a
/// slice of them).
#[verifier::external_body]
pub(crate) proof fn axiom_vec_slice_ordering_matches<T: Ord>()
    ensures
        vstd::std_specs::btree::borrowed_key_ordering_matches::<alloc::vec::Vec<T>, [T]>(),
{
}

// P3b, the sets and the Unicode decoding (`set.rs`, `unicode/`).

/// A vector of intervals, `(u32, u32)`, holds at most `isize::MAX / 8` of
/// them (`axiom_intervals_len` for a vector): a `Vec` never allocates more
/// than `isize::MAX` bytes (its documentation's guarantees), and an
/// interval takes eight. So two sets' lengths added, or one's plus two,
/// cannot overflow (`CodePointSet::union`, `CodePointSet::complement`).
#[verifier::external_body]
pub(crate) proof fn axiom_interval_vec_len(v: &alloc::vec::Vec<(u32, u32)>)
    ensures
        v@.len() <= isize::MAX / 8,
{
}

/// `CodePointSet`'s derived `Clone` gives a set of the same intervals: it
/// clones its one field, a vector of `(u32, u32)`, which copies each
/// (`unicode::case_closure`, which returns a copy of a set it does not
/// grow). This Verus gives a derived `Clone` no specification unless it is
/// a copy, nor vstd one to the `Clone` of a tuple.
pub assume_specification [<crate::set::CodePointSet as Clone>::clone] (
    s: &crate::set::CodePointSet,
) -> (r: crate::set::CodePointSet)
    ensures
        r@ == s@,
;

/// A slice of `u32` holds at most `isize::MAX / 4` of them: no slice spans
/// more than `isize::MAX` bytes (`core::slice::from_raw_parts`'s safety
/// conditions), and a `u32` takes four. So a fold table's entries counted
/// plus one cannot overflow a `u64` (`unicode::case_closure`).
#[verifier::external_body]
pub(crate) proof fn axiom_u32s_len(s: &[u32])
    ensures
        s@.len() <= isize::MAX / 4,
{
}

// P4, the DFA against its NFA (`lang.rs`, `dfa.rs`).

/// `u32::from(char)` is the character's code point, `c as u32`: core's
/// `impl From<char> for u32` ("Converts a `char` into a `u32`"). vstd
/// states the conversion through `FromSpec`, which it leaves unspecified
/// for this pair. The DFA's class of a code point, and so its verdict on a
/// string, rest on it (`dfa::Alphabet::class`); so does L3's step over a
/// code point (`pikevm::search`, `pikevm::pass_over`).
#[verifier::external_body]
pub(crate) proof fn axiom_char_code()
    ensures
        <u32 as vstd::std_specs::convert::FromSpec<char>>::obeys_from_spec(),
        forall|c: char|
            #[trigger] <u32 as vstd::std_specs::convert::FromSpec<char>>::from_spec(c) == c as u32,
{
}

/// `Vec<u32>`'s order obeys the laws vstd's model of a `BTreeMap` asks of
/// its keys' order (`vstd::laws_cmp::obeys_cmp`): `Ord for Vec<T>`
/// "implements ordering of vectors, lexicographically", a total order when
/// `T`'s is, and consistent with `PartialEq for Vec<T>`, the equality of
/// the elements in order, which vstd specifies. vstd states the laws for
/// the integers and for tuples of types that obey them, not for a `Vec`.
/// The subset construction's maps of states, keyed by a kind and a state's
/// instructions, rest on it (`dfa::Budget::intern`, `dfa::subsets`); what
/// is proven of a key found is stated of its elements, not of the vector.
#[verifier::external_body]
pub(crate) proof fn axiom_vec_u32_ord()
    ensures
        vstd::laws_cmp::obeys_cmp::<alloc::vec::Vec<u32>>(),
{
}

/// The order of slices of intervals, as a map's keys `&[(u32, u32)]`,
/// obeys the same laws: `Ord for [T]` "implements comparison of slices
/// lexicographically", a total order when `T`'s is, as that of a pair of
/// `u32`s is, and `Ord for &A` compares what the references point to. The
/// construction's distinct sets rest on it (`dfa::construct`).
#[verifier::external_body]
pub(crate) proof fn axiom_intervals_ord()
    ensures
        vstd::laws_cmp::obeys_cmp::<&[(u32, u32)]>(),
{
}

/// What a lookup by a slice finds in a map keyed by slices `&[(u32, u32)]`:
/// the key equal to the slice, which is the slice (a slice is its
/// elements, `vstd::slice::axiom_slice_ext_equal`). vstd states it for a
/// key looked up by its own type (`axiom_contains_deref_key`,
/// `axiom_maps_deref_key_to_value`) and leaves it unspecified otherwise;
/// `&[T]` borrows as `[T]` by dereference (core's `impl Borrow<T> for
/// &T`), so the lookup compares the same slices (`axiom_slice_key_ordering`
/// above). The construction's distinct sets rest on it (`dfa::construct`).
#[verifier::external_body]
pub(crate) proof fn axiom_slice_key_lookup(m: Map<&[(u32, u32)], u32>, k: &[(u32, u32)])
    ensures
        vstd::std_specs::btree::contains_borrowed_key::<&[(u32, u32)], u32, [(u32, u32)]>(m, k)
            <==> m.contains_key(k),
        forall|v: u32|
            #[trigger] vstd::std_specs::btree::maps_borrowed_key_to_value::<
                &[(u32, u32)],
                u32,
                [(u32, u32)],
            >(m, k, v) <==> m.contains_key(k) && m[k] == v,
{
}

/// `Entry::or_insert`: "ensures a value is in the entry by inserting the
/// default if empty, and returns a mutable reference to the value in the
/// entry". So the reference is to the key's value, `default` inserted
/// first if the key had none, and the map is otherwise as it was. As
/// `or_default` above and vstd's `BTreeMap::insert`, it says so only of a
/// key type whose order obeys the laws. Until P4 it had no postcondition;
/// the minimisation's numbering of the states' outputs rests on this one
/// (`dfa::minimise_table`, its only caller).
pub assume_specification<'a, K: Ord, V, A: core::alloc::Allocator + Clone> [alloc::collections::btree_map::Entry::<'a, K, V, A>::or_insert] (
    e: alloc::collections::btree_map::Entry<'a, K, V, A>,
    default: V,
) -> (r: &'a mut V)
    ensures
        vstd::laws_cmp::obeys_cmp::<K>() ==> {
            &&& entry_map(e).contains_key(entry_key(e)) ==> *r == entry_map(e)[entry_key(e)]
            &&& !entry_map(e).contains_key(entry_key(e)) ==> *r == default
            &&& entry_final(e) == entry_map(e).insert(entry_key(e), *final(r))
        },
;

/// `Vec<u64>`'s order obeys the laws vstd's model of a `BTreeMap` asks of
/// its keys' order (`vstd::laws_cmp::obeys_cmp`): `Ord for Vec<T>`
/// "implements ordering of vectors, lexicographically", a total order when
/// `T`'s is, and consistent with `PartialEq for Vec<T>`, the equality of
/// the elements in order. vstd states the laws for the integers and for
/// tuples of types that obey them, not for a `Vec`. With them a key of the
/// model is a vector's elements: two vectors that compare equal are one
/// key. The minimisation's numbering of the states' outputs, a map keyed
/// by a state's output bits, rests on it (`dfa::minimise_table`); what is
/// proven of two states numbered alike is stated of their keys' elements.
#[verifier::external_body]
pub(crate) proof fn axiom_vec_u64_ord()
    ensures
        vstd::laws_cmp::obeys_cmp::<alloc::vec::Vec<u64>>(),
{
}

} // verus!
