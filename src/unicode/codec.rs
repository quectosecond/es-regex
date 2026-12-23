//! The encoding of the generated tables (`tables.rs`), shared by the engine
//! and by the generator (`tools/ucd-gen`, which includes this file), so
//! that the generator checks every table by decoding it with the code the
//! engine runs.
//!
//! **A property's code points** are one byte string: its intervals in
//! increasing order, each as two numbers, the gap from the end of the
//! previous interval (from 0 for the first) and the interval's length
//! minus one, each an unsigned LEB128 number (seven bits a byte, the high
//! bit set on every byte but the last) of at most three bytes, since code
//! points have 21 bits. Most gaps and lengths are under 128, so most
//! intervals take two bytes. The tables are read when a pattern names a
//! property, decoded into intervals once per pattern (the lowering
//! memoises them); nothing is looked up per character at match time, so
//! a compact stored form that decodes in one pass suits them better than
//! a structure for random access
//! (`docs/prior-art/related_fields_unicode.md`, 4b).
//!
//! **Simple case folding** (CaseFolding.txt's C and S mappings, which
//! Canonicalize applies under `u`) is two sorted arrays of packed `u32`
//! entries: [`fold`] holds one entry per code point that has a mapping,
//! keyed by that code point, and the inverse holds the same pairs keyed
//! by the code point mapped to. An entry is the key shifted left by
//! [`DELTA_BITS`] with an index into a short table of distinct deltas
//! (the mapped code point minus the key's source) in the low bits. Both
//! are binary-searchable per interval, which is what closing a set under
//! case folding needs (`mod.rs`, `case_closure`).

use alloc::vec::Vec;

// Verus only (P3b): erased by plain rustc, and by the table generator,
// which compiles this file too.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The largest code point.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_CODE_POINT: u32 = 0x10_FFFF;

/// The low bits of a packed fold entry, which hold the index of its delta.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const DELTA_BITS: u32 = 11;

/// Reads one unsigned LEB128 number of at most three bytes at `*i`,
/// advancing `*i` past it; `None` if the bytes end first or run longer.
// Verus (P3b): a number read moves `*i` on, within `bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> *old(i) < *final(i) <= bytes@.len(),
))]
fn varint(bytes: &[u8], i: &mut usize) -> Option<u32> {
    let mut v = 0u32;
    #[cfg(verus_keep_ghost)]
    proof! { assert(bytes@.len() == bytes.len()); }
    // Verus (P3b): the shifts 0, 7 and 14 as `7 * k` over a range, where
    // they were an array's items, whose iterator vstd does not specify.
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            *old(i) <= *i,
            bytes@.len() <= usize::MAX,
    ))]
    for k in 0..3u32 {
        let shift = 7 * k;
        let b = *bytes.get(*i)?;
        *i += 1;
        v |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return Some(v);
        }
    }
    None
}

/// The next interval of a property's byte string, read at `*i`, the gap
/// counted from `*next`; `None` if the string is malformed there.
// Verus (P3b): the body of the closure `intervals` called for each item,
// which captured `i` and `next` mutably (this Verus supports no such
// closure), as a function of its own, which `decode` calls in a loop. An
// interval read moves `*i` on by two bytes at least, within `bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> *old(i) + 2 <= *final(i) <= bytes@.len(),
        r matches Some(x) ==> x.0 <= x.1 <= MAX_CODE_POINT,
))]
fn interval(bytes: &[u8], i: &mut usize, next: &mut u32) -> Option<(u32, u32)> {
    let gap = varint(bytes, i)?;
    let len = varint(bytes, i)?;
    let lo = next.checked_add(gap)?;
    let hi = lo.checked_add(len)?;
    if hi > MAX_CODE_POINT {
        return None;
    }
    *next = hi + 1;
    Some((lo, hi))
}

/// The intervals of a property's byte string, in order, as an iterator;
/// it yields `None` once and stops if the string is malformed (a number
/// cut short or longer than three bytes, or an interval past U+10FFFF).
pub(crate) fn intervals(bytes: &[u8]) -> impl Iterator<Item = Option<(u32, u32)>> + '_ {
    let mut i = 0usize;
    let mut next = 0u32;
    let mut failed = false;
    core::iter::from_fn(move || {
        if failed || i >= bytes.len() {
            return None;
        }
        let item = interval(bytes, &mut i, &mut next);
        failed = item.is_none();
        Some(item)
    })
}

/// Appends the intervals of a property's byte string to `out`; `None` if
/// the string is malformed (then `out` may hold some of them).
// Verus (P3b): `out` keeps what it held and grows by at most one interval
// for every two bytes. A loop over `interval`, where it was a `for` over
// `intervals`, whose `from_fn` closure this Verus does not support; the
// same items, pushed in the same order, the same `None` at the first fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        old(out)@.len() <= final(out)@.len() <= old(out)@.len() + bytes@.len() / 2,
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
))]
pub(crate) fn decode(bytes: &[u8], out: &mut Vec<(u32, u32)>) -> Option<()> {
    let (mut i, mut next) = (0usize, 0u32);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bytes@.len(),
            old(out)@.len() + i / 2 >= out@.len() >= old(out)@.len(),
            out@.subrange(0, old(out)@.len() as int) == old(out)@,
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        out.push(interval(bytes, &mut i, &mut next)?);
    }
    Some(())
}

/// Whether `cp` is in a property's byte string, by one walk that stops at
/// the first interval reaching it, with nothing allocated (a malformed
/// string holds nothing past its fault).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn contains(bytes: &[u8], cp: u32) -> bool {
    for r in intervals(bytes) {
        match r {
            Some((lo, hi)) if cp <= hi => return lo <= cp,
            Some(_) => {}
            None => return false,
        }
    }
    false
}

/// The key of a packed fold entry: the code point it is looked up by.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == entry >> DELTA_BITS,
))]
pub(crate) const fn key(entry: u32) -> u32 {
    entry >> DELTA_BITS
}

/// The code point an entry pairs with its key: the key plus its delta in
/// [`fold`]'s order, the key minus it in the inverse's (`inverse`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn other(entry: u32, deltas: &[i32], inverse: bool) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! { assert((1u32 << 11u32) == 2048u32) by (bit_vector); }
    let delta = i64::from(*deltas.get((entry & ((1 << DELTA_BITS) - 1)) as usize)?);
    let k = i64::from(key(entry));
    let v = if inverse { k - delta } else { k + delta };
    u32::try_from(v).ok().filter(|&v| v <= MAX_CODE_POINT)
}

/// The entries of a fold table (sorted by key) whose keys lie in
/// `lo..=hi`: two binary searches.
// Verus (P3b): a part of the table, so no longer than it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@.len() <= table@.len(),
))]
pub(crate) fn entries(table: &[u32], lo: u32, hi: u32) -> &[u32] {
    let a = table.partition_point(|&e| key(e) < lo);
    let b = table.partition_point(|&e| key(e) <= hi);
    table.get(a..b).unwrap_or(&[])
}

/// The simple case folding of `cp` (the C or S mapping of CaseFolding.txt,
/// or `cp` itself if it has none), from the table keyed by source.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn fold(table: &[u32], deltas: &[i32], cp: u32) -> u32 {
    entries(table, cp, cp)
        .first()
        .and_then(|&e| other(e, deltas, false))
        .unwrap_or(cp)
}
