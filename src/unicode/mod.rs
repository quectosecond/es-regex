//! The Unicode data ECMA-262 needs under `u`, from the tables
//! `tools/ucd-gen` generates (`tables.rs`, Unicode 17.0.0, under the
//! Unicode License v3 as well as the crate's licence): the property sets
//! of `\p{...}` and `\P{...}` (§22.2.2.9, UnicodeMatchProperty and
//! UnicodeMatchPropertyValue with Tables 64 and 65), ID_Start and
//! ID_Continue for group names (§22.2.1, RegExpIdentifierStart and
//! RegExpIdentifierPart), and the simple case folding that Canonicalize
//! applies under `u` with `i` (§22.2.2.7.3), with which a set is closed
//! under case folding.
//!
//! **Names** match exactly as spelled in `PropertyValueAliases.txt` and
//! Table 65: no loose matching (case, spaces, `-` and `_` count; no `Is`
//! prefix), as §22.2.2.9.8's note says. Each name table is sorted, and a
//! lookup is a binary search.
//!
//! **Sets** are decoded from the tables when a pattern names a property
//! (`codec.rs` says how they are stored): a leaf General_Category value,
//! a Script value or a binary property is one table; a grouped category
//! (`L`, `LC`, `M`, `N`, `P`, `S`, `Z`, `C`) is the union of its leaves;
//! Script_Extensions of a script is its Script set less the code points
//! `ScriptExtensions.txt` lists, plus those it lists with that script. The
//! tables are the UCD's own, surrogates included; [`CodePointSet`] drops
//! them, as it does every surrogate.
//!
//! **Case closure** under `i`: CharacterSetMatcher (§22.2.2.7.1) accepts a
//! character `ch` when some member `a` of the set has Canonicalize(`a`) =
//! Canonicalize(`ch`), Canonicalize being simple case folding `scf`. So the
//! set it accepts is the closure {c : scf(c) ∈ scf(A)}, which
//! [`case_closure`] computes from the mappings and their inverse.
//!
//! **Layout of the folding, and why.** The note on related fields
//! (`docs/prior-art/related_fields_unicode.md`, §4b and §6) sets out the
//! options: regex-syntax's all-pairs table (each code point with every
//! other member of its folding class, 67,576 bytes of source at Unicode
//! 16.0.0, closed with a cursor over sorted queries), V8's closure through
//! ICU with exception sets generated at build time (it needs ICU), and
//! Rust `core`'s case tables (per-character lookups, tied to the
//! toolchain's Unicode version, not enumerable by range). Here the stored
//! form is the C and S mappings themselves, which is exactly what
//! Canonicalize is, and their inverse: 1,512 entries each, four bytes an
//! entry (a code point and the index of one of 103 distinct deltas),
//! 12,508 bytes with the deltas, about 38 KB of source. A closure is two
//! passes, the images of the set's members and then the preimages of the
//! result, each two binary searches per interval and a visit of every
//! entry whose key lies in the set: O(R·log M + M·log M) for R intervals
//! and M mappings, the M·log M for sorting what the visits collect. A
//! literal under `i` costs a few searches; a wide set (`.`, `\W`, `\S`,
//! `\P{ASCII}`) visits nearly the whole of both tables, about 3,000
//! entries. So the lowering (`ir.rs`) closes each distinct set once per
//! pattern and counts the entries visited against
//! `Options::max_set_ranges`. The reference matcher reads the same
//! mappings for Canonicalize, and inverts them itself.

pub(crate) mod codec;
#[rustfmt::skip]
mod tables;

use alloc::vec::Vec;

use crate::set::CodePointSet;

// Verus only (P3): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The Unicode version of the tables.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) const UNICODE_VERSION: &str = tables::UNICODE_VERSION;

/// A property value that `\p{...}` names, resolved
/// (UnicodeMatchProperty, UnicodeMatchPropertyValue).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Property {
    /// General_Category: a leaf category (an index into the leaves) or,
    /// from 30 on, a group (30 plus an index into the groups).
    GeneralCategory(u8),
    /// Script: an index into the scripts.
    Script(u8),
    /// Script_Extensions: an index into the scripts.
    ScriptExtensions(u8),
    /// A binary property of Table 65: an index into it.
    Binary(u8),
}

/// Why `name=value` names no property value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Unknown {
    /// The name is none of Table 64's.
    Name,
    /// The value is not listed for the property in
    /// `PropertyValueAliases.txt`.
    Value,
}

/// Which non-binary property a Table 64 name is.
#[derive(Clone, Copy)]
enum NonBinary {
    GeneralCategory,
    Script,
    ScriptExtensions,
}

/// Table 64: the non-binary property names and aliases.
const TABLE_64: [(&str, NonBinary); 6] = [
    ("General_Category", NonBinary::GeneralCategory),
    ("gc", NonBinary::GeneralCategory),
    ("Script", NonBinary::Script),
    ("sc", NonBinary::Script),
    ("Script_Extensions", NonBinary::ScriptExtensions),
    ("scx", NonBinary::ScriptExtensions),
];

/// Looks a name up in a sorted name table, exactly.
fn find(names: &[(&str, u8)], s: &str) -> Option<u8> {
    names
        .binary_search_by(|&(n, _)| n.cmp(s))
        .ok()
        .and_then(|i| names.get(i))
        .map(|&(_, v)| v)
}

/// `\p{name=value}` (UnicodePropertyName `=` UnicodePropertyValue): the
/// property value, or why there is none (§22.2.1.1's early errors).
// Verus (P3): TRUSTED to return, nothing proven of the result: it reads the
// generated name tables, statics this Verus does not bring into a proof,
// by a search of Table 64's six names and a binary search (`find`).
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) fn lookup(name: &str, value: &str) -> Result<Property, Unknown> {
    let Some(&(_, which)) = TABLE_64.iter().find(|&&(n, _)| n == name) else {
        return Err(Unknown::Name);
    };
    match which {
        NonBinary::GeneralCategory => find(&tables::GC_NAMES, value).map(Property::GeneralCategory),
        NonBinary::Script => find(&tables::SCRIPT_NAMES, value).map(Property::Script),
        NonBinary::ScriptExtensions => {
            find(&tables::SCRIPT_NAMES, value).map(Property::ScriptExtensions)
        }
    }
    .ok_or(Unknown::Value)
}

/// `\p{name}` (LoneUnicodePropertyNameOrValue): a General_Category value
/// first, else a binary property of Table 65, as CompileToCharSet tries
/// them; `None` if it is neither (a property of strings is neither: the
/// parser tells it apart).
// Verus (P3): TRUSTED to return, as `lookup`: two binary searches of the
// generated name tables.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) fn lookup_lone(s: &str) -> Option<Property> {
    find(&tables::GC_NAMES, s)
        .map(Property::GeneralCategory)
        .or_else(|| find(&tables::BINARY_NAMES, s).map(Property::Binary))
}

// Verus (P3b): the generated tables, each read through a function of its
// own, TRUSTED to return a slice, nothing claimed of what it holds: they
// are statics, which this Verus does not bring into a proof (`cannot find
// constant`), in a file only `tools/ucd-gen` writes. The code reads them
// as it did, `tables::X` become `x()`.

/// The leaf General_Category values' tables.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn gc_leaves() -> &'static [&'static [u8]] {
    &tables::GC_LEAVES
}

/// The grouped General_Category values' leaves.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn gc_groups() -> &'static [&'static [u8]] {
    &tables::GC_GROUPS
}

/// The Script values' tables.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn scripts() -> &'static [&'static [u8]] {
    &tables::SCRIPTS
}

/// The code points `ScriptExtensions.txt` lists.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn scx_listed() -> &'static [u8] {
    tables::SCX_LISTED
}

/// The code points `ScriptExtensions.txt` lists with each script.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn scx_added() -> &'static [&'static [u8]] {
    &tables::SCX_ADDED
}

/// The binary properties' tables.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn binary() -> &'static [&'static [u8]] {
    &tables::BINARY
}

/// The simple case folding's mappings keyed by the code point mapped to.
// Verus (P3b): TRUSTED to return, as above.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn fold_inverse() -> &'static [u32] {
    &tables::FOLD_INVERSE
}

/// Appends a table's intervals to `out`. The tables are generated and
/// checked to decode (`tools/ucd-gen`); were one malformed, its intervals
/// up to the fault would be kept, never a panic.
// Verus (P3b): `out` keeps what it held, and may grow.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        old(out)@.len() <= final(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
))]
fn decode(bytes: &[u8], out: &mut Vec<(u32, u32)>) {
    let _ = codec::decode(bytes, out);
}

// Verus only (P3b): erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
/// `x + d`, or `u64::MAX` past it: what `saturating_add` gives.
pub(crate) open spec fn sat_add(x: int, d: int) -> int {
    if x + d > u64::MAX { u64::MAX as int } else { x + d }
}
} // verus!

/// Decodes a table into `out`, adding the intervals decoded to `work`.
// Verus (P3b): `property_set`'s closure `load`, which captured `work`
// mutably (this Verus supports no such closure), as a function, `work`
// passed to it.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        old(out)@.len() <= final(out)@.len(),
        *final(work) == sat_add(*old(work) as int, final(out)@.len() - old(out)@.len()),
))]
fn load(bytes: &[u8], out: &mut Vec<(u32, u32)>, work: &mut u64) {
    let before = out.len();
    decode(bytes, out);
    *work = work.saturating_add((out.len() - before) as u64);
}

/// The code points with the property value: a set of scalar values
/// (surrogates dropped). Adds to `work` the intervals decoded, the cost
/// the lowering counts against `Options::max_set_ranges`: a General_Category
/// group decodes each of its leaves (about 1,950 intervals for `L`), and
/// Script_Extensions three tables.
// Verus (P3b): a set, `work` only grown, and unless `work` saturated, at
// most two intervals for each one decoded, plus two (Script_Extensions'
// complement).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.wf(),
        *old(work) <= *final(work),
        *final(work) < u64::MAX ==> r@.len() <= 2 * (*final(work) - *old(work)) + 2,
))]
pub(crate) fn property_set(p: Property, work: &mut u64) -> CodePointSet {
    let mut v = Vec::new();
    match p {
        Property::GeneralCategory(i) => {
            let i = usize::from(i);
            if let Some(t) = gc_leaves().get(i) {
                load(t, &mut v, work);
            } else if let Some(g) = i.checked_sub(30).and_then(|g| gc_groups().get(g)) {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        *work == sat_add(*old(work) as int, v@.len() as int),
                ))]
                for &leaf in *g {
                    if let Some(t) = gc_leaves().get(usize::from(leaf)) {
                        load(t, &mut v, work);
                    }
                }
            }
        }
        Property::Script(i) => {
            if let Some(t) = scripts().get(usize::from(i)) {
                load(t, &mut v, work);
            }
        }
        Property::ScriptExtensions(i) => {
            let i = usize::from(i);
            let (Some(sc), Some(added)) = (scripts().get(i), scx_added().get(i)) else {
                return CodePointSet::new();
            };
            load(sc, &mut v, work);
            let mut listed = Vec::new();
            load(scx_listed(), &mut listed, work);
            let mut add = Vec::new();
            load(added, &mut add, work);
            return CodePointSet::from_ranges(&v)
                .intersection(&CodePointSet::from_ranges(&listed).complement())
                .union(&CodePointSet::from_ranges(&add));
        }
        Property::Binary(i) => {
            if let Some(t) = binary().get(usize::from(i)) {
                load(t, &mut v, work);
            }
        }
    }
    CodePointSet::from_ranges(&v)
}

/// Every spelling `\p{...}` accepts, for the tests: each General_Category
/// value and alias alone and after `gc=` and `General_Category=`, each
/// Script value and alias after the four names of Script and
/// Script_Extensions, and each binary property and alias; with, for each
/// spelling, whether it is the first of its property value (one spelling
/// per value, to test the value's code points once).
#[cfg(test)]
pub(crate) fn spellings() -> Vec<(alloc::string::String, bool)> {
    use alloc::format;
    use alloc::string::ToString;
    let mut out = Vec::new();
    let mut seen = alloc::collections::BTreeSet::new();
    let mut add = |s: alloc::string::String, key: (u8, u8)| {
        let first = seen.insert(key);
        out.push((s, first));
    };
    for &(n, v) in &tables::GC_NAMES {
        add(n.to_string(), (0, v));
        add(format!("gc={n}"), (0, v));
        add(format!("General_Category={n}"), (0, v));
    }
    for &(n, v) in &tables::SCRIPT_NAMES {
        add(format!("sc={n}"), (1, v));
        add(format!("Script={n}"), (1, v));
        add(format!("scx={n}"), (2, v));
        add(format!("Script_Extensions={n}"), (2, v));
    }
    for &(n, v) in &tables::BINARY_NAMES {
        add(n.to_string(), (3, v));
    }
    out
}

/// The tables a property value's set is made from, for the reference
/// matcher, which builds its CharSets from them on its own, without
/// [`CodePointSet`]: the union of some tables (one, or a General_Category
/// group's leaves), or Script_Extensions' three.
#[cfg(any(test, es_regex_reference))]
pub(crate) enum Raw {
    /// The union of these tables.
    Union(Vec<&'static [u8]>),
    /// The Script table less the listed code points, plus the added ones.
    ScriptExtensions {
        script: &'static [u8],
        listed: &'static [u8],
        added: &'static [u8],
    },
}

/// The tables of a property value (see [`Raw`]).
#[cfg(any(test, es_regex_reference))]
pub(crate) fn raw(p: Property) -> Raw {
    let one = |t: Option<&&'static [u8]>| Raw::Union(t.into_iter().copied().collect());
    match p {
        Property::GeneralCategory(i) => {
            let i = usize::from(i);
            match i.checked_sub(30).and_then(|g| tables::GC_GROUPS.get(g)) {
                Some(g) => Raw::Union(
                    g.iter()
                        .filter_map(|&l| tables::GC_LEAVES.get(usize::from(l)).copied())
                        .collect(),
                ),
                None => one(tables::GC_LEAVES.get(i)),
            }
        }
        Property::Script(i) => one(tables::SCRIPTS.get(usize::from(i))),
        Property::ScriptExtensions(i) => Raw::ScriptExtensions {
            script: tables::SCRIPTS.get(usize::from(i)).copied().unwrap_or(b""),
            listed: tables::SCX_LISTED,
            added: tables::SCX_ADDED
                .get(usize::from(i))
                .copied()
                .unwrap_or(b""),
        },
        Property::Binary(i) => one(tables::BINARY.get(usize::from(i))),
    }
}

/// ID_Start and ID_Continue (RegExpIdentifierStart's UnicodeIDStart and
/// RegExpIdentifierPart's UnicodeIDContinue), decoded: the parser decodes
/// them once it meets a group name with a code point outside ASCII, and
/// searches them for every such code point.
// Verus (P3b): two sets; the indices of the two tables read through
// `id_tables`, the closure `id` a function, `id_set`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0.wf(),
        r.1.wf(),
))]
pub(crate) fn id_sets() -> (CodePointSet, CodePointSet) {
    // Two fixed tables, decoded at most once per pattern: not counted.
    let (start, cont) = id_tables();
    (id_set(start), id_set(cont))
}

/// The indices of ID_Start and ID_Continue among the binary properties.
// Verus (P3b): TRUSTED to return, nothing claimed of the indices: two
// constants of the generated file, which this Verus cannot use (`cannot use
// function ... declared outside the verus! macro`); `property_set` takes
// any index.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn id_tables() -> (usize, usize) {
    (tables::ID_START, tables::ID_CONTINUE)
}

/// The binary property `i`, decoded, its work not counted (`id_sets`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.wf(),
))]
fn id_set(i: usize) -> CodePointSet {
    property_set(Property::Binary(u8::try_from(i).unwrap_or(u8::MAX)), &mut 0)
}

/// The simple case folding tables: the mappings keyed by source, and the
/// deltas (`codec.rs`). The reference matcher reads them to transcribe
/// Canonicalize.
// Verus (P3b): TRUSTED to return, as the other tables' readers above;
// `simple_fold` and `case_closure` read the tables through it, where they
// named them.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) fn fold_tables() -> (&'static [u32], &'static [i32]) {
    (&tables::FOLD, &tables::FOLD_DELTAS)
}

/// The simple case folding of `cp`: CaseFolding.txt's C or S mapping, or
/// `cp` itself if it has none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn simple_fold(cp: u32) -> u32 {
    let (fold, deltas) = fold_tables();
    codec::fold(fold, deltas, cp)
}

/// The closure of `set` under simple case folding: every code point whose
/// folding is the folding of some member, {c : scf(c) ∈ scf(A)}.
///
/// Why two passes suffice: `scf` is idempotent (no code point mapped to
/// has a mapping, which the generator checks), so scf(A) is A's members
/// without a mapping plus T, the images of those with one. A code point
/// without a mapping is in the closure exactly when it is in A or T (its
/// folding is itself); one with a mapping, exactly when its image is in
/// A ∪ T (that image has no mapping). So the closure is S = A ∪ T plus the
/// preimages of S.
///
/// **Cost.** Each pass makes two binary searches per interval into a
/// table sorted by the right key and visits every entry whose key lies in
/// the set, then sorts what it collected: O(R·log M + K·log K) for R
/// intervals, M mappings and K <= 2M entries visited. K is small for a
/// literal and nearly 2M (about 3,000) for a wide set such as `.` or `\W`,
/// whatever its R. Adds to `work` the intervals searched and the entries
/// visited, which the lowering counts against `Options::max_set_ranges`
/// and memoises per pattern, so that repeating a wide set under `i` closes
/// it once.
// Verus (P3b): a set if `set` is one, `work` only grown, and unless `work`
// saturated, at most two intervals for each unit of work added: each
// interval searched counts one and each entry visited one, and an entry
// adds at most one interval (`added`, a ghost, is the work added).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        set.wf() ==> r.wf(),
        *old(work) <= *final(work),
        *final(work) < u64::MAX ==> r@.len() <= 2 * (*final(work) - *old(work)),
))]
pub(crate) fn case_closure(set: &CodePointSet, work: &mut u64) -> CodePointSet {
    // Verus (P3b): the tables through `fold_tables` and `fold_inverse`,
    // where they were named.
    let (fold, deltas) = fold_tables();
    let mut images: Vec<(u32, u32)> = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut added: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().len() == set@.len(),
            0 <= added,
            *work == sat_add(*old(work) as int, added),
            images@.len() + it.index() <= added,
    ))]
    for &(lo, hi) in set.ranges() {
        let entries = codec::entries(fold, lo, hi);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_u32s_len(entries);
            added = added + 1 + entries@.len();
        }
        *work = work.saturating_add(1 + entries.len() as u64);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost n0 = images@.len(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == entries@.len(),
                images@.len() <= n0 + it.index(),
        ))]
        for &e in entries {
            if let Some(t) = codec::other(e, deltas, false) {
                images.push((t, t));
            }
        }
    }
    let s = if images.is_empty() {
        set.clone()
    } else {
        set.union(&CodePointSet::from_ranges(&images))
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost added1: int = added; }
    let mut pre: Vec<(u32, u32)> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq().len() == s@.len(),
            added1 <= added,
            *work == sat_add(*old(work) as int, added),
            pre@.len() + it.index() <= added - added1,
    ))]
    for &(lo, hi) in s.ranges() {
        let entries = codec::entries(fold_inverse(), lo, hi);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::trusted::axiom_u32s_len(entries);
            added = added + 1 + entries@.len();
        }
        *work = work.saturating_add(1 + entries.len() as u64);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost n0 = pre@.len(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq().len() == entries@.len(),
                pre@.len() <= n0 + it.index(),
        ))]
        for &e in entries {
            if let Some(c) = codec::other(e, deltas, true) {
                pre.push((c, c));
            }
        }
    }
    if pre.is_empty() {
        s
    } else {
        s.union(&CodePointSet::from_ranges(&pre))
    }
}

#[cfg(test)]
mod tests;
