//! The Unicode tables: regenerated from the pinned files and compared with
//! the committed ones when the files are present, the lookups by name,
//! the property sets, and the case closure against a brute-force one at
//! every code point.

use super::*;
use crate::set::{self, MAX};
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use std::path::Path;
use std::println;

// The generator (`tools/ucd-gen/src/gen.rs`) reads the engine's codec as
// `super::codec`.
#[allow(unused_imports)]
use super::codec;

#[path = "../../tools/ucd-gen/src/gen.rs"]
mod gen;

/// [`super::property_set`] with its work left uncounted.
fn property_set(p: Property) -> CodePointSet {
    super::property_set(p, &mut 0)
}

/// [`super::case_closure`] with its work left uncounted.
fn case_closure(s: &CodePointSet) -> CodePointSet {
    super::case_closure(s, &mut 0)
}

/// The committed tables are what the generator makes of the pinned files,
/// byte for byte: a stale table, or a generator whose checks fail, fails
/// here. Skipped, with a note, when the files are not fetched, unless
/// `ES_REGEX_REQUIRE_DATA=1` makes that a failure.
#[test]
fn tables_are_generated_from_the_pinned_files() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("data/ucd")
        .join(gen::UNICODE_VERSION);
    if !dir.join("VERSION").is_file() {
        crate::common::data_missing(&format!(
            "UCD {} not found at {}: the tables were not regenerated \
             (fetch the files with tools/fetch_ucd.sh)",
            gen::UNICODE_VERSION,
            dir.display()
        ));
        return;
    }
    let g = gen::generate(&dir, set::SPACE).unwrap_or_else(|e| panic!("ucd-gen: {e}"));
    let committed = include_str!("tables.rs");
    assert!(
        g.source == committed,
        "src/unicode/tables.rs is stale: regenerate it with \
         `cargo run --release --manifest-path tools/ucd-gen/Cargo.toml`"
    );
    let summary: String = g
        .report
        .lines()
        .filter(|l| l.starts_with("In all"))
        .collect();
    println!("{summary}; tables.rs is {} bytes", committed.len());
    assert_eq!(UNICODE_VERSION, gen::UNICODE_VERSION);
}

/// Names match exactly, through every alias, and nothing else does.
#[test]
fn lookups() {
    let gc = |v: &str| lookup("General_Category", v);
    assert_eq!(gc("Lu"), lookup("gc", "Uppercase_Letter"));
    assert_eq!(gc("Lu").ok(), lookup_lone("Lu"));
    assert_eq!(lookup_lone("Uppercase_Letter"), lookup_lone("Lu"));
    assert!(matches!(gc("L"), Ok(Property::GeneralCategory(30..))));
    assert_eq!(gc("digit"), gc("Nd"));
    assert_eq!(gc("cntrl"), gc("Cc"));
    assert_eq!(lookup("Script", "Latn"), lookup("sc", "Latin"));
    assert_eq!(lookup("Script", "Qaac"), lookup("sc", "Copt"));
    assert!(matches!(
        lookup("scx", "Latn"),
        Ok(Property::ScriptExtensions(_))
    ));
    assert!(matches!(lookup_lone("space"), Some(Property::Binary(_))));
    assert_eq!(lookup_lone("space"), lookup_lone("White_Space"));
    for bad in [
        "lu",
        "LU",
        "Lu ",
        "IsLu",
        "uppercase_letter",
        "Uppercase-Letter",
    ] {
        assert_eq!(gc(bad), Err(Unknown::Value), "{bad:?}");
        assert_eq!(lookup_lone(bad), None, "{bad:?}");
    }
    assert_eq!(lookup("Script", "latin"), Err(Unknown::Value));
    assert_eq!(lookup("script", "Latin"), Err(Unknown::Name));
    assert_eq!(lookup("Block", "Basic_Latin"), Err(Unknown::Name));
    assert_eq!(lookup("ASCII", "Y"), Err(Unknown::Name));
    for bad in [
        "WSpace",
        "Latin",
        "Hyphen",
        "InCB",
        "Basic_Emoji",
        "any",
        "",
    ] {
        assert_eq!(lookup_lone(bad), None, "{bad:?}");
    }
    // Every one of Table 65's 53 properties resolves, with its aliases.
    for name in [
        "ASCII", "AHex", "Alpha", "Any", "Assigned", "Bidi_C", "Bidi_M", "CI", "Cased", "CWCF",
        "CWCM", "CWL", "CWKCF", "CWT", "CWU", "Dash", "DI", "Dep", "Dia", "Emoji", "EComp", "EMod",
        "EBase", "EPres", "ExtPict", "Ext", "Gr_Base", "Gr_Ext", "Hex", "IDSB", "IDST", "IDC",
        "IDS", "Ideo", "Join_C", "LOE", "Lower", "Math", "NChar", "Pat_Syn", "Pat_WS", "QMark",
        "Radical", "RI", "STerm", "SD", "Term", "UIdeo", "Upper", "VS", "space", "XIDC", "XIDS",
    ] {
        assert!(
            matches!(lookup_lone(name), Some(Property::Binary(_))),
            "{name:?}"
        );
    }
    let binaries: alloc::collections::BTreeSet<u8> =
        tables::BINARY_NAMES.iter().map(|&(_, i)| i).collect();
    assert_eq!(binaries.len(), 53);
    assert_eq!(tables::GC_LEAVES.len() + tables::GC_GROUPS.len(), 38);
}

/// Sets that are known by definition.
#[test]
fn property_sets() {
    let set = |s: &str| property_set(lookup_lone(s).unwrap_or_else(|| panic!("{s}")));
    assert_eq!(set("Any"), CodePointSet::all());
    assert_eq!(set("ASCII").ranges(), &[(0, 0x7F)]);
    assert_eq!(set("Assigned"), set("Cn").complement());
    assert!(set("Cs").is_empty());
    assert_eq!(set("Join_C").ranges(), &[(0x200C, 0x200D)]);
    assert_eq!(
        set("AHex").ranges(),
        &[(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]
    );
    // The leaf categories partition the scalar values.
    let mut all = CodePointSet::new();
    let mut count = 0u64;
    for i in 0..30 {
        let s = property_set(Property::GeneralCategory(i));
        assert!(all.intersection(&s).is_empty(), "leaf {i} overlaps");
        count += s
            .ranges()
            .iter()
            .map(|&(a, b)| u64::from(b - a + 1))
            .sum::<u64>();
        all = all.union(&s);
    }
    assert_eq!(all, CodePointSet::all());
    assert_eq!(count, 0x11_0000 - 0x800);
    // Script_Extensions: a code point ScriptExtensions.txt does not list
    // has its script; U+0640 (TATWEEL) is Common by Script, and Arabic,
    // Syriac and others by Script_Extensions.
    let sc = |v: &str| property_set(lookup("sc", v).unwrap());
    let scx = |v: &str| property_set(lookup("scx", v).unwrap());
    assert!(sc("Zyyy").contains(0x640) && !scx("Zyyy").contains(0x640));
    assert!(scx("Arab").contains(0x640) && scx("Syrc").contains(0x640));
    assert!(sc("Latn").contains(0x61) && scx("Latn").contains(0x61));
    assert!(sc("Hrkt").is_empty());
    // ID_Start and ID_Continue for group names.
    let (ids, idc) = id_sets();
    let is_id_start = |c: u32| ids.contains(c);
    let is_id_continue = |c: u32| idc.contains(c);
    assert_eq!(ids, property_set(lookup_lone("ID_Start").unwrap()));
    for c in ['a', 'Z', 'π', '日', '\u{2118}'] {
        assert!(is_id_start(u32::from(c)), "{c:?}");
    }
    for c in ['1', '_', '\u{661}', '\u{B7}', '\u{300}'] {
        assert!(
            !is_id_start(u32::from(c)) && is_id_continue(u32::from(c)),
            "{c:?}"
        );
    }
    for c in ['$', '-', ' ', '😀', '\u{2028}'] {
        assert!(
            !is_id_start(u32::from(c)) && !is_id_continue(u32::from(c)),
            "{c:?}"
        );
    }
}

/// The simple case folding of every code point, as a table.
fn folding() -> Vec<u32> {
    (0..=MAX).map(simple_fold).collect()
}

/// The closure of a set by brute force: every scalar value whose folding
/// is the folding of a member.
fn brute_closure(scf: &[u32], s: &CodePointSet) -> CodePointSet {
    let mut targets = alloc::collections::BTreeSet::new();
    for &(lo, hi) in s.ranges() {
        for c in lo..=hi {
            targets.insert(scf[c as usize]);
        }
    }
    let mut v = Vec::new();
    for (c, &f) in scf.iter().enumerate() {
        if targets.contains(&f) {
            v.push((c as u32, c as u32));
        }
    }
    CodePointSet::from_ranges(&v)
}

/// The closure of every single code point is its folding class, and the
/// closure of random sets is the brute-force one.
#[test]
fn case_closure_at_every_code_point() {
    let scf = folding();
    // The classes: code points by their folding.
    let mut classes: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (c, &f) in scf.iter().enumerate() {
        if c as u32 != f {
            classes.entry(f).or_default().push(c as u32);
        }
    }
    let mut nontrivial = 0;
    for c in (0..=MAX).filter(|c| char::from_u32(*c).is_some()) {
        let f = scf[c as usize];
        let mut want: Vec<(u32, u32)> = vec![(f, f)];
        if let Some(v) = classes.get(&f) {
            want.extend(v.iter().map(|&x| (x, x)));
        }
        let want = CodePointSet::from_ranges(&want);
        let members: u32 = want.ranges().iter().map(|&(a, b)| b - a + 1).sum();
        nontrivial += usize::from(members > 1);
        let got = case_closure(&CodePointSet::from_ranges(&[(c, c)]));
        assert_eq!(got, want, "{c:#X}");
    }
    let sources: usize = classes.values().map(Vec::len).sum();
    assert_eq!(sources, 1_512);
    assert_eq!(nontrivial, sources + classes.len());
    // A folding has no mapping of its own: Canonicalize is idempotent.
    for (c, &f) in scf.iter().enumerate() {
        assert_eq!(scf[f as usize], f, "{c:#X}");
    }
    // Random sets of intervals around the cased blocks.
    let mut seed = 0x0123_4567_89AB_CDEF_u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..60 {
        let mut r = Vec::new();
        for _ in 0..(1 + next() % 6) {
            let base =
                [0u32, 0x100, 0x370, 0x400, 0x1E00, 0x2100, 0xA640, 0x10400][(next() % 8) as usize];
            let lo = base + (next() % 0x200) as u32;
            r.push((lo, lo + (next() % 40) as u32));
        }
        let s = CodePointSet::from_ranges(&r);
        assert_eq!(case_closure(&s), brute_closure(&scf, &s), "{r:X?}");
    }
    // Large sets: everything, nothing, a whole category.
    assert_eq!(case_closure(&CodePointSet::all()), CodePointSet::all());
    assert!(case_closure(&CodePointSet::new()).is_empty());
    let lu = property_set(lookup_lone("Lu").unwrap());
    assert_eq!(case_closure(&lu), brute_closure(&scf, &lu));
}

/// WordCharacters under `i` (§22.2.2.9.3): the ASCII word characters and
/// the code points outside them whose folding is in them, which is the
/// closure of the ASCII word characters: `set::WORD_IGNORE_CASE`.
#[test]
fn word_characters_under_i() {
    let word = CodePointSet::from_ranges(set::WORD);
    let mut extra = Vec::new();
    for c in (0..=MAX).filter(|&c| !word.contains(c)) {
        if word.contains(simple_fold(c)) {
            extra.push((c, c));
        }
    }
    assert_eq!(extra, vec![(0x17F, 0x17F), (0x212A, 0x212A)]);
    assert_eq!(
        word.union(&CodePointSet::from_ranges(&extra)).ranges(),
        set::WORD_IGNORE_CASE
    );
    assert_eq!(case_closure(&word).ranges(), set::WORD_IGNORE_CASE);
}

/// The work [`super::case_closure`] and [`super::property_set`] report:
/// a literal's closure searches a few entries; a wide set's visits nearly
/// both tables whole, about 2 x 1,512 entries, whatever its intervals; a
/// property's decoding counts its intervals.
#[test]
fn closure_and_decoding_report_their_work() {
    let mut w = 0;
    let _ = super::case_closure(&CodePointSet::from_ranges(&[(0x6B, 0x6B)]), &mut w);
    // `k`: one interval and its image `k` in the first pass, `k` and the
    // two preimages (`K`, U+212A) in the second.
    assert!(w <= 8, "{w}");
    for wide in [
        CodePointSet::all(),
        CodePointSet::from_ranges(set::WORD).complement(),
        CodePointSet::from_ranges(set::LINE_TERMINATOR).complement(),
    ] {
        let mut w = 0;
        let _ = super::case_closure(&wide, &mut w);
        assert!((2_900..=3_100).contains(&w), "{w}");
    }
    let mut w = 0;
    let l = super::property_set(lookup_lone("L").unwrap(), &mut w);
    // The leaves' intervals, some of which merge across leaves.
    assert!(w >= l.ranges().len() as u64 && w < 2_500, "{w}");
    let mut w = 0;
    let _ = super::property_set(lookup("scx", "Latn").unwrap(), &mut w);
    assert!(w > 0, "{w}");
}
