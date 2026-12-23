//! The generator's work: read the pinned Unicode Character Database files,
//! build every table ECMA-262's `\p{...}`, group names and `i` need, check
//! that every one of them encodes and decodes back to what this file
//! parsed, at every code point, and write them as Rust source
//! (`src/unicode/tables.rs`).
//!
//! Shared with the engine: `src/unicode/mod.rs` includes this file in its
//! tests, which regenerate the tables in memory and compare them with the
//! committed file byte for byte, so a stale table fails the tests; the
//! encoding is the engine's own (`src/unicode/codec.rs`, which the
//! including crate provides as `super::codec`), so the checks decode every
//! table with the code the engine runs.
//!
//! What it reads (all of Unicode 17.0.0, pinned by sha256 here as in
//! `tools/fetch_ucd.sh`):
//! - `PropertyValueAliases.txt`: the General_Category values (30 leaf
//!   categories and 8 groups, each group's members from its comment) and
//!   the Script values, with every alias, which ECMA-262 accepts exactly as
//!   spelled there (§22.2.2.9.8);
//! - `DerivedGeneralCategory.txt`, `Scripts.txt`, `ScriptExtensions.txt`:
//!   each code point's category, script and script extensions (a code
//!   point that `ScriptExtensions.txt` does not list has its script as its
//!   only extension, its `@missing` line);
//! - `PropertyAliases.txt`, against which the aliases of ECMA-262's Table
//!   65 (transcribed below) are checked, and `PropList.txt`,
//!   `DerivedCoreProperties.txt`, `DerivedNormalizationProps.txt`,
//!   `DerivedBinaryProperties.txt` and `emoji-data.txt`, which hold the
//!   binary properties, each in exactly one of them; `Any`, `ASCII` and
//!   `Assigned` are defined by UTS #18 (every code point, U+0000..U+007F,
//!   every code point not Cn);
//! - `CaseFolding.txt`'s C and S mappings: simple case folding, which
//!   Canonicalize applies under `u` (§22.2.2.7.3);
//! - `license.txt`, whose text the output carries.
//!
//! The checks, each over all of 0..=0x10FFFF: every table decodes, with the
//! engine's decoder, to exactly the code points this file's parsing of the
//! files gives it; the leaf categories partition the code points and each
//! group is the union of its leaves; the Script_Extensions formula the
//! engine applies ((Script minus the listed code points) plus the listed
//! code points whose list holds the script) gives each code point's
//! extensions; simple case folding looked up with the engine's code
//! gives each code point's C or S mapping (or itself), the inverse table
//! gives every code point's preimages, and the mapping is idempotent (no
//! code point mapped to has a mapping), which the engine's case closure
//! relies on; and the set behind
//! `\s` (`src/set.rs`, `SPACE`) is ECMA-262's WhiteSpace and
//! LineTerminator with Zs from `DerivedGeneralCategory.txt`.
//!
//! **What the checks do not cover.** They compare the tables with this
//! file's own reading of the files, so they test the encoding and the
//! engine's lookups, not the reading: a mistake in parsing a file (a
//! filter on CaseFolding.txt's status letters, a missed `@missing` line)
//! would be encoded faithfully and pass them. Independent checks do that
//! part: test262's generated property-escape tests compare every property
//! value's set with the engine's at every code point
//! (`src/property_escapes.rs`), and the differential tests compare the
//! property values and the simple case folding with V8's, which reads
//! ICU's data (`src/node_differential.rs`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
#[allow(unused_imports)]
use std::prelude::rust_2021::*;
use std::string::String;
use std::vec::Vec;
use std::{format, fs, vec};

use super::codec;

/// The Unicode version of the tables.
pub const UNICODE_VERSION: &str = "17.0.0";

/// The number of code points.
const N: usize = 0x11_0000;

/// The files read, with their sha256 as `tools/fetch_ucd.sh` pins them.
const SOURCES: &[(&str, &str)] = &[
    (
        "PropertyAliases.txt",
        "4441f573caf952ffece1d7c892e7715bd7136dfc26f96eb6f268bf1e474715fb",
    ),
    (
        "PropertyValueAliases.txt",
        "64e9a5f76f7a1e8b5a47d6a1f9a26522a251208f5276bdfa1559dac7cf2e827a",
    ),
    (
        "DerivedGeneralCategory.txt",
        "d62e5bab70ca74f099343f71224fa051cb1fdd61a1ab45c0488c44cfc0b6102e",
    ),
    (
        "Scripts.txt",
        "9f5e50d3abaee7d6ce09480f325c706f485ae3240912527e651954d2d6b035bf",
    ),
    (
        "ScriptExtensions.txt",
        "ec2107e58825a1586acee8e0911ce18260394ac8b87e535ca325f1ccbeb06bc6",
    ),
    (
        "PropList.txt",
        "130dcddcaadaf071008bdfce1e7743e04fdfbc910886f017d9f9ac931d8c64dd",
    ),
    (
        "DerivedCoreProperties.txt",
        "24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08",
    ),
    (
        "DerivedNormalizationProps.txt",
        "71fd6a206a2c0cdd41feb6b7f656aa31091db45e9cedc926985d718397f9e488",
    ),
    (
        "DerivedBinaryProperties.txt",
        "13dd09d35a9377e33eb388a01e6581d4bfec6b2685316078c341982fa444071a",
    ),
    (
        "emoji-data.txt",
        "2cb2bb9455cda83e8481541ecf5b6dfda66a3bb89efa3fa7c5297eccf607b72b",
    ),
    (
        "CaseFolding.txt",
        "ff8d8fefbf123574205085d6714c36149eb946d717a0c585c27f0f4ef58c4183",
    ),
    (
        "license.txt",
        "e7a93b009565cfce55919a381437ac4db883e9da2126fa28b91d12732bc53d96",
    ),
];

/// The files that hold binary properties, one `range ; name` per line.
const BINARY_FILES: &[&str] = &[
    "PropList.txt",
    "DerivedCoreProperties.txt",
    "DerivedNormalizationProps.txt",
    "DerivedBinaryProperties.txt",
    "emoji-data.txt",
];

/// ECMA-262 2026, §22.2.2.9.7, Table 65: the binary properties, each with
/// the aliases the table lists (and no others: `WSpace`, which
/// `PropertyAliases.txt` lists for White_Space, is not in it).
const TABLE_65: &[(&str, &[&str])] = &[
    ("ASCII", &[]),
    ("ASCII_Hex_Digit", &["AHex"]),
    ("Alphabetic", &["Alpha"]),
    ("Any", &[]),
    ("Assigned", &[]),
    ("Bidi_Control", &["Bidi_C"]),
    ("Bidi_Mirrored", &["Bidi_M"]),
    ("Case_Ignorable", &["CI"]),
    ("Cased", &[]),
    ("Changes_When_Casefolded", &["CWCF"]),
    ("Changes_When_Casemapped", &["CWCM"]),
    ("Changes_When_Lowercased", &["CWL"]),
    ("Changes_When_NFKC_Casefolded", &["CWKCF"]),
    ("Changes_When_Titlecased", &["CWT"]),
    ("Changes_When_Uppercased", &["CWU"]),
    ("Dash", &[]),
    ("Default_Ignorable_Code_Point", &["DI"]),
    ("Deprecated", &["Dep"]),
    ("Diacritic", &["Dia"]),
    ("Emoji", &[]),
    ("Emoji_Component", &["EComp"]),
    ("Emoji_Modifier", &["EMod"]),
    ("Emoji_Modifier_Base", &["EBase"]),
    ("Emoji_Presentation", &["EPres"]),
    ("Extended_Pictographic", &["ExtPict"]),
    ("Extender", &["Ext"]),
    ("Grapheme_Base", &["Gr_Base"]),
    ("Grapheme_Extend", &["Gr_Ext"]),
    ("Hex_Digit", &["Hex"]),
    ("IDS_Binary_Operator", &["IDSB"]),
    ("IDS_Trinary_Operator", &["IDST"]),
    ("ID_Continue", &["IDC"]),
    ("ID_Start", &["IDS"]),
    ("Ideographic", &["Ideo"]),
    ("Join_Control", &["Join_C"]),
    ("Logical_Order_Exception", &["LOE"]),
    ("Lowercase", &["Lower"]),
    ("Math", &[]),
    ("Noncharacter_Code_Point", &["NChar"]),
    ("Pattern_Syntax", &["Pat_Syn"]),
    ("Pattern_White_Space", &["Pat_WS"]),
    ("Quotation_Mark", &["QMark"]),
    ("Radical", &[]),
    ("Regional_Indicator", &["RI"]),
    ("Sentence_Terminal", &["STerm"]),
    ("Soft_Dotted", &["SD"]),
    ("Terminal_Punctuation", &["Term"]),
    ("Unified_Ideograph", &["UIdeo"]),
    ("Uppercase", &["Upper"]),
    ("Variation_Selector", &["VS"]),
    ("White_Space", &["space"]),
    ("XID_Continue", &["XIDC"]),
    ("XID_Start", &["XIDS"]),
];

/// What [`generate`] makes: the Rust source of `tables.rs`, and a report
/// of the tables' sizes.
#[derive(Debug)]
pub struct Generated {
    pub source: String,
    pub report: String,
}

// ---------------------------------------------------------------------------
// SHA-256 (FIPS 180-4), to check the pinned files with no dependency.

fn sha256(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bits = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bits.to_be_bytes());
    for block in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for (&k, &wi) in K.iter().zip(&w) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(k)
                .wrapping_add(wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    h.iter().fold(String::new(), |mut s, x| {
        let _ = write!(s, "{x:08x}");
        s
    })
}

// ---------------------------------------------------------------------------
// Sets of code points.

/// A set of code points, one bit each.
#[derive(Clone, PartialEq, Eq)]
struct Bits(Vec<u64>);

impl Bits {
    fn new() -> Self {
        Self(vec![0; N / 64])
    }

    fn set(&mut self, cp: u32) {
        self.0[cp as usize / 64] |= 1 << (cp % 64);
    }

    fn get(&self, cp: u32) -> bool {
        self.0[cp as usize / 64] & (1 << (cp % 64)) != 0
    }

    fn set_range(&mut self, lo: u32, hi: u32) {
        for cp in lo..=hi {
            self.set(cp);
        }
    }

    /// The intervals, sorted, disjoint and not adjacent.
    fn ranges(&self) -> Vec<(u32, u32)> {
        let mut out: Vec<(u32, u32)> = Vec::new();
        let mut start: Option<u32> = None;
        for cp in 0..N as u32 {
            match (self.get(cp), start) {
                (true, None) => start = Some(cp),
                (false, Some(s)) => {
                    out.push((s, cp - 1));
                    start = None;
                }
                _ => {}
            }
        }
        if let Some(s) = start {
            out.push((s, N as u32 - 1));
        }
        out
    }

    fn from_ranges(r: &[(u32, u32)]) -> Self {
        let mut b = Self::new();
        for &(lo, hi) in r {
            b.set_range(lo, hi);
        }
        b
    }

    fn count(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }
}

/// Encodes intervals (sorted, disjoint, not adjacent) as `codec.rs` reads
/// them.
fn encode(ranges: &[(u32, u32)]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut put = |mut v: u32| loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    };
    let mut next = 0;
    for &(lo, hi) in ranges {
        put(lo - next);
        put(hi - lo);
        next = hi + 1;
    }
    out
}

/// Decodes `bytes` with the engine's decoder and checks it gives exactly
/// `want`, at every code point; also the engine's `contains` around every
/// interval's ends. Returns the number of intervals.
fn check_table(what: &str, bytes: &[u8], want: &Bits) -> Result<usize, String> {
    let mut got = Vec::new();
    codec::decode(bytes, &mut got).ok_or_else(|| format!("{what}: does not decode"))?;
    for w in got.windows(2) {
        if w[0].1 + 1 >= w[1].0 {
            return Err(format!("{what}: intervals not sorted and apart: {w:?}"));
        }
    }
    if Bits::from_ranges(&got) != *want {
        return Err(format!(
            "{what}: decodes to other code points than the files give"
        ));
    }
    for &(lo, hi) in &got {
        for cp in [lo.saturating_sub(1), lo, hi, hi + 1] {
            if cp < N as u32 && codec::contains(bytes, cp) != want.get(cp) {
                return Err(format!("{what}: contains({cp:#X}) is wrong"));
            }
        }
    }
    Ok(got.len())
}

// ---------------------------------------------------------------------------
// Reading the files.

/// The fields of every data line of a UCD file: the text before any `#`,
/// split at `;` and trimmed, for each line that has some.
fn data_lines(text: &str) -> impl Iterator<Item = Vec<&str>> {
    text.lines().filter_map(|l| {
        let l = l.split('#').next().unwrap_or("").trim();
        (!l.is_empty()).then(|| l.split(';').map(str::trim).collect())
    })
}

fn hex(s: &str) -> Result<u32, String> {
    u32::from_str_radix(s, 16)
        .ok()
        .filter(|&v| v < N as u32)
        .ok_or_else(|| format!("not a code point: {s:?}"))
}

/// `0041..005A` or `0041`.
fn range(s: &str) -> Result<(u32, u32), String> {
    let (lo, hi) = match s.split_once("..") {
        Some((a, b)) => (hex(a)?, hex(b)?),
        None => (hex(s)?, hex(s)?),
    };
    if lo > hi {
        return Err(format!("range out of order: {s}"));
    }
    Ok((lo, hi))
}

/// A file's version and date lines, for the header.
fn header_lines(text: &str) -> (String, String) {
    let mut name = String::new();
    let mut date = String::new();
    for l in text.lines().take(12) {
        let l = l.trim_start_matches('#').trim();
        if name.is_empty() && l.ends_with(".txt") {
            name = l.to_string();
        } else if let Some(d) = l.strip_prefix("Date: ") {
            date = d.to_string();
        } else if let Some(v) = l.strip_prefix("Version: ") {
            name = format!("{name}, version {v}");
        }
    }
    (name, date)
}

/// A General_Category value of `PropertyValueAliases.txt`.
struct GcValue {
    aliases: Vec<String>,
    /// The leaf categories of a group, from its comment.
    members: Option<Vec<String>>,
}

// ---------------------------------------------------------------------------
// The generator.

/// Reads the files in `dir`, builds and checks every table, and returns the
/// source of `tables.rs`. `space` is the set behind `\s` (`src/set.rs`,
/// `SPACE`), checked against the files.
pub fn generate(dir: &Path, space: &[(u32, u32)]) -> Result<Generated, String> {
    let mut texts: BTreeMap<&str, String> = BTreeMap::new();
    let mut sources = String::new();
    for &(name, want) in SOURCES {
        let path = dir.join(name);
        let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let got = sha256(&bytes);
        if got != want {
            return Err(format!("{name}: sha256 {got}, pinned {want}"));
        }
        let text = String::from_utf8(bytes).map_err(|_| format!("{name}: not UTF-8"))?;
        let (version, date) = header_lines(&text);
        if name == "license.txt" {
            let _ = writeln!(sources, "//   {name}\n//     sha256 {got}");
        } else {
            let _ = writeln!(
                sources,
                "//   {name}: {version}, {date}\n//     sha256 {got}"
            );
        }
        texts.insert(name, text);
    }
    let text = |name: &str| texts.get(name).map(String::as_str).unwrap_or("");
    let mut report = String::new();

    // ---- PropertyValueAliases: General_Category and Script values ----
    let mut gc_values: Vec<GcValue> = Vec::new();
    let mut scripts: Vec<Vec<String>> = Vec::new();
    for line in text("PropertyValueAliases.txt").lines() {
        let (data, comment) = match line.split_once('#') {
            Some((d, c)) => (d, Some(c)),
            None => (line, None),
        };
        let f: Vec<&str> = data.split(';').map(str::trim).collect();
        match f.first().copied() {
            Some("gc") => {
                let aliases: Vec<String> = f[1..].iter().map(|s| s.to_string()).collect();
                let members = comment.map(|c| c.split('|').map(|s| s.trim().to_string()).collect());
                gc_values.push(GcValue { aliases, members });
            }
            Some("sc") => scripts.push(f[1..].iter().map(|s| s.to_string()).collect()),
            _ => {}
        }
    }
    let leaves: Vec<&GcValue> = gc_values.iter().filter(|v| v.members.is_none()).collect();
    let groups: Vec<&GcValue> = gc_values.iter().filter(|v| v.members.is_some()).collect();
    if leaves.len() != 30 || groups.len() != 8 {
        return Err(format!(
            "General_Category: {} leaves and {} groups, not 30 and 8",
            leaves.len(),
            groups.len()
        ));
    }
    let leaf_index = |short: &str| leaves.iter().position(|v| v.aliases[0] == short);
    let cn = leaf_index("Cn").ok_or("no Cn")?;
    let zs = leaf_index("Zs").ok_or("no Zs")?;
    let mut group_members: Vec<Vec<usize>> = Vec::new();
    for g in &groups {
        let mut m = Vec::new();
        for s in g.members.as_deref().unwrap_or(&[]) {
            m.push(leaf_index(s).ok_or_else(|| format!("group member {s} is no leaf"))?);
        }
        m.sort_unstable();
        group_members.push(m);
    }
    if scripts.len() > 255 {
        return Err("more than 255 scripts".into());
    }

    // ---- DerivedGeneralCategory: every code point's category, once ----
    let mut gc = vec![u8::MAX; N];
    for f in data_lines(text("DerivedGeneralCategory.txt")) {
        let (lo, hi) = range(f[0])?;
        let leaf = leaf_index(f[1]).ok_or_else(|| format!("unknown category {}", f[1]))?;
        for cp in lo..=hi {
            if gc[cp as usize] != u8::MAX {
                return Err(format!("{cp:#X} has two categories"));
            }
            gc[cp as usize] = leaf as u8;
        }
    }
    if let Some(cp) = gc.iter().position(|&g| g == u8::MAX) {
        return Err(format!("{cp:#X} has no category"));
    }

    // ---- Scripts: every code point's script, Unknown by default ----
    let script_by = |n: usize, name: &str| scripts.iter().position(|s| s[n] == name);
    let missing = |file: &str, want: &str| -> Result<(), String> {
        let line = format!("# @missing: 0000..10FFFF; {want}");
        if text(file).lines().any(|l| l.trim() == line) {
            Ok(())
        } else {
            Err(format!("{file}: no `{line}` line"))
        }
    };
    missing("Scripts.txt", "Unknown")?;
    let unknown = script_by(1, "Unknown").ok_or("no Unknown script")?;
    let mut sc = vec![unknown as u8; N];
    let mut sc_seen = Bits::new();
    for f in data_lines(text("Scripts.txt")) {
        let (lo, hi) = range(f[0])?;
        let s = script_by(1, f[1]).ok_or_else(|| format!("unknown script {}", f[1]))?;
        for cp in lo..=hi {
            if sc_seen.get(cp) {
                return Err(format!("{cp:#X} has two scripts"));
            }
            sc_seen.set(cp);
            sc[cp as usize] = s as u8;
        }
    }

    // ---- ScriptExtensions: the listed code points' extensions ----
    missing("ScriptExtensions.txt", "<script>")?;
    let mut scx: BTreeMap<u32, Vec<u8>> = BTreeMap::new();
    for f in data_lines(text("ScriptExtensions.txt")) {
        let (lo, hi) = range(f[0])?;
        let mut list = Vec::new();
        for name in f[1].split_whitespace() {
            let s = script_by(0, name).ok_or_else(|| format!("unknown script {name}"))?;
            list.push(s as u8);
        }
        for cp in lo..=hi {
            if scx.insert(cp, list.clone()).is_some() {
                return Err(format!("{cp:#X} listed twice in ScriptExtensions.txt"));
            }
        }
    }

    // ---- Binary properties ----
    if TABLE_65.len() != 53 {
        return Err("Table 65 has 53 rows".into());
    }
    let aliases_file: Vec<Vec<&str>> = data_lines(text("PropertyAliases.txt")).collect();
    let mut binary: Vec<Bits> = Vec::new();
    for &(name, aliases) in TABLE_65 {
        let bits = match name {
            "Any" => Bits::from_ranges(&[(0, N as u32 - 1)]),
            "ASCII" => Bits::from_ranges(&[(0, 0x7F)]),
            "Assigned" => {
                let mut b = Bits::new();
                for cp in 0..N as u32 {
                    if gc[cp as usize] as usize != cn {
                        b.set(cp);
                    }
                }
                b
            }
            _ => {
                // The property and each alias are one line of
                // PropertyAliases.txt.
                let row = aliases_file
                    .iter()
                    .find(|f| f.get(1) == Some(&name))
                    .ok_or_else(|| format!("{name} is not in PropertyAliases.txt"))?;
                for a in aliases {
                    if !row.contains(a) {
                        return Err(format!("{a} is not an alias of {name}"));
                    }
                }
                let mut b = Bits::new();
                let mut found_in = Vec::new();
                for file in BINARY_FILES {
                    let mut here = false;
                    for f in data_lines(text(file)) {
                        if f.len() == 2 && f[1] == name {
                            let (lo, hi) = range(f[0])?;
                            b.set_range(lo, hi);
                            here = true;
                        }
                    }
                    if here {
                        found_in.push(*file);
                    }
                }
                if found_in.len() != 1 || b.count() == 0 {
                    return Err(format!("{name}: found in {found_in:?}"));
                }
                b
            }
        };
        binary.push(bits);
    }
    let binary_index = |name: &str| TABLE_65.iter().position(|r| r.0 == name);

    // ---- CaseFolding: the C and S mappings ----
    let mut scf: BTreeMap<u32, u32> = BTreeMap::new();
    for f in data_lines(text("CaseFolding.txt")) {
        if f.len() < 3 || !matches!(f[1], "C" | "S") {
            continue;
        }
        let from = hex(f[0])?;
        let to: Vec<&str> = f[2].split_whitespace().collect();
        if to.len() != 1 {
            return Err(format!(
                "{from:#X}: a simple folding of {} code points",
                to.len()
            ));
        }
        let to = hex(to[0])?;
        if to == from || scf.insert(from, to).is_some() {
            return Err(format!("{from:#X}: folds to itself, or twice"));
        }
    }
    // Idempotent: no code point mapped to has a mapping of its own.
    for (&from, &to) in &scf {
        if scf.contains_key(&to) {
            return Err(format!("{from:#X} folds to {to:#X}, which folds again"));
        }
    }
    let mut deltas: Vec<i32> = scf
        .iter()
        .map(|(&from, &to)| to as i32 - from as i32)
        .collect::<BTreeSet<i32>>()
        .into_iter()
        .collect();
    deltas.sort_unstable();
    if deltas.len() >= 1 << codec::DELTA_BITS {
        return Err(format!("{} distinct folding deltas", deltas.len()));
    }
    let delta_index = |from: u32, to: u32| -> u32 {
        deltas
            .binary_search(&(to as i32 - from as i32))
            .map_or(u32::MAX, |i| i as u32)
    };
    let fold: Vec<u32> = scf
        .iter()
        .map(|(&from, &to)| (from << codec::DELTA_BITS) | delta_index(from, to))
        .collect();
    let mut fold_inverse: Vec<u32> = scf
        .iter()
        .map(|(&from, &to)| (to << codec::DELTA_BITS) | delta_index(from, to))
        .collect();
    fold_inverse.sort_unstable();

    // ---- The checks ----
    // The leaves partition the code points; each leaf's table.
    let mut leaf_bits: Vec<Bits> = (0..leaves.len()).map(|_| Bits::new()).collect();
    for cp in 0..N as u32 {
        leaf_bits[gc[cp as usize] as usize].set(cp);
    }
    let leaf_tables: Vec<Vec<u8>> = leaf_bits.iter().map(|b| encode(&b.ranges())).collect();
    let mut ranges_total = 0;
    let mut bytes_total = 0;
    let mut line = |report: &mut String, what: &str, ranges: usize, bytes: usize| {
        ranges_total += ranges;
        bytes_total += bytes;
        let _ = writeln!(report, "  {what:<40} {ranges:>6} ranges {bytes:>7} bytes");
    };
    let _ = writeln!(report, "General_Category (30 leaves; groups are unions):");
    for (i, t) in leaf_tables.iter().enumerate() {
        let n = check_table(&leaves[i].aliases[0], t, &leaf_bits[i])?;
        line(&mut report, &leaves[i].aliases[0], n, t.len());
    }
    // Each group, as the engine makes it (the union of its leaves'
    // decoded tables), is the code points of those categories.
    for (g, members) in groups.iter().zip(&group_members) {
        let mut want = Bits::new();
        for cp in 0..N as u32 {
            if members.contains(&(gc[cp as usize] as usize)) {
                want.set(cp);
            }
        }
        let mut got = Vec::new();
        for &m in members {
            codec::decode(&leaf_tables[m], &mut got).ok_or("a leaf does not decode")?;
        }
        if Bits::from_ranges(&got) != want {
            return Err(format!(
                "group {} is not the union of its leaves",
                g.aliases[0]
            ));
        }
    }
    let _ = writeln!(report, "Script:");
    let mut script_tables = Vec::new();
    let mut script_bits = Vec::new();
    for (i, s) in scripts.iter().enumerate() {
        let mut b = Bits::new();
        for cp in 0..N as u32 {
            if sc[cp as usize] as usize == i {
                b.set(cp);
            }
        }
        let t = encode(&b.ranges());
        let n = check_table(&s[1], &t, &b)?;
        line(&mut report, &s[1], n, t.len());
        script_tables.push(t);
        script_bits.push(b);
    }
    // Script_Extensions: the listed code points, and per script those
    // listed with it; the engine's formula against each code point's
    // extensions.
    let mut listed = Bits::new();
    let mut added: Vec<Bits> = (0..scripts.len()).map(|_| Bits::new()).collect();
    for (&cp, list) in &scx {
        listed.set(cp);
        for &s in list {
            added[s as usize].set(cp);
        }
    }
    let listed_table = encode(&listed.ranges());
    let _ = writeln!(report, "Script_Extensions (Script, less the listed, plus):");
    let n = check_table("listed", &listed_table, &listed)?;
    line(
        &mut report,
        "(listed in ScriptExtensions.txt)",
        n,
        listed_table.len(),
    );
    let mut added_tables = Vec::new();
    for (i, s) in scripts.iter().enumerate() {
        let t = encode(&added[i].ranges());
        let n = check_table(&s[1], &t, &added[i])?;
        if n > 0 {
            line(&mut report, &s[1], n, t.len());
        }
        let mut want = Bits::new();
        for cp in 0..N as u32 {
            let has = match scx.get(&cp) {
                Some(list) => list.contains(&(i as u8)),
                None => sc[cp as usize] as usize == i,
            };
            if has {
                want.set(cp);
            }
        }
        let mut got = Bits::new();
        for ((g, &s), (&l, &a)) in got
            .0
            .iter_mut()
            .zip(&script_bits[i].0)
            .zip(listed.0.iter().zip(&added[i].0))
        {
            *g = (s & !l) | a;
        }
        if got != want {
            return Err(format!("Script_Extensions={}: the formula is wrong", s[1]));
        }
        added_tables.push(t);
    }
    let _ = writeln!(report, "Binary properties (Table 65):");
    let mut binary_tables = Vec::new();
    for (i, &(name, _)) in TABLE_65.iter().enumerate() {
        let t = encode(&binary[i].ranges());
        let n = check_table(name, &t, &binary[i])?;
        line(&mut report, name, n, t.len());
        binary_tables.push(t);
    }
    // Simple case folding, with the engine's lookups, at every code point.
    let mut preimages: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (&from, &to) in &scf {
        preimages.entry(to).or_default().push(from);
    }
    for cp in 0..N as u32 {
        let want = scf.get(&cp).copied().unwrap_or(cp);
        if codec::fold(&fold, &deltas, cp) != want {
            return Err(format!("simple folding of {cp:#X}"));
        }
        let mut got: Vec<u32> = codec::entries(&fold_inverse, cp, cp)
            .iter()
            .map(|&e| codec::other(e, &deltas, true).unwrap_or(u32::MAX))
            .collect();
        got.sort_unstable();
        if got.as_slice() != preimages.get(&cp).map_or(&[][..], Vec::as_slice) {
            return Err(format!("the code points folding to {cp:#X}"));
        }
    }
    // `\s`: WhiteSpace (TAB, VT, FF, ZWNBSP and Zs) and LineTerminator (LF,
    // CR, LS, PS), ECMA-262 §12.2 and §12.3.
    let mut want_space = leaf_bits[zs].clone();
    for cp in [0x09, 0x0B, 0x0C, 0xFEFF, 0x0A, 0x0D, 0x2028, 0x2029] {
        want_space.set(cp);
    }
    if Bits::from_ranges(space) != want_space {
        return Err(format!(
            "src/set.rs's SPACE is not WhiteSpace and LineTerminator with Zs from \
             DerivedGeneralCategory.txt: {:X?}",
            want_space.ranges()
        ));
    }
    let _ = writeln!(
        report,
        "In all: {ranges_total} ranges, {bytes_total} bytes of property tables; \
         simple case folding: {} mappings, {} deltas, {} bytes in two tables",
        fold.len(),
        deltas.len(),
        8 * fold.len() + 4 * deltas.len()
    );

    // ---- The names ----
    let mut gc_names: Vec<(String, u8)> = Vec::new();
    for (i, v) in leaves.iter().enumerate() {
        gc_names.extend(v.aliases.iter().map(|a| (a.clone(), i as u8)));
    }
    for (i, v) in groups.iter().enumerate() {
        gc_names.extend(v.aliases.iter().map(|a| (a.clone(), (30 + i) as u8)));
    }
    let mut script_names: Vec<(String, u8)> = Vec::new();
    for (i, s) in scripts.iter().enumerate() {
        script_names.extend(s.iter().map(|a| (a.clone(), i as u8)));
    }
    let mut binary_names: Vec<(String, u8)> = Vec::new();
    for (i, &(name, aliases)) in TABLE_65.iter().enumerate() {
        binary_names.push((name.to_string(), i as u8));
        binary_names.extend(aliases.iter().map(|a| (a.to_string(), i as u8)));
    }
    for (what, names) in [
        ("General_Category", &mut gc_names),
        ("Script", &mut script_names),
        ("binary", &mut binary_names),
    ] {
        // A value whose alias is spelled as its name (`sc ; Ahom ; Ahom`)
        // has it once.
        names.sort();
        names.dedup();
        for w in names.windows(2) {
            if w[0].0 == w[1].0 {
                return Err(format!("{what}: the name {} twice", w[0].0));
            }
        }
    }

    // ---- The source ----
    let mut s = String::new();
    let license = text("license.txt");
    let _ = writeln!(
        s,
        "// @generated by tools/ucd-gen from the Unicode Character Database {UNICODE_VERSION}.\n\
         // Do not edit: regenerate with\n\
         //   cargo run --release --manifest-path tools/ucd-gen/Cargo.toml\n\
         // (`--check` compares this file with what the files give, as the engine's\n\
         // tests do when the files are present).\n\
         //\n\
         // These tables are derived from Unicode data files, under the Unicode\n\
         // License v3 (`LICENSE-UNICODE`), whose copyright and permission notice\n\
         // follows:\n\
         //"
    );
    for l in license.lines() {
        if l.is_empty() {
            let _ = writeln!(s, "//");
        } else {
            let _ = writeln!(s, "// {l}");
        }
    }
    let _ = writeln!(
        s,
        "//\n// The files read, as `tools/fetch_ucd.sh` pins them:"
    );
    s.push_str(&sources);
    let _ = writeln!(
        s,
        "//\n// The encoding is `codec.rs`'s; the tables' use is `mod.rs`'s.\n"
    );
    let _ = writeln!(
        s,
        "/// The Unicode version of these tables.\n\
         pub(crate) const UNICODE_VERSION: &str = \"{UNICODE_VERSION}\";\n"
    );
    let _ = writeln!(
        s,
        "/// The 30 leaf General_Category values, in `PropertyValueAliases.txt`'s\n\
         /// order: their code points (`codec.rs`).\n\
         pub(crate) static GC_LEAVES: [&[u8]; {}] = [",
        leaf_tables.len()
    );
    for (v, t) in leaves.iter().zip(&leaf_tables) {
        let _ = writeln!(s, "    // {}", v.aliases.join(", "));
        let _ = writeln!(s, "    {},", byte_string(t, 4));
    }
    let _ = writeln!(s, "];\n");
    let _ = writeln!(
        s,
        "/// The 8 grouped General_Category values: the indices of their leaves in\n\
         /// [`GC_LEAVES`].\n\
         pub(crate) static GC_GROUPS: [&[u8]; {}] = [",
        group_members.len()
    );
    for (g, m) in groups.iter().zip(&group_members) {
        let list: Vec<String> = m.iter().map(|x| x.to_string()).collect();
        let _ = writeln!(s, "    &[{}], // {}", list.join(", "), g.aliases.join(", "));
    }
    let _ = writeln!(s, "];\n");
    write_names(
        &mut s,
        "GC_NAMES",
        "Every General_Category value and alias, sorted: an index into\n\
         /// [`GC_LEAVES`], or 30 plus one into [`GC_GROUPS`].",
        &gc_names,
    );
    let _ = writeln!(
        s,
        "/// The {} Script values, in `PropertyValueAliases.txt`'s order: the code\n\
         /// points of each (`codec.rs`).\n\
         pub(crate) static SCRIPTS: [&[u8]; {}] = [",
        scripts.len(),
        scripts.len()
    );
    for (v, t) in scripts.iter().zip(&script_tables) {
        let _ = writeln!(s, "    // {}", v.join(", "));
        let _ = writeln!(s, "    {},", byte_string(t, 4));
    }
    let _ = writeln!(s, "];\n");
    write_names(
        &mut s,
        "SCRIPT_NAMES",
        "Every Script value and alias, sorted: an index into [`SCRIPTS`] (and\n\
         /// [`SCX_ADDED`]); Script_Extensions takes the same values.",
        &script_names,
    );
    let _ = writeln!(
        s,
        "/// The code points `ScriptExtensions.txt` lists. Script_Extensions of a\n\
         /// script is its [`SCRIPTS`] entry less these, plus its [`SCX_ADDED`] entry.\n\
         pub(crate) static SCX_LISTED: &[u8] =\n    {};\n",
        byte_string(&listed_table, 4)
    );
    let _ = writeln!(
        s,
        "/// Per script, the code points `ScriptExtensions.txt` lists with it.\n\
         pub(crate) static SCX_ADDED: [&[u8]; {}] = [",
        added_tables.len()
    );
    for (v, t) in scripts.iter().zip(&added_tables) {
        if t.is_empty() {
            let _ = writeln!(s, "    b\"\", // {}", v[0]);
        } else {
            let _ = writeln!(s, "    // {}", v[0]);
            let _ = writeln!(s, "    {},", byte_string(t, 4));
        }
    }
    let _ = writeln!(s, "];\n");
    let _ = writeln!(
        s,
        "/// The binary properties of ECMA-262's Table 65, in its order: their code\n\
         /// points (`codec.rs`).\n\
         pub(crate) static BINARY: [&[u8]; {}] = [",
        binary_tables.len()
    );
    for (&(name, _), t) in TABLE_65.iter().zip(&binary_tables) {
        let _ = writeln!(s, "    // {name}");
        let _ = writeln!(s, "    {},", byte_string(t, 4));
    }
    let _ = writeln!(s, "];\n");
    write_names(
        &mut s,
        "BINARY_NAMES",
        "Every binary property name and alias of Table 65, sorted: an index into\n\
         /// [`BINARY`].",
        &binary_names,
    );
    for (konst, name) in [("ID_START", "ID_Start"), ("ID_CONTINUE", "ID_Continue")] {
        let _ = writeln!(
            s,
            "/// The index of {name} in [`BINARY`].\n\
             pub(crate) const {konst}: usize = {};\n",
            binary_index(name).ok_or("no ID_Start or ID_Continue")?
        );
    }
    let _ = writeln!(
        s,
        "/// The distinct deltas of simple case folding (the code point mapped to\n\
         /// minus the one mapped), sorted.\n\
         pub(crate) static FOLD_DELTAS: [i32; {}] = [",
        deltas.len()
    );
    write_numbers(&mut s, deltas.iter().map(|d| d.to_string()));
    let _ = writeln!(s, "];\n");
    for (name, doc, table) in [
        (
            "FOLD",
            "Simple case folding (CaseFolding.txt, C and S): per code point with\n\
             /// a mapping, sorted, the code point shifted left by\n\
             /// `codec::DELTA_BITS` with the index of its delta in [`FOLD_DELTAS`].",
            &fold,
        ),
        (
            "FOLD_INVERSE",
            "The same mappings keyed by the code point mapped to, sorted: the\n\
             /// mapped code point is the key less the delta.",
            &fold_inverse,
        ),
    ] {
        let _ = writeln!(
            s,
            "/// {doc}\npub(crate) static {name}: [u32; {}] = [",
            table.len()
        );
        write_numbers(&mut s, table.iter().map(|e| format!("{e:#010X}")));
        let _ = writeln!(s, "];\n");
    }
    // One newline at the end.
    while s.ends_with("\n\n") {
        s.pop();
    }
    Ok(Generated { source: s, report })
}

/// A byte-string literal of `bytes`, cut into lines with `\` continuations
/// (which skip the next line's indentation, so no raw space is ever
/// written: a space is `\x20`).
fn byte_string(bytes: &[u8], indent: usize) -> String {
    let mut out = String::from("b\"");
    let mut col = indent + 2;
    for &b in bytes {
        let piece = match b {
            b'"' => "\\\"".to_string(),
            b'\\' => "\\\\".to_string(),
            0x21..=0x7E => (b as char).to_string(),
            _ => format!("\\x{b:02X}"),
        };
        if col + piece.len() > 98 {
            out.push_str("\\\n");
            out.push_str(&" ".repeat(indent + 2));
            col = indent + 2;
        }
        col += piece.len();
        out.push_str(&piece);
    }
    out.push('"');
    out
}

/// A sorted name table.
fn write_names(s: &mut String, name: &str, doc: &str, names: &[(String, u8)]) {
    let _ = writeln!(
        s,
        "/// {doc}\npub(crate) static {name}: [(&str, u8); {}] = [",
        names.len()
    );
    for (n, i) in names {
        let _ = writeln!(s, "    (\"{n}\", {i}),");
    }
    let _ = writeln!(s, "];\n");
}

/// Numbers, several to a line.
fn write_numbers(s: &mut String, items: impl Iterator<Item = String>) {
    let mut line = String::new();
    for x in items {
        if line.len() + x.len() + 2 > 96 {
            let _ = writeln!(s, "   {line}");
            line.clear();
        }
        line.push(' ');
        line.push_str(&x);
        line.push(',');
    }
    if !line.is_empty() {
        let _ = writeln!(s, "   {line}");
    }
}
