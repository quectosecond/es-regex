//! The bounded backreference class: its refusals, the product's verdicts
//! against the reference matcher on every short string, its invariants,
//! its limits, and the step bound on adversarial patterns of the class.

use super::*;
use crate::common::big_stack;
use crate::pikevm::Steps;
use crate::reference::Reference;
use crate::{Backreference as Why, Error, ErrorKind, Options, Regex};
use alloc::format;
use alloc::string::String;
use std::println;

const AB: &[char] = &['a', 'b'];
const ABC: &[char] = &['a', 'b', 'c'];

fn options(flags: &str) -> Options {
    let mut o = Options::new();
    o.ignore_case = flags.contains('i');
    o.multiline = flags.contains('m');
    o.dot_all = flags.contains('s');
    o
}

fn compile(p: &str, flags: &str) -> Regex {
    Regex::with_options(p, &options(flags)).unwrap_or_else(|e| panic!("{p:?} /{flags}: {e}"))
}

/// Every string over `alphabet` of at most `len` code points.
fn strings(alphabet: &[char], len: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut last = vec![String::new()];
    for _ in 0..len {
        let mut next = Vec::new();
        for s in &last {
            for &c in alphabet {
                let mut t = s.clone();
                t.push(c);
                next.push(t);
            }
        }
        all.extend(next.iter().cloned());
        last = next;
    }
    all
}

/// The product's every rung against the reference matcher on every string
/// over `alphabet` up to `len`, with the product's invariants and the step
/// bound; returns the number of cases and of matches.
fn agree(p: &str, flags: &str, alphabet: &[char], len: usize) -> (usize, usize) {
    let o = options(flags);
    let r = compile(p, flags);
    r.ir.check_product_invariants(p.len());
    let f = Reference::new(p, &o).unwrap();
    let (mut cases, mut matched) = (0, 0);
    for s in strings(alphabet, len) {
        let want = f
            .is_match(&s, 2_000_000)
            .unwrap_or_else(|| panic!("{p:?} on {s:?}: undecided"));
        let mut steps = Steps::default();
        let got = r.run_l3(&s, &mut steps);
        assert_eq!(
            got, want,
            "{p:?} /{flags} on {s:?}: L3 {got}, the reference {want}"
        );
        assert_eq!(r.is_match(&s), want, "{p:?} /{flags} on {s:?}: the plan");
        let bound = r.l3_bound(s.chars().count() as u64);
        assert!(
            steps.0 <= bound,
            "{p:?} on {s:?}: {} steps over {bound}",
            steps.0
        );
        cases += 1;
        matched += usize::from(want);
    }
    (cases, matched)
}

/// The cases of `ARCHITECTURE.md`, "Backreferences": each excluded case
/// is refused, with the condition it fails, though the reference matcher
/// decides them (and shows why the set semantics would be wrong).
#[test]
fn the_hard_cases_are_refused() {
    let cases: &[(&str, Why, &str, bool)] = &[
        // A group in a quantifier is reset at each iteration.
        (r"^(?:(a)|b)*\1$", Why::GroupInQuantifier, "ab", true),
        // An empty iteration past the minimum is rejected.
        (r"^(?:(b)|)*\1$", Why::GroupInQuantifier, "b", false),
        // A group in a lookahead keeps its first success.
        (r"^(?=(a|ab))\1b$", Why::GroupInLookaround, "ab", true),
        (r"^(?=(ab|a))\1b$", Why::GroupInLookaround, "ab", false),
        // A backreference in a lookaround reads a value, not a position.
        (r"^(a|b)(?=\1)", Why::InLookaround, "aa", true),
        // In a lookbehind the body is matched right to left: `\1` written
        // before `(a)` reads it.
        (r"(?<=\1(a))b", Why::InLookaround, "aab", true),
        (r"^(?:(a)|b)(?<=\1)$", Why::InLookaround, "a", true),
        (r"(a*)\1", Why::GroupNotFinite, "aa", true),
        (r"(?<n>[ab]+)-\k<n>", Why::GroupNotFinite, "ab-ab", true),
        (r"((?:a|b){2,})\1", Why::GroupNotFinite, "abab", true),
        // A `\k<name>` reads every group of its name.
        (
            r"(?:(?<n>a)|(?<n>b)*)\k<n>",
            Why::GroupInQuantifier,
            "aa",
            true,
        ),
    ];
    big_stack(move || {
        for &(p, why, s, want) in cases {
            let e = Regex::new(p).unwrap_err();
            assert_eq!(e.kind(), ErrorKind::Backreference(why), "{p:?}: {e}");
            assert!(e.kind().is_backreference() && !e.kind().is_limit());
            assert!(format!("{e}").contains(why.reason()), "{p:?}: {e}");
            let f = Reference::new(p, &Options::new()).unwrap();
            assert_eq!(f.is_match(s, 1_000_000), Some(want), "{p:?} on {s:?}");
        }
    });
}

/// Hand-written patterns of the class, every rung against the reference
/// on every short string: unset groups (an alternative not taken, a
/// forward reference, a backreference inside its own group), `\k` over
/// duplicate names, `i` at the backreference and at the group, nested
/// groups, lookarounds beside them, backreferences in quantifiers.
#[test]
fn the_class_agrees_with_the_reference() {
    const CASES: &[(&str, &str, &[char], usize)] = &[
        (r"^(a|b)\1$", "", AB, 4),
        (r"(a|b)\1", "", ABC, 4),
        (r"^(['\x22])[a-c]*\1$", "", &['a', '\'', '"'], 5),
        (r"^(?:(a)|b)\1$", "", AB, 3),
        (r"^(?:(a)|(b))\1\2$", "", AB, 3),
        (r"^\1(a)$", "", AB, 3),
        (r"^(a\1)$", "", AB, 3),
        (r"^(a\1b)\1$", "", AB, 5),
        (r"^((a|b)\2)\1$", "", AB, 6),
        (r"^((a|b)c)\2\1$", "", ABC, 6),
        (r"^(a|b)(?:x\1)*$", "", &['a', 'b', 'x'], 5),
        (r"^(a|b)\1{2,3}$", "", AB, 5),
        (r"^(?:(?<n>a)|(?<n>b))\k<n>$", "", AB, 3),
        (r"^(?:(?<n>a)|(?<n>b)|c)\k<n>$", "", ABC, 3),
        (r"^(?:(?<n>ab?)|(?<n>b))-\k<n>$", "", &['a', 'b', '-'], 6),
        (r"^\k<n>(?:(?<n>a)|(?<n>b))\k<n>$", "", AB, 3),
        (r"^(a)(?i:\1)$", "", &['a', 'A'], 3),
        (r"^(?i:(a))\1$", "", &['a', 'A'], 3),
        (r"^(a)\1$", "i", &['a', 'A'], 3),
        (r"^(?-i:(a))\1$", "i", &['a', 'A'], 3),
        (r"^(k)\1$", "i", &['k', 'K', '\u{212A}'], 3),
        (r"^(s|\u{17F})(?i:\1)$", "", &['s', 'S', '\u{17F}'], 3),
        (r"^(a|b)(?=b)\1?", "", AB, 3),
        (r"(?<=a)(b|c)\1", "", ABC, 4),
        (r"^(\b|a)\1$", "", AB, 3),
        (r"^(a|)\1b$", "", AB, 3),
        (r"^(?:(a)|b)(?:\1|c)$", "", ABC, 3),
        (r"^(a{0,2})\1$", "", AB, 5),
        (r"^(?:(a)|(b))(?:\1\2)$", "", AB, 3),
        (r"^((?:a|b){2})\1$", "", AB, 5),
        (r"(a)|\1b", "", AB, 3),
        // Backreferences that can read no group match the empty string,
        // whatever their groups (the maintainer, 2026-11-08): forward
        // references to groups in quantifiers or of infinite languages,
        // references inside their own group in a loop, from another
        // alternative inside a loop, and inside lookarounds.
        (r"^\1(a)*b$", "", AB, 4),
        (r"^\1(a+)$", "", AB, 3),
        (r"^(?:a\1|(b))*$", "", ABC, 3),
        (r"^(a\1)*$", "", AB, 4),
        (r"^(?=\1(a))a$", "", AB, 2),
        (r"^(?!(a)|\1b)", "", AB, 3),
        (r"(?<=(a)\1)b", "", AB, 3),
        (r"^(?:(?<n>a)|b)\k<n>(?<m>c)*$", "", ABC, 4),
        // Groups under `?`, `{0,1}`, `{1}` and `{0}`.
        (r#"^(['"])?[a-c]*\1$"#, "", &['a', '\'', '"'], 4),
        (r"^(?:(a)|b)?\1$", "", AB, 3),
        (r"^((a)?b)?\2\1$", "", AB, 5),
        (r"^(a|)?\1b$", "", AB, 3),
        (r"^(a){0}(b)?\1\2$", "", AB, 3),
        (r"^(?<n>a)?(?:b\k<n>){1}$", "", AB, 3),
        (r"^(a){0,1}\1b$", "", AB, 4),
        (r"^(?i:(a)?)\1$", "", &['a', 'A'], 3),
    ];
    big_stack(move || {
        let (mut cases_n, mut matched) = (0, 0);
        for &(p, flags, alphabet, len) in CASES {
            let (c, m) = agree(p, flags, alphabet, len);
            assert!(
                m > 0 && m < c,
                "{p:?}: {m} of {c} match: both verdicts expected"
            );
            cases_n += c;
            matched += m;
        }
        println!("the class against the reference: {cases_n} cases, {matched} matching");
    });
}

/// The step bound on adversarial patterns of the class: many values, loops
/// around backreferences, nested and duplicate groups, lookarounds beside
/// them, `i`; the product's every pass and main pass on L3 within
/// 4·(k + 1)·(E' + 1)·(n + 1) for E' the product's expanded size, and the
/// plan within (k + 1)·(n + 1) table steps where it runs entirely on L1.
#[test]
fn the_step_bound_holds_on_adversarial_patterns() {
    let cases: &[(&str, &str, &str, usize)] = &[
        (r"^(a|b|c|d|e|f|g|h)\1{0,50}x", "", "a", 3_000),
        (r"(a|aa|aaa|aaaa)(?:\1|b)*c", "", "a", 3_000),
        (r"([a-z]{2})(?:.*\1){5}", "", "ab", 1_000),
        (r"(a|b)(c|d)(e|f)(g|h)(i|j)\1\2\3\4\5", "", "acegi", 3_000),
        (
            r"(?:(?<n>a{1,3})|(?<n>b{1,3}))(?:\k<n>-)*$",
            "",
            "aa-",
            3_000,
        ),
        (r"([a-z])\1+", "i", "aA", 3_000),
        (
            r"^(?=a)(a|b)(?!x)\1(?<=a.)(c|d)\2(?:\1|\2)*$",
            "",
            "ac",
            3_000,
        ),
        (r"((a|b)\2)(?:\1|(?<=\w)\2)*y", "", "ab", 3_000),
        (r"(?:(a)|b|(c))(?:\1\2|.)*\2\1", "s", "ab\n", 3_000),
        (r"(\b|\B|a)(?:\1.)*z", "m", "a\n", 3_000),
    ];
    let mut worst = 0f64;
    for &(p, flags, chunk, n) in cases {
        let r = compile(p, flags);
        r.ir.check_product_invariants(p.len());
        assert!(r.ir.expanded_size <= Options::new().max_backref_product);
        let s: String = chunk.chars().cycle().take(n).collect();
        for len in [0, 1, 7, 64, 65, n / 2, n] {
            let s: String = s.chars().take(len).collect();
            let n = s.chars().count() as u64;
            let mut steps = Steps::default();
            let v = r.run_l3(&s, &mut steps);
            let bound = r.l3_bound(n);
            assert!(
                steps.0 <= bound,
                "{p:?} on {n} code points: {} > {bound}",
                steps.0
            );
            worst = worst.max(steps.0 as f64 / bound as f64);
            assert_eq!(r.is_match(&s), v, "{p:?} on {n}: the plan against L3");
            let mut planned = Steps::default();
            if let Some((pv, all_l1)) = r.run_looks(&s, &mut planned) {
                assert_eq!(pv, v);
                let k = u64::from(r.ir.lookarounds);
                assert!(!all_l1 || planned.0 <= (k + 1) * (n + 1));
            }
        }
    }
    println!("the class's adversarial patterns: L3 at most {worst:.3} of the bound");
    assert!(worst <= 1.0);
}

/// Each limit of the product refuses with its own error, and as soon as
/// its running count passes it: the least limit that compiles a pattern
/// compiles it, one less refuses it.
#[test]
fn each_limit_refuses_with_its_error() {
    let o = Options::new();
    // The values: [ab]{10} has 1,024 strings, [ab]{11} 2,048.
    assert!(Regex::new(r"([ab]{10})\1").is_ok());
    assert_eq!(
        Regex::new(r"([ab]{11})\1").unwrap_err().kind(),
        ErrorKind::TooManyBackrefValues { max: 1_024 }
    );
    let mut small = o.clone();
    small.max_backref_values = 1_023;
    let e = Regex::with_options(r"x([ab]{10})\1", &small).unwrap_err();
    assert_eq!(e.kind(), ErrorKind::TooManyBackrefValues { max: 1_023 });
    assert_eq!(e.span(), 11..13);
    assert!(e.kind().is_limit() && !e.kind().is_backreference());
    // Under `i`, a backreference read inside another group counts each set
    // four times its size, the most a case closure can hold.
    small.max_backref_values = 8;
    assert!(Regex::with_options(r"([ab])(\1)\2", &small).is_ok());
    assert_eq!(
        Regex::with_options(r"([ab])((?i:\1))\2", &small)
            .unwrap_err()
            .kind(),
        ErrorKind::TooManyBackrefValues { max: 8 }
    );
    // The work and the product: the least limit that compiles the pattern.
    for p in [
        r"(a|b)(c|d)\1\2",
        r"(?:(?<n>a)|(?<n>bc))(?=x)\k<n>",
        r"([a-c]{2})\1",
    ] {
        for which in 0..2 {
            let set = |o: &mut Options, v: u32| {
                if which == 0 {
                    o.max_backref_work = v;
                } else {
                    o.max_backref_product = v;
                }
            };
            let (mut lo, mut hi) = (0u32, 1u32 << 20);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let mut t = o.clone();
                set(&mut t, mid);
                if Regex::with_options(p, &t).is_ok() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            assert!(lo > 0, "{p:?}");
            let mut t = o.clone();
            set(&mut t, lo - 1);
            let e = Regex::with_options(p, &t).unwrap_err();
            let want = if which == 0 {
                ErrorKind::BackrefWorkTooLarge { max: lo - 1 }
            } else {
                ErrorKind::BackrefProductTooLarge { max: lo - 1 }
            };
            assert_eq!(e.kind(), want, "{p:?}");
            assert!(e.kind().is_limit());
            set(&mut t, lo);
            let r = Regex::with_options(p, &t).unwrap();
            if which == 1 {
                // E' is within the limit that admits it.
                assert!(r.ir.expanded_size <= lo, "{p:?}");
            }
        }
    }
}

/// Patterns whose product would be huge are refused quickly, and nothing
/// panics or runs without bound: two groups of 676 values alive together,
/// many backreferences over many groups of one name, deep nesting.
#[test]
fn large_products_are_refused_quickly() {
    let t = std::time::Instant::now();
    let e = Regex::new(r"([a-z]{2})([a-z]{2})\1\2").unwrap_err();
    assert_eq!(e.kind(), ErrorKind::BackrefProductTooLarge { max: 100_000 });
    // Many groups of one name and many references to it.
    let alts: Vec<String> = (0..2_000).map(|i| format!("(?<n>x{i})")).collect();
    let p = format!("(?:{}){}", alts.join("|"), r"\k<n>".repeat(2_000));
    let e = Regex::new(&p).unwrap_err();
    assert!(e.kind().is_limit(), "{e}");
    // Nesting: group inside group, each read after.
    let mut p = String::new();
    for _ in 0..300 {
        p.push('(');
    }
    p.push('a');
    for i in (1..=300).rev() {
        p.push_str(&format!(")\\{i}"));
    }
    match Regex::new(&p) {
        Ok(r) => r.ir.check_product_invariants(p.len()),
        Err(e) => assert!(e.kind().is_limit(), "{e}"),
    }
    let took = t.elapsed();
    println!("large products refused in {took:?}");
    assert!(took.as_secs() < 20, "{took:?}");
}

/// [`MAX_FOLD_CLASS`]: no class of simple case folding holds more code
/// points, and one holds that many, by the generated tables.
#[test]
fn the_largest_folding_class() {
    use crate::unicode::codec;
    let (fold, deltas) = crate::unicode::fold_tables();
    let mut classes: BTreeMap<u32, u64> = BTreeMap::new();
    for &e in fold {
        let target = codec::other(e, deltas, false).unwrap();
        *classes.entry(target).or_insert(1) += 1;
    }
    let largest = classes.values().copied().max().unwrap();
    assert_eq!(largest, MAX_FOLD_CLASS);
    // And the closure of one code point is its class.
    let mut w = 0;
    let c = unicode::case_closure(&CodePointSet::from_ranges(&[(0x398, 0x398)]), &mut w);
    assert_eq!(set_size(c.ranges()), MAX_FOLD_CLASS);
}

/// The product's own rules: a group no backreference can read is not
/// carried, outputs ending alike merge, lookaround copies share their
/// index, and Σ_{t=min}^{max} b^t saturates.
#[test]
fn the_product_as_built() {
    // Forward, inside and other-alternative references read nothing.
    for p in [r"\1(a)", r"(a\1)", r"(a)|\1", r"(?:(a)|b\1)c"] {
        let r = compile(p, "");
        let s = r.backrefs.unwrap();
        assert_eq!((s.groups, s.unset), (0, 1), "{p:?}");
    }
    // Two values, then a context that forgets the group once its last
    // reader is behind: the tail after it is built once, not per value.
    let r = compile(r"^(a|b)\1(?:cdefgh){3}$", "");
    let s = r.backrefs.unwrap();
    assert_eq!((s.groups, s.values), (1, 2));
    assert!(r.ir.expanded_size < 2 * 22 + 20, "{}", r.ir.expanded_size);
    // A lookaround after the group is copied per value, under one index.
    let r = compile(r"(a|b)(?=.c)\1", "");
    assert_eq!(r.ir.lookarounds, 1);
    let looks =
        r.ir.nodes
            .iter()
            .filter(|n| matches!(n.kind, IrKind::Look { .. }))
            .count();
    assert_eq!(looks, 2);
    r.ir.check_product_invariants(14);
    assert!(r.is_match("aac") && r.is_match("xbbc") && !r.is_match("abc"));
    // Saturation.
    assert_eq!(powers(0, 0, 5), 1);
    assert_eq!(powers(0, 1, 5), 0);
    assert_eq!(powers(1, 2, 5), 4);
    assert_eq!(powers(2, 0, 3), 15);
    assert_eq!(powers(3, 2, 2), 9);
    assert_eq!(powers(1 << 32, 0, 3), u64::MAX);
    assert_eq!(powers(2, 70, 100_000), u64::MAX);
}

/// The review's cases (stage E7's fresh-context review), each with what
/// it showed.
#[test]
fn the_review_cases() {
    big_stack(|| {
        // A group read only from another alternative reads nothing, so the
        // loop around that backreference adds nothing: finite, accepted.
        for p in [r"^(?:(a)|((?:\1)*))\2$", r"^(?:(a)|(\1+))\2$"] {
            agree(p, "", AB, 4);
        }
        // A class refusal depends on no limit but the work of relating
        // backreferences to groups, which comes first: with the values'
        // and the product's limits at their least, the class's own
        // refusals stand, and with the work at 0, the work limit refuses.
        let mut o = Options::new();
        o.max_backref_values = 1;
        o.max_backref_product = 1;
        assert_eq!(
            Regex::with_options(r"(a)\1(b+)\2", &o).unwrap_err().kind(),
            ErrorKind::Backreference(Why::GroupNotFinite)
        );
        assert_eq!(
            Regex::with_options(r"(a)\1(?=(b))\2", &o)
                .unwrap_err()
                .kind(),
            ErrorKind::Backreference(Why::GroupInLookaround)
        );
        o.max_backref_work = 0;
        assert_eq!(
            Regex::with_options(r"(a)\1(b+)\2", &o).unwrap_err().kind(),
            ErrorKind::BackrefWorkTooLarge { max: 0 }
        );
        // A fixed run is enumerated in linear work.
        let r = compile(r"^(a{3000})\1$", "");
        let s = "a".repeat(6000);
        assert!(r.is_match(&s) && !r.is_match(&s[1..]));
        // `{1}`, `{0}`, `?` and `{0,1}` are in the class (the maintainer,
        // 2026-11-08); `{0,2}` and `*` are not.
        for p in [
            r"^(a){1}\1$",
            r"^(a){0}b\1$",
            r"^(?:(a)){1}\1$",
            r"^(a)?b\1$",
            r"^(a){0,1}b\1$",
            r"^(a)??\1b$",
        ] {
            agree(p, "", AB, 4);
        }
        for p in [r"^(a){0,2}\1$", r"^(?:(a)?)*\1$", r"^(a)+\1$"] {
            assert_eq!(
                Regex::new(p).unwrap_err().kind(),
                ErrorKind::Backreference(Why::GroupInQuantifier),
                "{p:?}"
            );
        }
        // Every set node of the product counts against `max_set_ranges`,
        // copies included: 100 values times 900 copies of a wide set.
        let class: String = ('a'..='z').chain('A'..='Z').chain('0'..='9').collect();
        let p = format!("([{class}]){}\\1", r"[^\p{L}]".repeat(900));
        let t = std::time::Instant::now();
        let e = Regex::new(&p).unwrap_err();
        assert!(
            matches!(e.kind(), ErrorKind::TooManySetRanges { .. }),
            "{e}"
        );
        assert!(t.elapsed().as_secs() < 10, "{:?}", t.elapsed());
    });
}

/// A prefix shared by the contexts after it is built once: the product of
/// a fixed run before a carried group is the size of the one with the run
/// after it.
#[test]
fn a_shared_prefix_is_built_once() {
    let before = compile(r"^x{1000}(a|b|c|d|e|f|g|h|i|j)\1$", "");
    let after = compile(r"^(a|b|c|d|e|f|g|h|i|j)\1x{1000}$", "");
    assert_eq!(before.ir.expanded_size, after.ir.expanded_size);
    assert!(
        before.ir.expanded_size < 1_100,
        "{}",
        before.ir.expanded_size
    );
    before
        .ir
        .check_product_invariants(r"^x{1000}(a|b|c|d|e|f|g|h|i|j)\1$".len());
    // Two groups in sequence, both read at the end: the prefix before the
    // first is built once (501 nodes of E'), while the run between them,
    // after a value and before the next, is one copy per value of the
    // first (2 x 501), as a tree must hold it.
    let r = compile(r"^x{500}(a|b)y{500}(c|d)\1\2$", "");
    assert!(r.ir.expanded_size < 1_600, "{}", r.ir.expanded_size);
    let x = "x".repeat(500);
    let y = "y".repeat(500);
    assert!(r.is_match(&format!("{x}a{y}dad")));
    assert!(!r.is_match(&format!("{x}a{y}dbd")));
}

/// Compilation's time and peak memory on patterns whose contexts would be
/// long and many: 25,000 groups read at the end, alive across two groups
/// of 300 values each. Run in a child process (this test binary, the
/// ignored [`memory_probe`] alone), whose peak resident set is read from
/// `/proc`, so that other tests do not share the figure; Linux only.
#[test]
#[cfg(target_os = "linux")]
fn compile_time_and_memory_have_a_ceiling() {
    let exe = std::env::current_exe().unwrap();
    let t = std::time::Instant::now();
    let out = std::process::Command::new(exe)
        .args([
            "backref::tests::memory_probe",
            "--exact",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .output()
        .unwrap();
    let took = t.elapsed();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{text}");
    let kb: u64 = text
        .lines()
        .find_map(|l| l.split("peak kB ").nth(1))
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or_else(|| panic!("no peak in {text}"));
    println!("the long-context patterns: refused in {took:?}, peak {kb} kB resident");
    assert!(kb < 512 * 1024, "{kb} kB");
    assert!(took.as_secs() < 30, "{took:?}");
}

/// The patterns [`compile_time_and_memory_have_a_ceiling`] measures; it
/// prints the process's peak resident set.
#[test]
#[ignore = "run by compile_time_and_memory_have_a_ceiling in a process of its own"]
fn memory_probe() {
    for m in [1_000usize, 10_000, 25_000] {
        let mut p = "(a)".repeat(m);
        let alts = |base: u32| -> String {
            (0..300)
                .map(|i| String::from(char::from_u32(base + i).unwrap()))
                .collect::<Vec<_>>()
                .join("|")
        };
        p.push_str(&format!(
            "(?:({})({})\\{}\\{})",
            alts(0x4E00),
            alts(0x5E00),
            m + 1,
            m + 2
        ));
        for i in 1..=m {
            p.push_str(&format!("\\{i}"));
        }
        let mut o = Options::new();
        o.max_expanded_size = 1 << 20;
        o.max_groups = 1 << 20;
        let e = Regex::with_options(&p, &o).unwrap_err();
        assert!(e.kind().is_limit(), "{m}: {e}");
    }
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let hwm = status
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .unwrap()
        .trim()
        .trim_end_matches("kB")
        .trim();
    println!("peak kB {hwm}");
}

/// The second review's cases (stage E7, after the widening).
#[test]
fn the_second_review_cases() {
    big_stack(|| {
        // A group inside a negative lookaround, or under `{0}`, is never
        // set afterwards: the backreference reads nothing.
        for (p, a, n) in [
            (r"^(?!(a))b\1$", AB, 3),
            (r"^(?<!(a))b\1$", AB, 3),
            (r"(?:(?:(a)){0})*\1b", AB, 3),
            (r"^(?:(a)(?=b)){0}(?=c)\1c$", ABC, 3),
            (r"^(?:(?!(a))b)*\1$", AB, 3),
        ] {
            let r = compile(p, "");
            assert_eq!(r.backrefs.unwrap().groups, 0, "{p:?}");
            agree(p, "", a, n);
        }
        // A lookahead inside a lookbehind is matched forward: `\1` written
        // before `(a)` there reads nothing; written after, it reads it.
        agree(r"(?<=(?=\1(a))a)b", "", AB, 3);
        assert_eq!(
            Regex::new(r"(?<=(?=(a)\1)a)b").unwrap_err().kind(),
            ErrorKind::Backreference(Why::InLookaround)
        );
        // Products that match nothing, or less: a group of no strings.
        for p in [r"([])\1", r"^(a|[])\1$", r"(?:(a)|b)[]\1"] {
            let (c, m) = agree(p, "", AB, 3);
            assert!(c > 0, "{p:?} {m}");
        }
        assert!(!compile(r"([])\1", "").is_match("aa"));
    });
}

/// Under `i`, a group every backreference reads under `i` carries its case
/// classes, not its strings: counted and keyed so, with the verdicts of
/// the reference matcher on code points whose folding matters (K and
/// U+212A, ß and U+1E9E, the four of Θ's class).
#[test]
fn values_under_i_are_case_classes() {
    big_stack(|| {
        let r = compile(r"^([a-z]{2})\1$", "i");
        assert_eq!(r.backrefs.unwrap().values, 676);
        assert!(r.is_match("abAB") && r.is_match("KkK\u{212A}") && !r.is_match("abac"));
        // Without `i` the closed sets are not there: 676 strings too.
        assert_eq!(compile(r"^([a-z]{2})\1$", "").backrefs.unwrap().values, 676);
        let cases: &[(&str, &str, &[char], usize)] = &[
            (r"^([a-c]{2})\1$", "i", &['a', 'b', 'A', 'B'], 4),
            (r"^(k)\1$", "i", &['k', 'K', '\u{212A}'], 2),
            (r"^([k\u212A])\1$", "", &['k', 'K', '\u{212A}'], 2),
            (r"^([k\u212A])(?i:\1)$", "", &['k', 'K', '\u{212A}'], 2),
            (r"^(\u00DF)\1$", "i", &['\u{DF}', '\u{1E9E}', 's'], 2),
            (
                r"^(\u03B8)\1$",
                "i",
                &['\u{398}', '\u{3B8}', '\u{3D1}', '\u{3F4}'],
                2,
            ),
            (
                r"^([\u0398\u03D1]x?)\1$",
                "i",
                &['\u{398}', '\u{3B8}', '\u{3D1}', 'x', 'X'],
                4,
            ),
            (r"^([a-c]{2})(?i:\1)$", "", &['a', 'b', 'A', 'B'], 4),
            // Mixed readers: one exact, one under `i`, so the strings are
            // the values.
            (r"^([ab])\1(?i:\1)$", "", &['a', 'b', 'A', 'B'], 3),
            (r"^(?i:([ab]))(?-i:\1)\1$", "", &['a', 'b', 'A', 'B'], 3),
        ];
        for &(p, flags, alphabet, len) in cases {
            let (c, m) = agree(p, flags, alphabet, len);
            assert!(m > 0 && m < c, "{p:?}: {m} of {c}");
        }
        // Keyed by class: a group under `i` read under `i` has one value
        // per class.
        let r = compile(r"^(k)\1$", "i");
        assert_eq!(r.backrefs.unwrap().values, 1);
        let r = compile(r"^([ab])\1(?i:\1)$", "");
        assert_eq!(r.backrefs.unwrap().values, 2);
    });
}

/// Compile-cost ceilings on patterns whose product walks much of the
/// input: 64 chains of 999 nested groups read once, and 33,000 groups of
/// one name read by `\k`. Each compiles, or is refused by a limit,
/// quickly, every step of the walks charged as work.
#[test]
fn compile_cost_has_a_ceiling() {
    let mut chains = String::new();
    for _ in 0..64 {
        chains.push_str(&"(".repeat(999));
        chains.push('a');
        chains.push_str(&")".repeat(999));
    }
    chains.push_str(r"\1");
    let alts: Vec<String> = (0..33_000)
        .map(|i| format!("(?<n>{})", char::from_u32(0x4E00 + i).unwrap()))
        .collect();
    let names = format!("(?:{})\\k<n>", alts.join("|"));
    for (what, p) in [("chains", chains), ("names", names)] {
        let t = std::time::Instant::now();
        match Regex::new(&p) {
            Ok(r) => assert!(r.ir.expanded_size <= Options::new().max_backref_product),
            Err(e) => assert!(e.kind().is_limit(), "{what}: {e}"),
        }
        let took = t.elapsed();
        println!("{what}: {} bytes compiled or refused in {took:?}", p.len());
        assert!(took.as_secs() < 5, "{what}: {took:?}");
    }
}

/// The product's E' is capped by `max_expanded_size` as well as by
/// `max_backref_product`, each refused as itself.
#[test]
fn the_product_is_capped_by_both_limits() {
    let p = r"^(a|b|c)x{30}\1$";
    let r = compile(p, "");
    let (e, e2) = (r.backrefs.unwrap().expanded_size, r.ir.expanded_size);
    assert!(e2 > e, "E {e}, E' {e2}");
    let mut o = Options::new();
    o.max_expanded_size = e;
    assert_eq!(
        Regex::with_options(p, &o).unwrap_err().kind(),
        ErrorKind::ExpandedSizeTooLarge { max: e }
    );
    o.max_expanded_size = e2;
    assert!(Regex::with_options(p, &o).is_ok());
    o.max_expanded_size = 100_000;
    o.max_backref_product = e2 - 1;
    assert_eq!(
        Regex::with_options(p, &o).unwrap_err().kind(),
        ErrorKind::BackrefProductTooLarge { max: e2 - 1 }
    );
}

/// The re-review's cases: the case classes are counted only after
/// finiteness, and not for sets that add no strings (inside a lookaround's
/// body or under `{0}`), so a backreference under `i` refuses exactly what
/// a plain one does.
#[test]
fn case_classes_are_counted_after_finiteness() {
    let alts: Vec<String> = (0..3_000u32)
        .map(|i| format!("[^\\u{{{:X}}}]", 0x100 + i))
        .collect();
    let alts = alts.join("|");
    for (p, plain) in [
        (
            format!("((?:{alts}){{0}}a)(?i:\\1)"),
            format!("((?:{alts}){{0}}a)\\1"),
        ),
        (
            format!("((?=(?:{alts}))a)(?i:\\1)"),
            format!("((?=(?:{alts}))a)\\1"),
        ),
        (
            format!("((?:{alts})*)(?i:\\1)"),
            format!("((?:{alts})*)\\1"),
        ),
    ] {
        let (a, b) = (Regex::new(&p), Regex::new(&plain));
        assert_eq!(
            a.as_ref().map(drop).map_err(Error::kind),
            b.as_ref().map(drop).map_err(Error::kind),
            "{}",
            &p[p.len() - 20..]
        );
    }
    assert_eq!(
        Regex::new(&format!("((?:{alts})*)(?i:\\1)"))
            .unwrap_err()
            .kind(),
        ErrorKind::Backreference(Why::GroupNotFinite)
    );
    let r = Regex::new(&format!("((?:{alts}){{0}}a)(?i:\\1)")).unwrap();
    assert!(r.is_match("aA") && !r.is_match("ab"));
}

/// The chains of [`compile_cost_has_a_ceiling`] behind a group of 1,024
/// values: each chain is copied per value until the product's limit.
#[test]
fn compile_cost_has_a_ceiling_behind_a_carried_group() {
    let mut p = String::from("([ab]{10})");
    for _ in 0..64 {
        p.push_str(&"(".repeat(999));
        p.push('a');
        p.push_str(&")".repeat(999));
    }
    p.push_str(r"\1");
    let t = std::time::Instant::now();
    match Regex::new(&p) {
        Ok(r) => assert!(r.ir.expanded_size <= Options::new().max_backref_product),
        Err(e) => assert!(e.kind().is_limit(), "{e}"),
    }
    let took = t.elapsed();
    println!(
        "chains behind 1,024 values: {} bytes compiled or refused in {took:?}",
        p.len()
    );
    assert!(took.as_secs() < 5, "{took:?}");
}
