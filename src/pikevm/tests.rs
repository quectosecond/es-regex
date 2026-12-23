//! L3 on its own: the assertions at every kind of boundary, the unanchored
//! search, sets with astral and non-ASCII code points, and the step bound
//! on adversarial patterns.

use super::*;
use crate::ir::lower;
use crate::options::Options;
use crate::parse::parse;
use alloc::string::String;
use std::println;

fn build(p: &str, o: &Options) -> (Nfa, u32) {
    let ir = lower(&parse(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}")), o)
        .unwrap_or_else(|e| panic!("{p:?}: {e}"));
    let nfa = Nfa::new(&ir).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
    (nfa, ir.expanded_size)
}

fn m(p: &str, s: &str) -> bool {
    is_match(&build(p, &Options::default()).0, s)
}

fn with(p: &str, s: &str, multiline: bool, dot_all: bool) -> bool {
    let mut o = Options::new();
    o.multiline = multiline;
    o.dot_all = dot_all;
    is_match(&build(p, &o).0, s)
}

#[test]
fn matches_anywhere() {
    assert!(m("", ""));
    assert!(m("", "abc"));
    assert!(m("b", "abc"));
    assert!(!m("d", "abc"));
    assert!(m("bc", "abc"));
    assert!(!m("ac", "abc"));
    assert!(m("a|x", "xyz"));
    assert!(m("(?:ab)+", "xababy"));
    assert!(m("a{3}", "baaab"));
    assert!(!m("a{3}", "baab"));
    assert!(m("a{2,}b", "xaaab"));
    assert!(!m("a{2,}b", "xab"));
    assert!(m("^(?:a|ab)(?:c|bcd)$", "abcd"));
    assert!(m("^(a*)*$", "aaa"));
    assert!(!m("^(a*)*b$", "aaa"));
    assert!(m("^(?:a?){3}a{3}$", "aaa"));
    assert!(!m("^(?:a?){3}a{3}$", "aa"));
    assert!(m("^a{0}$", ""));
    assert!(!m("^a{0}$", "a"));
}

#[test]
fn sets_of_code_points() {
    assert!(m("^.$", "\u{1F600}"));
    assert!(!m("^..$", "\u{1F600}"));
    assert!(!m("^.$", "\n"));
    assert!(with("^.$", "\n", false, true));
    assert!(m("^[^a]$", "\u{E9}"));
    assert!(m(r"^[\u{1F600}-\u{1F64F}]+$", "\u{1F601}\u{1F64F}"));
    assert!(!m(r"^[\u{1F600}-\u{1F64F}]$", "\u{1F650}"));
    assert!(m(r"^\d\D\w\W\s\S$", "1-_\u{E9}\u{3000}x"));
    assert!(m("^[^]$", "\u{2028}"));
    assert!(!m("[]", "abc"));
    // A lone surrogate escape is the empty set: it matches nothing.
    let lone = concat!("\\", "uDC00");
    assert!(!m(lone, "\u{10000}\u{FFFF}\u{E000}"));
    assert!(m(&[lone, "|b"].concat(), "ab"));
}

#[test]
fn assertions_at_every_boundary() {
    assert!(m("^a", "ab"));
    assert!(!m("^b", "ab"));
    assert!(m("b$", "ab"));
    assert!(!m("a$", "ab"));
    assert!(m("^$", ""));
    assert!(!m("^$", "\n"));
    assert!(with("^$", "\n", true, false));
    for lt in ["\n", "\r", "\u{2028}", "\u{2029}"] {
        let s = ["a", lt, "b"].concat();
        assert!(with("^b", &s, true, false), "{lt:?}");
        assert!(with("a$", &s, true, false), "{lt:?}");
        assert!(!m("^b", &s), "{lt:?}");
        assert!(!m("a$", &s), "{lt:?}");
    }
    assert!(!with("^b", "a\u{85}b", true, false));
    // `\b` and `\B`, at the ends and inside, with non-word neighbours that
    // are not ASCII.
    assert!(m(r"\b", "a"));
    assert!(!m(r"\b", ""));
    assert!(!m(r"\b", "\u{E9}"));
    assert!(m(r"\B", ""));
    assert!(m(r"^\B$", ""));
    assert!(m(r"\ba\b", "\u{E9}a\u{1F600}"));
    assert!(!m(r"\ba", "ba"));
    assert!(m(r"a\B", "ab"));
    assert!(!m(r"a\B", "a "));
    assert!(m(r"_\b", "_-"));
    assert!(m(r"\B-\B", "--"));
    assert!(!m(r"\B-", "a-"));
    // Assertions inside loops and alternatives.
    assert!(m(r"^(?:\b[a-z]+\b\s?)+$", "ab cd"));
    assert!(m(r"(?:^|,)x(?:,|$)", "a,x"));
    assert!(m(r"(?:\B|$)", "a"));
}

#[test]
fn modifiers_and_flags() {
    assert!(m("(?m:^b)", "a\nb"));
    assert!(!m("(?m:(?-m:^b))", "a\nb"));
    assert!(m("(?s:^.$)", "\n"));
    assert!(!with("(?-s:^.$)", "\n", false, true));
    assert!(with("^.$", "\r", false, true));
}

/// Runs a pattern on a subject counting steps, and checks the bound
/// `nfa.rs` and this module state: L <= 2·E instructions, and at most
/// L·(2n + 1) <= 4·(E + 1)·(n + 1) steps for n code points.
fn bounded(p: &str, s: &str) -> (bool, u64, u64) {
    let (nfa, e) = build(p, &Options::default());
    let l = nfa.len() as u64;
    let e = u64::from(e);
    assert!(l <= 2 * e, "{p:?}: L {l} > 2E {}", 2 * e);
    let n = s.chars().count() as u64;
    let mut steps = Steps::default();
    let matched = run(&nfa, s, &mut steps);
    assert_eq!(matched, is_match(&nfa, s), "{p:?}");
    let tight = l * (2 * n + 1);
    let stated = 4 * (e + 1) * (n + 1);
    assert!(
        steps.0 <= tight && tight <= stated,
        "{p:?} on {n} code points: {} steps, L·(2n+1) = {tight}, 4·(E+1)·(n+1) = {stated}",
        steps.0
    );
    (matched, steps.0, stated)
}

/// The step bound on the classic catastrophic-backtracking shapes, on runs
/// of up to a few thousand code points, and on counted repetitions near the
/// default limit of E.
#[test]
fn step_bound_on_adversarial_patterns() {
    let a = |n: usize| "a".repeat(n);
    let cases: &[(&str, String, bool)] = &[
        ("(a|a)*b", a(3000), false),
        ("(a*)*b", a(3000), false),
        ("(a+)+b", a(3000), false),
        ("^(a|aa)+$", a(2999) + "b", false),
        ("(?:a?){30}a{30}", a(30), true),
        ("^(?:a?){30}a{30}$", a(29), false),
        ("(?:a?){30}a{30}", a(3000), true),
        (".*.*.*=.*", a(3000), false),
        (".*.*.*=.*", a(1500) + "=" + &a(1500), true),
        ("(?:a|b){33333}", a(2000), false),
        ("[ab]{99999}", a(2000), false),
        ("(?:(?:a|b)*){1000}c", a(2000), false),
        ("(?:a{1,100}){100}b", a(2000), false),
        ("^(?:\\b\\w+\\b\\s*)+$", a(2000) + "!", false),
        ("(?:x|.)*y", a(3000), false),
    ];
    println!(
        "{:<28} {:>6} {:>10} {:>12} {:>6}",
        "pattern", "n", "steps", "4(E+1)(n+1)", "ratio"
    );
    for (p, s, want) in cases {
        let (matched, steps, stated) = bounded(p, s);
        assert_eq!(matched, *want, "{p:?}");
        println!(
            "{:<28} {:>6} {:>10} {:>12} {:>6.3}",
            p,
            s.chars().count(),
            steps,
            stated,
            steps as f64 / stated as f64
        );
    }
}

/// The step bound on every pattern the other tests of this module use, on
/// subjects that exercise them, so that it is checked on small automata too.
#[test]
fn step_bound_on_small_patterns() {
    for p in [
        "",
        "a",
        "a|b",
        "^a$",
        r"\b",
        r"\B",
        "(?:a|b)*c",
        "a{2,5}",
        "(?:ab)+",
        ".*",
        "[^a]+$",
    ] {
        for s in [
            "",
            "a",
            "ab",
            "ba",
            "aaaaaaaa",
            "abcabc",
            "\u{1F600}a\u{E9}",
        ] {
            bounded(p, s);
        }
    }
}
