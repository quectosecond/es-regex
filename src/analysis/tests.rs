//! The analysis on its own: anchoring, which patterns get which shape and
//! which do not, and every recognised shape deciding as L3 decides on a
//! list of strings chosen to reach their edges (json-schema-check's shape
//! tests, `src/ecma.rs` there, are the model; the differential tests in
//! `src/differential.rs` compare the shapes on generated patterns too).

use super::*;
use crate::ir::lower;
use crate::nfa::Nfa;
use crate::options::Options;
use crate::parse::parse;
use crate::pikevm;

fn ir_with(p: &str, o: &Options) -> Ir {
    lower(&parse(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}")), o)
        .unwrap_or_else(|e| panic!("{p:?}: {e}"))
}

fn ir(p: &str) -> Ir {
    ir_with(p, &Options::default())
}

#[test]
fn anchors() {
    for (p, s, e) in [
        ("^abc$", true, true),
        ("^abc", true, false),
        ("abc$", false, true),
        ("abc", false, false),
        ("", false, false),
        ("^", true, false),
        ("$", false, true),
        ("^$", true, true),
        ("(?:^a|^b)c$", true, true),
        ("(?:^a|b)c$", false, true),
        ("^a|b$", false, false),
        ("^(?:a|b)$", true, true),
        ("(^a)+", true, false),
        ("(?:^a)*b", false, false),
        ("\\b^a", true, false),
        ("(?:)^a(?:)", true, false),
        ("a$\\b", false, true),
        ("a$b", false, false),
        ("(a$)", false, true),
        ("(?:a$|b$)", false, true),
        ("(?:a|b$)", false, false),
        ("a$(?:)?", false, true),
        ("a$x{0}", false, true),
        ("a$x?", false, false),
    ] {
        assert_eq!(anchoring(&ir(p)), (s, e), "{p:?}");
    }
    // Under `m`, `^` and `$` are line assertions: they anchor nothing.
    let mut o = Options::new();
    o.multiline = true;
    assert_eq!(anchoring(&ir_with("^abc$", &o)), (false, false));
    let a = analyse(&ir("^a$"));
    assert!(a.anchored_start && a.anchored_end && a.shape.is_some());
}

/// Where the rule finds a start anchor, no match starts after the input's
/// start: L3 finds none in a string whose first code point no match of
/// these patterns can begin with.
#[test]
fn start_anchors_are_sound() {
    for (p, s) in [
        ("^abc", "abc"),
        ("(?:^a|^b)c", "bc"),
        ("(^a)+", "aa"),
        ("\\b^a", "a"),
        ("(?:)^a", "ab"),
        ("^a|^b", "b"),
        ("^(?:a|b)+", "ba"),
    ] {
        let i = ir(p);
        assert!(anchoring(&i).0, "{p:?}");
        let nfa = Nfa::new(&i).unwrap();
        assert!(pikevm::is_match(&nfa, s), "{p:?}");
        assert!(!pikevm::is_match(&nfa, &["x", s].concat()), "{p:?}");
    }
}

fn name(p: &str) -> Option<&'static str> {
    shape(&ir(p)).map(|s| s.name())
}

#[test]
fn shapes_recognised() {
    for (p, want) in [
        // Literals, anchored or not, however spelled.
        ("^x-", "prefix"),
        ("^/", "prefix"),
        ("^abc$", "exact"),
        ("^a\\$", "prefix"),
        ("^a\\.b$", "exact"),
        ("abc", "contains"),
        ("c$", "suffix"),
        ("^a\\\\$", "exact"),
        ("^(a)(?:b)c$", "exact"),
        ("^a{3}b$", "exact"),
        ("^\\u{1F600}x$", "exact"),
        ("^$", "exact"),
        ("^", "prefix"),
        ("$", "suffix"),
        ("", "contains"),
        ("^a{0}$", "exact"),
        ("^[]{0}$", "exact"),
        ("^(?:a|a)$", "exact"),
        ("^[b]$", "exact"),
        // Fixed runs with sets.
        ("^[Bb][Ee][Aa][Rr][Ee][Rr]$", "fixed run"),
        ("A[0-9]{2}Z", "fixed run"),
        ("^\\d", "fixed run"),
        ("\\d{3}$", "fixed run"),
        ("^[^a-z]{2}", "fixed run"),
        ("^[\\w.]{2}$", "fixed run"),
        ("^.$", "fixed run"),
        ("^(?:a|b)c$", "fixed run"),
        ("^\\s\\S$", "fixed run"),
        ("^[]$", "fixed run"),
        // Alternations of literals.
        ("^(schemas|responses|links)$", "one of"),
        ("^(?:a|bc)$", "one of"),
        ("^(?:a|(?:bc|de))$", "one of"),
        ("^(?:x-|y-)", "one of"),
        ("(?:ab|cd)$", "one of"),
        ("(?:ab|cd)", "one of"),
        ("^(a|)$", "one of"),
        // Runs of one set.
        ("^[a-zA-Z0-9._-]+$", "run"),
        ("^[a-z]*$", "run"),
        ("[^/#?]+$", "run"),
        ("^\\d+$", "run"),
        ("^[^\\]]+$", "run"),
        ("^[a-z]{2,5}$", "run"),
        ("^[a-z]+", "run"),
        ("[a-z]*$", "run"),
        (".*", "run"),
        ("^(?:a|b)+$", "run"),
        ("^a+$", "run"),
        ("^(?:[ab]){1,}$", "run"),
        // An alternation of single code points is one set.
        ("a|b", "fixed run"),
        ("(?:a|\\u{1F600})$", "fixed run"),
        // Gaps.
        ("f.*o", "gap"),
        ("ab.*\\.c", "gap"),
        ("a[^]*b", "gap"),
        ("a(?:.)*b", "gap"),
    ] {
        assert_eq!(name(p), Some(want), "{p:?}");
    }
    // `.` under `s` is every code point: a gap over lines.
    let mut o = Options::new();
    o.dot_all = true;
    match shape(&ir_with("a.*b", &o)) {
        Some(Literal::Gap { line: false, .. }) => {}
        other => panic!("{other:?}"),
    }
}

#[test]
fn shapes_not_recognised() {
    for p in [
        "^a.b*",
        "^a*b",
        "^(a|b)c+$",
        "^(?:ab)+$",
        "a|bc*",
        "^a|b$",
        "^a{2,3}b$",
        "\\bx",
        "x\\B",
        "^a$b",
        "a^b",
        "$^",
        "f.*o.*x",
        "^f.*o",
        "f.*o$",
        ".*o",
        "f.*",
        "f.+o",
        "a\\s*b",
        "^(?:a|b*)$",
        "^(?:a|b+c)$",
        "(?:^a|^b)",
    ] {
        assert!(shape(&ir(p)).is_none(), "{p:?} should go to the automata");
    }
    // Under `m`, the anchors are line assertions.
    let mut o = Options::new();
    o.multiline = true;
    for p in ["^abc$", "^a", "a$", "^[a-z]+$"] {
        assert!(shape(&ir_with(p, &o)).is_none(), "{p:?} under m");
    }
    // A gap over `.` with a line terminator in a literal.
    assert!(shape(&ir("a\\n.*b")).is_none());
    assert!(shape(&ir("a[^]*\\nb")).is_some());
}

/// The strings every shape is tried on: json-schema-check's list, with
/// every line terminator, non-ASCII and astral code points.
const STRINGS: &[&str] = &[
    "",
    "a",
    "f",
    "fo",
    "foo",
    "of",
    "f\no",
    "f\u{2028}o",
    "f\u{2029}o",
    "f\ro",
    "fxo",
    "f\u{e9}o",
    "x-a",
    "y-",
    "x",
    "/p",
    "abc",
    "abcd",
    "xabc",
    "a$",
    "a$b",
    "a.b",
    "axb",
    "a b",
    "a\\",
    "c",
    "bearer",
    "BeArEr",
    "BEARER",
    "bearers",
    "bearer\n",
    "A12Z",
    "xA12Zx",
    "A1Z",
    "A123Z",
    "a12z",
    "7",
    "x7",
    "123",
    "12",
    "x123",
    "ab",
    "AB",
    "a-",
    "-",
    "z",
    "a.",
    "_.",
    "schemas",
    "responses",
    "links",
    "schemas2",
    "bc",
    "de",
    "abc_def.1-2",
    "abc def",
    "\u{e9}",
    "ab/",
    "#",
    "\u{65e5}\u{672c}",
    "3.1.0",
    "\r",
    "\n",
    "aaa",
    "aaab",
    "]",
    "a]",
    "ab.c",
    "abx.c",
    "ab\n.c",
    "\u{1F600}",
    "\u{1F600}x",
    "a\u{1F600}",
    "\u{1F600}\u{1F600}",
    "a\nb",
    "ab\na",
    "a\na",
    "cdab",
    "abcdef",
    " \u{a0}",
    "\u{feff}x",
];

#[test]
fn shapes_decide_as_l3() {
    let mut patterns: Vec<(&str, bool)> = Vec::new();
    for p in [
        "^x-",
        "^/",
        "^abc$",
        "^a\\$",
        "^a\\.b$",
        "abc",
        "c$",
        "^a\\\\$",
        "^(a)(?:b)c$",
        "^a{3}b$",
        "^\\u{1F600}x$",
        "^$",
        "^",
        "$",
        "",
        "^a{0}$",
        "^[]{0}$",
        "^[Bb][Ee][Aa][Rr][Ee][Rr]$",
        "A[0-9]{2}Z",
        "^\\d",
        "\\d{3}$",
        "^[^a-z]{2}",
        "^[\\w.]{2}$",
        "^.$",
        "^(?:a|b)c$",
        "^\\s\\S$",
        "^[]$",
        "[]",
        "^(schemas|responses|links)$",
        "^(?:a|bc)$",
        "^(?:a|(?:bc|de))$",
        "^(?:x-|y-)",
        "(?:ab|cd)$",
        "(?:ab|cd)",
        "^(a|)$",
        "^[a-zA-Z0-9._-]+$",
        "^[a-z]*$",
        "[^/#?]+$",
        "^\\d+$",
        "^[^\\]]+$",
        "^[a-z]{2,5}$",
        "^[a-z]+",
        "[a-z]*$",
        "[a-z]{3}",
        ".*",
        ".+",
        "^.+$",
        "^(?:a|b)+$",
        "^a+$",
        "f.*o",
        "f.*a",
        "ab.*\\.c",
        "a[^]*b",
        "a[^]*a",
        "a.*a",
        "[^]",
        "^[^]{2}$",
        "\\s+$",
        "a|b",
        "(?:a|\\u{1F600})$",
    ] {
        patterns.push((p, false));
    }
    for p in ["a.*b", "f.*o", "^.$", ".+$"] {
        patterns.push((p, true));
    }
    for (p, dot_all) in patterns {
        let mut o = Options::new();
        o.dot_all = dot_all;
        let i = ir_with(p, &o);
        let Some(s) = shape(&i) else {
            panic!("{p:?} is not recognised")
        };
        let nfa = Nfa::new(&i).unwrap();
        for &t in STRINGS {
            assert_eq!(
                s.is_match(t),
                pikevm::is_match(&nfa, t),
                "{p:?} (s {dot_all}), {} on {t:?}",
                s.name()
            );
        }
    }
}
