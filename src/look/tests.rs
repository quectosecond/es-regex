//! The lookaround passes on their own: each kind and polarity, nesting,
//! assertions inside bodies, astral and line-terminator subjects, the rows
//! at every boundary, both row forms (on the stack and on the heap) and the
//! boundary between them at 64 boundaries (with 64 nested lookarounds
//! too), the passes and the main pass on L1 against L3, the boundary-0
//! shortcut at the edges of its conditions, the shared budget (no refusal
//! starves the main pass), the compiled size of many lookaheads over large
//! sets, and the step bound on adversarial patterns. Verdicts are checked
//! by hand and against the reference matcher (`reference.rs`), on a thread
//! with a large stack.

use super::*;
use crate::common::big_stack;
use crate::ir::lower;
use crate::options::Options;
use crate::parse::parse;
use crate::pikevm::Steps;
use crate::reference::Reference;
use crate::Regex;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use alloc::{format, vec};
use std::println;

/// The pattern's NFA and passes.
fn build(p: &str, o: &Options) -> (Nfa, Looks, u64, u64) {
    let ir = lower(&parse(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}")), o)
        .unwrap_or_else(|e| panic!("{p:?}: {e}"));
    let nfa = Nfa::new(&ir).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
    let looks = Looks::new(&ir, &nfa, o).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
    (
        nfa,
        looks,
        u64::from(ir.expanded_size),
        u64::from(ir.lookarounds),
    )
}

/// The engine's verdict: the plan (L1 where built) with the rows on the
/// stack where they fit and on the heap, and L3 throughout, which must
/// agree, each pass's row on L1 equal to L3's, and the step bounds
/// checked: 4·(k + 1)·(E + 1)·(n + 1) on L3, and (k + 1)·(n + 1) table
/// steps when every pass and the main pass run on L1.
fn verdict(p: &str, o: &Options, s: &str) -> bool {
    let (nfa, looks, e, k) = build(p, o);
    let n = s.chars().count() as u64;
    let mut steps = Steps::default();
    let v = looks.run_in(&nfa, s, &mut steps, STACK_WORDS);
    let heap = looks.run_in(&nfa, s, &mut NoCount, 0);
    assert_eq!(
        v, heap,
        "{p:?} on {s:?}: the rows on the stack and on the heap"
    );
    assert_eq!(v, looks.is_match(&nfa, s));
    let mut l3_steps = Steps::default();
    let l3 = looks.run_l3(&nfa, s, &mut l3_steps);
    assert_eq!(v, l3, "{p:?} on {s:?}: the plan against L3");
    let diffs = looks.compare_rungs(&nfa, s).differences;
    assert!(diffs.is_empty(), "{p:?} on {s:?}: {diffs:?}");
    let bound = 4 * (k + 1) * (e + 1) * (n + 1);
    assert!(
        steps.0 <= bound && l3_steps.0 <= bound,
        "{p:?} on {s:?}: {} and {} steps over {bound}",
        steps.0,
        l3_steps.0
    );
    if looks.main.is_ok() && looks.passes_on_l1() == looks.len() {
        assert!(
            steps.0 <= (k + 1) * (n + 1),
            "{p:?} on {s:?}: {} table steps over (k + 1)·(n + 1)",
            steps.0
        );
    }
    v
}

fn m(p: &str, s: &str) -> bool {
    verdict(p, &Options::default(), s)
}

/// The reference matcher's verdict, which must be decided.
fn reference(p: &str, o: &Options, s: &str) -> bool {
    let r = Reference::new(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}"));
    r.is_match(s, 50_000_000)
        .unwrap_or_else(|| panic!("{p:?} on {s:?}: the reference ran out of fuel"))
}

/// Every pattern on every subject: the engine against the reference.
fn against_reference(cases: Vec<(String, Options, Vec<String>)>) -> usize {
    big_stack(move || {
        let mut n = 0;
        for (p, o, subjects) in &cases {
            for s in subjects {
                let want = reference(p, o, s);
                assert_eq!(verdict(p, o, s), want, "{p:?} on {s:?}");
                n += 1;
            }
        }
        n
    })
}

/// The rows of every lookaround at every boundary, by full passes on L3;
/// the plan's rows must equal them, but for a lookahead that takes the
/// boundary-0 shortcut, whose bit at boundary 0 alone is set.
fn rows(p: &str, s: &str) -> Vec<Vec<bool>> {
    rows_with(p, &Options::default(), s)
}

/// [`rows`] under the options `o`.
fn rows_with(p: &str, o: &Options, s: &str) -> Vec<Vec<bool>> {
    let (_, looks, _, _) = build(p, o);
    let n = s.chars().count();
    let on = |l1: bool| -> Vec<Vec<bool>> {
        with_rows(
            looks.len(),
            n,
            STACK_WORDS,
            &mut NoCount,
            |buf, per_row, _| {
                if l1 {
                    looks.fill_plan(s, n, buf, per_row, &mut NoCount);
                } else {
                    looks.fill_l3(s, n, buf, per_row, &mut NoCount);
                }
                let t = Table {
                    words: buf,
                    per_row,
                };
                (0..looks.len())
                    .map(|m| (0..=n).map(|at| t.holds(m as u32, at)).collect())
                    .collect()
            },
        )
    };
    let full = on(false);
    let planned = on(true);
    for (m, (a, b)) in planned.iter().zip(&full).enumerate() {
        if looks.passes[m].first().is_some() {
            // The boundary-0 shortcut sets that bit alone.
            assert_eq!(a[0], b[0], "{p:?} on {s:?}: lookaround {m} at boundary 0");
            assert!(a[1..].iter().all(|&x| !x), "{p:?} on {s:?}");
        } else {
            assert_eq!(a, b, "{p:?} on {s:?}: lookaround {m}, the plan against L3");
        }
    }
    full
}

fn bits(v: &[bool]) -> String {
    v.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

#[test]
fn each_kind_and_polarity() {
    assert!(m("a(?=b)", "ab"));
    assert!(!m("a(?=b)", "ac"));
    assert!(!m("a(?=b)", "a"));
    assert!(m("a(?!b)", "ac"));
    assert!(m("a(?!b)", "a"));
    assert!(!m("a(?!b)", "ab"));
    assert!(m("(?<=a)b", "ab"));
    assert!(!m("(?<=a)b", "cb"));
    assert!(!m("(?<=a)b", "b"));
    assert!(m("(?<!a)b", "cb"));
    assert!(m("(?<!a)b", "b"));
    assert!(!m("(?<!a)b", "ab"));
    // A body longer than one code point, read in its own direction.
    assert!(m("^(?=abc)", "abcd"));
    assert!(!m("^(?=abc)", "abd"));
    assert!(m("(?<=abc)$", "xabc"));
    assert!(!m("(?<=abc)$", "abcx"));
    assert!(m("(?<=a+b*)c", "xaabbc"));
    assert!(!m("(?<=a+b*)c", "xbbc"));
    // The empty body holds everywhere; the empty set nowhere.
    assert!(m("(?=)", ""));
    assert!(!m("(?!)", "abc"));
    assert!(!m("(?=[])", "abc"));
    assert!(m("^(?![])$", ""));
    // Zero-width: a lookaround consumes nothing.
    assert!(m("^(?=ab)ab$", "ab"));
    assert!(m("^(?<=)a(?<=a)(?=b)b(?<=ab)$", "ab"));
    assert!(!m("^(?=a)b", "ab"));
}

#[test]
fn rows_at_every_boundary() {
    // Boundaries 0 to 4 of "baab".
    assert_eq!(bits(&rows("(?=a)", "baab")[0]), "01100");
    assert_eq!(bits(&rows("(?!a)", "baab")[0]), "10011");
    assert_eq!(bits(&rows("(?<=a)", "baab")[0]), "00110");
    assert_eq!(bits(&rows("(?<!a)", "baab")[0]), "11001");
    assert_eq!(bits(&rows("(?=a+b)", "baab")[0]), "01100");
    // "b" alone ends at 4: a* matches empty.
    assert_eq!(bits(&rows("(?<=ba*)", "baab")[0]), "01111");
    // Nested: index 0 is the inner one.
    let r = rows("(?=a(?!a))", "baab");
    assert_eq!(bits(&r[0]), "10011");
    assert_eq!(bits(&r[1]), "00100");
    let r = rows("(?<=(?<=b)a)", "baab");
    assert_eq!(bits(&r[0]), "01001");
    assert_eq!(bits(&r[1]), "00100");
    // A copy made by a counted repetition shares its node's row.
    let r = rows("(?:(?!b).){2}", "abaa");
    assert_eq!(r.len(), 1);
    assert_eq!(bits(&r[0]), "10111");
}

#[test]
fn nesting() {
    // A lookahead in a lookahead, a lookbehind in a lookahead, and back.
    assert!(m("^(?=a(?=b))", "ab"));
    assert!(!m("^(?=a(?=b))", "ac"));
    assert!(m("^(?=.*(?<=x)y)", "aaxy"));
    assert!(!m("^(?=.*(?<=x)y)", "aazy"));
    assert!(m("(?<=(?=b)b)c", "abc"));
    assert!(m("(?<=a(?!x).)c", "abc"));
    assert!(!m("(?<=a(?!b).)c", "abc"));
    // The census's nested negative lookaheads.
    let p = r"^(?!.*%(?![0-9A-Fa-f]{2}))https?:\/\/\S+$";
    assert!(m(p, "https://a.b/%20c"));
    assert!(!m(p, "https://a.b/%2xc"));
    assert!(!m(p, "https://a.b/%2"));
    // Deep nesting, alternating directions.
    let mut p = String::from("a");
    for i in 0..20 {
        p = if i % 2 == 0 {
            format!("(?=.{{0,2}}{p})")
        } else {
            format!("(?<=.{{0,2}}(?:{p}).?)")
        };
    }
    let p = format!("^{p}");
    assert!(m(&p, "xxa"));
    assert!(!m(&p, "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"));
}

/// Assertions in a body are decided by absolute position, with both
/// neighbours known, whichever way the pass reads.
#[test]
fn assertions_inside_bodies() {
    let d = Options::new();
    let mut ml = Options::new();
    ml.multiline = true;
    let mut ic = Options::new();
    ic.ignore_case = true;
    let cases: Vec<(&str, &Options, Vec<&str>)> = vec![
        (r"a(?=$)", &d, vec!["a", "ab", "ba", "a\n"]),
        (r"(?<=^)a", &d, vec!["a", "ba", "\na"]),
        (r"(?<=^)a", &ml, vec!["a", "ba", "\na", "b\u{2028}a"]),
        (r"a(?=$)", &ml, vec!["a\n", "ab", "a\r", "a\u{2029}b"]),
        (r"(?=\b)", &d, vec!["", " ", "a", " a "]),
        (r"(?<=\b)\w", &d, vec!["a", " a", "aa"]),
        (r"\w(?=\b)", &d, vec!["a", "a ", "aa"]),
        (r"a(?=\B)", &d, vec!["a", "ab", "a b"]),
        (r"(?<=\Ba)b", &d, vec!["ab", "xab", " ab"]),
        (r"(?<=a\b)", &d, vec!["a", "ab", "a-"]),
        (r"(?=\ba\b)", &d, vec!["a", "ba", "b a b"]),
        (r"(?<=\b.)\B", &d, vec!["ab", "a b", " ", "a"]),
        (r"(?=^.$)", &ml, vec!["a", "ab", "a\nb", "ab\nc"]),
        (r"(?<=^.$)", &ml, vec!["a", "ab", "a\nb", "ab\nc"]),
        (
            r"(?=s\b)",
            &ic,
            vec!["s", "\u{17F}", "s\u{17F}", "\u{17F} "],
        ),
        (r"(?<=\bk)", &ic, vec!["k", "\u{212A}", "a\u{212A}", " K"]),
        (r"(?<!^)(?<!\n)x", &d, vec!["x", "\nx", "ax"]),
        (r"^(?=(?:.\B)*$)", &d, vec!["", "ab", "a b", "a"]),
    ];
    let cases = cases
        .into_iter()
        .map(|(p, o, s)| {
            (
                p.to_string(),
                o.clone(),
                s.into_iter().map(String::from).collect(),
            )
        })
        .collect();
    let n = against_reference(cases);
    assert!(n > 60);
}

/// Astral code points are one boundary each; line terminators split lines
/// for `.`, `^` and `$` inside bodies.
#[test]
fn astral_and_line_terminators() {
    let astral = "\u{1F600}";
    assert!(m("^(?=.$)", astral));
    assert!(m("(?<=^.)$", astral));
    assert!(!m("(?<=^..)$", astral));
    assert!(m(&format!("(?<={astral})a"), &format!("{astral}a")));
    assert!(!m(&format!("(?<!{astral})a"), &format!("{astral}a")));
    assert_eq!(bits(&rows("(?<=.)", "\u{10400}\n\u{10400}")[0]), "0101");
    assert_eq!(bits(&rows("(?=.)", "\u{10400}\n\u{10400}")[0]), "1010");
    assert_eq!(bits(&rows("(?=[^])", "\u{10400}\n")[0]), "110");
    let mut cases = Vec::new();
    for p in [
        "(?<=.)$",
        "^(?=.*$)",
        "(?=.\\n)",
        "(?<=[\\n\\r\\u2028\\u2029])",
        "(?<!.)",
        "(?=[^]{2}$)",
        "\\u{10400}(?=\\u{10400})",
        "(?<=\\u{1F600}{2})",
    ] {
        let subjects = [
            "",
            "\n",
            "a\nb",
            "\r\n",
            "\u{2028}",
            "a\u{2029}",
            "\u{10400}\u{10400}",
            "\u{1F600}\u{1F600}x",
            "x\u{10400}\n",
        ];
        for ml in [false, true] {
            let mut o = Options::new();
            o.multiline = ml;
            for s in [false, true] {
                o.dot_all = s;
                cases.push((
                    p.to_string(),
                    o.clone(),
                    subjects.iter().map(|s| s.to_string()).collect(),
                ));
            }
        }
    }
    assert!(against_reference(cases) > 200);
}

/// The two row forms around their boundary: up to 63 code points (64
/// boundaries) one `u64` a row on the stack; past it two or more words a
/// row, on the stack while k·w fits [`STACK_WORDS`] and on the heap
/// beyond; every lookaround's truth at the first and last boundaries,
/// where a word ends, checked against the reference matcher.
#[test]
fn the_row_forms_at_64_boundaries() {
    assert_eq!(
        with_rows(1, 63, STACK_WORDS, &mut NoCount, |b, w, _| (b.len(), w)),
        (1, 1)
    );
    assert_eq!(
        with_rows(1, 64, STACK_WORDS, &mut NoCount, |b, w, _| (b.len(), w)),
        (2, 2)
    );
    assert_eq!(
        with_rows(64, 63, STACK_WORDS, &mut NoCount, |b, w, _| (b.len(), w)),
        (64, 1)
    );
    assert_eq!(
        with_rows(64, 64, STACK_WORDS, &mut NoCount, |b, w, _| (b.len(), w)),
        (128, 2)
    );
    assert_eq!(
        with_rows(3, 200, STACK_WORDS, &mut NoCount, |b, w, _| (b.len(), w)),
        (12, 4)
    );
    assert_eq!(
        with_rows(0, 5, STACK_WORDS, &mut NoCount, |b, w, _| (b.len(), w)),
        (0, 1)
    );
    let mut cases = Vec::new();
    let patterns = [
        "(?<=a)$",
        "^(?=a)",
        "(?<!b)$",
        "^(?!b)",
        "(?<=ab)b(?=a)",
        "(?=b$)",
        "(?<=^a)",
        "^(?=(?:a|b)*$)(?!.*bb)",
        "(?<=b(?=a))a$",
        "^(?:(?!bab).)*$",
        "(?:(?<=a)b|(?<!a)a){5}$",
    ];
    for p in patterns {
        let mut subjects = Vec::new();
        for n in [0usize, 1, 62, 63, 64, 65, 66, 127, 128, 129, 200] {
            for fill in ["a", "ab", "b", "abb"] {
                let s: String = fill.chars().cycle().take(n).collect();
                subjects.push(s);
            }
            // One `b` at each end of a run of `a`s.
            if n >= 2 {
                let mut s = "b".to_string();
                s.push_str(&"a".repeat(n - 2));
                s.push('b');
                subjects.push(s);
            }
        }
        cases.push((p.to_string(), Options::new(), subjects));
    }
    assert!(against_reference(cases) > 400);
    // Rows read across a word: the last boundaries of 64- to 66-point
    // subjects.
    for n in 62..=130usize {
        let s = "a".repeat(n);
        let r = rows("(?<=a)(?!a)", &s);
        assert_eq!(r[0].iter().filter(|&&b| b).count(), n, "{n}");
        assert!(!r[0][0] && r[0][n], "{n}");
        assert_eq!(r[1].iter().filter(|&&b| b).count(), 1, "{n}");
        assert!(r[1][n], "{n}");
    }
}

/// Through the public API: patterns with lookarounds compile, and each
/// verdict is L3's.
#[test]
fn through_the_api() {
    for (p, yes, no) in [
        (
            "^(?!variables$).+$",
            vec!["x", "variable", "variablesx"],
            vec!["variables", ""],
        ),
        (
            r"^(?!org\.bukkit\.)[a-z.]+$",
            vec!["org.foo", "orgx.bukkit."],
            vec!["org.bukkit.x", "A"],
        ),
        (r"^(?!.*\.\.)[a-z.]+$", vec!["a.b.c"], vec!["a..b"]),
        (r"(?<![\w.])x", vec!["x", " x"], vec!["ax", ".x"]),
    ] {
        let r = Regex::new(p).unwrap_or_else(|e| panic!("{p:?}: {e}"));
        for s in yes {
            assert!(r.is_match(s), "{p:?} on {s:?}");
        }
        for s in no {
            assert!(!r.is_match(s), "{p:?} on {s:?}");
        }
    }
}

/// The step bound on adversarial lookaround patterns: many lookarounds,
/// deep nesting, lookarounds in counted repetitions, bodies that pile up
/// threads, on subjects of up to a few thousand code points, past the row
/// form's 64 boundaries.
#[test]
fn step_bound_on_adversarial_patterns() {
    let a = |n: usize| "a".repeat(n);
    let mut many = String::new();
    for i in 0..64 {
        many.push_str(&format!("(?=a{{0,{}}}b)", i % 7));
    }
    let mut deep = String::from("a");
    for i in 0..30 {
        deep = if i % 2 == 0 {
            format!("(?=(?:a|{deep})*b)")
        } else {
            format!("(?<!(?:a|{deep})*c)")
        };
    }
    let cases: Vec<(String, String)> = vec![
        ("(?=(a|a)*b)".into(), a(3000)),
        ("(?<=(a*)*b)".into(), a(3000)),
        ("^(?:(?!b).)*$".into(), a(3000)),
        ("(?:(?=a*b)a){1000}".into(), a(2000)),
        ("(?:a(?!a{0,50}b)){100}c".into(), a(2000)),
        ("(?<=(?:a|b){100})c".into(), a(2000)),
        (many, a(1000)),
        (deep, a(1000)),
        ("(?=.*(?=.*(?=.*(?=.*b))))".into(), a(3000)),
        ("(?:(?<=\\b\\w+\\b\\s*)a)+x".into(), a(2000) + " "),
        ("^(?=(?:a?){30}a{30})".into(), a(30)),
        ("(?!(?:a|b){30000})".into(), a(200)),
    ];
    println!(
        "{:<30} {:>3} {:>6} {:>5} {:>10} {:>16} {:>6} {:>5} {:>9} {:>9}",
        "pattern",
        "k",
        "E",
        "n",
        "L3 steps",
        "4(k+1)(E+1)(n+1)",
        "ratio",
        "on L1",
        "plan",
        "(k+1)(n+1)"
    );
    let mut worst = 0f64;
    for (p, s) in &cases {
        let (nfa, looks, e, k) = build(p, &Options::default());
        let n = s.chars().count() as u64;
        let mut l3 = Steps::default();
        let want = looks.run_l3(&nfa, s, &mut l3);
        let mut planned = Steps::default();
        assert_eq!(looks.run(&nfa, s, &mut planned), want, "{p:?}");
        let bound = 4 * (k + 1) * (e + 1) * (n + 1);
        assert!(l3.0 <= bound, "{p:?}: {} > {bound}", l3.0);
        assert!(planned.0 <= bound, "{p:?}: {} > {bound}", planned.0);
        let all_l1 = looks.main.is_ok() && looks.passes_on_l1() == looks.len();
        if all_l1 {
            assert!(planned.0 <= (k + 1) * (n + 1), "{p:?}: {}", planned.0);
        }
        let ratio = l3.0 as f64 / bound as f64;
        worst = worst.max(ratio);
        let short: String = p.chars().take(30).collect();
        println!(
            "{:<30} {:>3} {:>6} {:>5} {:>10} {:>16} {:>6.3} {:>2}+{:<2} {:>9} {:>9}",
            short,
            k,
            e,
            n,
            l3.0,
            bound,
            ratio,
            looks.passes_on_l1(),
            u8::from(looks.main.is_ok()),
            planned.0,
            (k + 1) * (n + 1)
        );
    }
    println!("worst L3 ratio: {worst:.3}");
}

/// Which passes run on L1: small bodies in both directions, with
/// assertions and inner lookarounds as bits; the main pass on L1 with up
/// to the most bits a symbol holds, and on L3 past them; everything on L3
/// under a budget of two states; and the budget shared by the pattern's
/// automata.
#[test]
fn the_plan_of_the_passes() {
    let plan = |p: &str, o: &Options| {
        let (_, looks, _, _) = build(p, o);
        (looks.passes_on_l1(), looks.main.is_ok(), looks.len())
    };
    let d = Options::new();
    assert_eq!(plan("(?=abc)", &d), (1, true, 1));
    assert_eq!(plan("(?<=a\\b)(?!$)x", &d), (2, true, 2));
    assert_eq!(plan("^(?!.*%(?![0-9A-F]{2}))\\S+$", &d), (2, true, 2));
    let six: String = (0..6).map(|i| format!("(?=a{{{i}}})")).collect();
    assert_eq!(plan(&six, &d), (6, true, 6));
    let seven: String = (0..7).map(|i| format!("(?=a{{{i}}})")).collect();
    assert_eq!(plan(&seven, &d), (7, false, 7));
    let r = Regex::new(&seven).unwrap();
    assert!(format!("{r:?}").contains("L3 main pass"), "{r:?}");
    let r = Regex::new("(?=abc)").unwrap();
    assert!(format!("{r:?}").contains("L1 main pass"), "{r:?}");
    let mut two = Options::new();
    two.max_dfa_states = 2;
    assert_eq!(plan("(?=abc)(?<!x)", &two), (0, false, 2));
    // The bytes are shared: a budget that one pass's table fills leaves
    // the others on L3.
    let (_, looks, _, _) = build("(?=abc)", &d);
    let one = looks.passes[0].dfa().as_ref().unwrap().bytes();
    let mut tight = Options::new();
    tight.max_dfa_bytes = u32::try_from(one).unwrap();
    let (passes, main, k) = plan("(?=abc)(?=abc)(?=abc)", &tight);
    assert_eq!(k, 3);
    assert!(passes < 3 && !main, "{passes} {main}");
    // Whatever the budget, the tables built stay within it in all.
    for budget in [64u32, 256, 1024, 4096, 1 << 18] {
        let mut o = Options::new();
        o.max_dfa_bytes = budget;
        for p in ["(?=abc)(?=abc)(?=abc)", "^(?!a\\b)(?<=^)(?=.*b$)x", &seven] {
            let (_, looks, _, _) = build(p, &o);
            let total: usize = looks
                .passes
                .iter()
                .map(Pass::dfa)
                .chain([&looks.main])
                .filter_map(|d| d.as_ref().ok().map(Dfa::bytes))
                .sum();
            assert!(total <= budget as usize, "{p:?}: {total} > {budget}");
        }
    }
    for p in ["(?=abc)(?<!x)", &seven, "(?=abc)(?=abc)(?=abc)"] {
        for o in [&d, &two, &tight] {
            for s in ["", "abc", "xabc", "abcabc", "ab"] {
                assert_eq!(verdict(p, o, s), verdict(p, &d, s), "{p:?} on {s:?}");
            }
        }
    }
}

/// The boundary-0 shortcut: which lookaheads take it, their verdicts
/// against the reference matcher, and the bit at boundary 0 against the
/// full pass (`rows`).
#[test]
fn the_boundary_0_shortcut() {
    let shortcut = |p: &str, o: &Options| -> Vec<bool> {
        let (_, looks, _, _) = build(p, o);
        looks.passes.iter().map(|x| x.first().is_some()).collect()
    };
    let d = Options::new();
    let mut ml = Options::new();
    ml.multiline = true;
    assert_eq!(shortcut("^(?!variables$).+$", &d), [true]);
    assert_eq!(shortcut("^(?!a)(?=b)", &d), [true, true]);
    // Before the `^`: read at every boundary, but past 0 the thread dies at
    // the `^` whatever the bit.
    assert_eq!(shortcut("(?!a)^b", &d), [true]);
    // Read after a code point is consumed, or not anchored, or a
    // lookbehind, or read by another lookaround's body, or under `m`.
    assert_eq!(shortcut("^a(?!b)", &d), [false]);
    assert_eq!(shortcut("(?!a)b", &d), [false]);
    assert_eq!(shortcut("^(?!a)|b", &d), [false]);
    assert_eq!(shortcut("^(?<!a)b", &d), [false]);
    assert_eq!(shortcut("^(?=(?!a)b)", &d), [false, true]);
    assert_eq!(shortcut("^(?:(?!a).)*$", &d), [false]);
    assert_eq!(shortcut("^(?!a)", &ml), [false]);
    let r = Regex::new("^(?!variables$).+$").unwrap();
    assert!(
        format!("{r:?}").contains("1 by the boundary-0 shortcut"),
        "{r:?}"
    );
    let mut cases = Vec::new();
    for p in [
        "^(?!variables$).+$",
        "^(?!a)(?=b)",
        "(?!a)^b",
        "^(?=(?!a)b)",
        "(?=a)(?!ab)^a",
        r"^(?!.*\.\.)[a-z.]+$",
        r"^(?!.*%(?![0-9A-F]{2}))\S*$",
        "^(?:(?!a)|b)(?=b*$)",
        "^(?=.*\\b$)",
    ] {
        let subjects: Vec<String> = [
            "",
            "a",
            "b",
            "ab",
            "ba",
            "bb",
            "variables",
            "variable",
            "a..b",
            "a.b",
            "%41x",
            "%4x",
            "b ",
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        for s in &subjects {
            let _ = rows(p, s);
        }
        cases.push((p.to_string(), d.clone(), subjects));
    }
    // The shortcut's conditions at their edges: the lookahead in a loop
    // with the `^`, in an alternative with it, in a loop of its own before
    // it; `^` under `m`, a line start, before which no shortcut may be
    // taken, and `(?-m:^)` under `m`, the input's start, after which it
    // is. Each with and without the `m` flag, on subjects where a bit past
    // boundary 0 would decide if the shortcut were taken where it may not
    // be (a line start after a line terminator, a lookahead true or false
    // further on).
    let edges: [(&str, [bool; 2]); 5] = [
        ("(?:(?!a)^)+b", [true, false]),
        ("(?:(?=a)|^)^b", [true, false]),
        ("(?:(?=a))*^b", [true, false]),
        ("(?m:^)(?!a)b", [false, false]),
        ("(?-m:^)(?!a)b", [true, true]),
    ];
    let subjects: Vec<String> = [
        "", "a", "b", "ab", "ba", "bb", "aab", "\nb", "\na", "a\nb", "b\nb", "\nab", "a\nab",
        "ab\nb", "\n\nb",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    for (p, want) in edges {
        for (o, want) in [(&d, want[0]), (&ml, want[1])] {
            assert_eq!(shortcut(p, o), [want], "{p:?} (m: {})", o.multiline);
            for s in &subjects {
                let _ = rows_with(p, o, s);
            }
            cases.push((p.to_string(), o.clone(), subjects.clone()));
        }
    }
    assert!(against_reference(cases) > 250);
}

/// The compiled size of the shape that took half a gibibyte (503,786,142
/// bytes) when every NFA held a copy of all the IR's intervals: `^`, 64
/// lookaheads, each of eleven sets of hundreds of intervals, every set
/// distinct (`\p{L}` and one symbol that is not a letter), 7,297 bytes
/// of pattern. Each NFA holds only the sets it reads, and the shortcut's
/// reversed body is built only for the checks (and not counted), so the
/// whole is a small constant times the pattern's length, plus the IR's
/// intervals twice (the IR's, and the NFAs' in all) and the DFAs'
/// tables (within `max_dfa_bytes` in all, twice that with the room their
/// vectors keep to grow), whatever k.
#[test]
fn compiled_size_is_bounded() {
    let mut p = String::from("^");
    let mut symbol = 0x2200u32;
    for _ in 0..64 {
        p.push_str("(?=");
        for _ in 0..11 {
            let c = char::from_u32(symbol).unwrap();
            p.push_str(&format!("[\\p{{L}}{c}]"));
            symbol += 1;
        }
        p.push(')');
    }
    let r = Regex::new(&p).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(r.ir.lookarounds, 64);
    let intervals = r.ir.ranges.len();
    let bytes = r.heap_bytes();
    let tables = Options::new().max_dfa_bytes as usize;
    println!(
        "{} pattern bytes, {intervals} intervals ({} bytes): {bytes} bytes compiled",
        p.len(),
        intervals * 8
    );
    assert!(intervals > 400_000, "{intervals}");
    assert!(
        bytes <= 64 * p.len() + 2 * 8 * intervals + 2 * tables,
        "{bytes} bytes for {} pattern bytes and {intervals} intervals",
        p.len()
    );
}

/// The budget shared by a pattern's automata: the main pass is built
/// first, and each automaton may spend only its share of the work left,
/// so two passes refused after spending all they were allowed leave a
/// trivial main pass its L1 (it went to L3 when the passes came first and
/// a refusal was charged a whole DFA's limit). The verdicts stay L3's.
#[test]
fn a_refusal_leaves_the_main_pass_its_share() {
    let mut o = Options::new();
    o.max_dfa_states = 8;
    let p = "(?<=[ab]{0,10000})(?<=[ac]{0,10000})x";
    let (_, looks, _, _) = build(p, &o);
    assert!(looks.main.is_ok(), "{:?}", looks.main);
    println!(
        "{p:?} under 8 states: the passes {:?}",
        looks
            .passes
            .iter()
            .map(|x| x.dfa().as_ref().err())
            .collect::<Vec<_>>()
    );
    for s in ["", "x", "ax", "bx", "cx", "abx", "acx", "dx", "a", "xa"] {
        assert_eq!(verdict(p, &o, s), s.contains('x'), "{p:?} on {s:?}");
    }
    // A budget of no work at all: nothing is built, and nothing fails.
    let mut none = Options::new();
    none.max_dfa_states = 0;
    let (_, looks, _, _) = build(p, &none);
    assert!(looks.main.is_err() && looks.passes_on_l1() == 0);
    assert!(verdict(p, &none, "abx") && !verdict(p, &none, "ab"));
}

/// 64 nested lookarounds, the default limit, alternating in direction,
/// through the public API, on subjects of 62 to 200 code points: past 63
/// code points the rows of 64 lookarounds leave one word each on the stack
/// for two words each on the heap. The innermost, `(?<=b)`, holds at
/// boundary j when code point j - 1 is `b`; each lookbehind
/// `(?<=L.)` asks L one boundary back, each lookahead `(?=.{3}L)` three on,
/// and the outermost `(?=.L)` one on: so the outermost holds at boundary i
/// when code point i + 62 is `b` (32 lookaheads, 94 on, and 31 lookbehinds
/// back), with every boundary between i and i + 63 read. So `^L` matches
/// when code point 62 is `b`, and `L` when one at 62 or later is. Each
/// verdict is checked against that, against L3 (every pass in full) and
/// against the reference matcher (the bodies are deterministic, so it
/// takes linear time).
#[test]
fn sixty_four_nested_lookarounds_at_the_row_forms_edge() {
    let mut inner = String::from("(?<=b)");
    for level in 2..=64 {
        inner = if level % 2 == 1 {
            format!("(?<={inner}.)")
        } else if level == 64 {
            format!("(?=.{inner})")
        } else {
            format!("(?=.{{3}}{inner})")
        };
    }
    let anchored = format!("^{inner}");
    let lengths = [62usize, 63, 64, 65, 66, 100, 127, 128, 129, 200];
    let mut subjects: Vec<String> = Vec::new();
    for &n in &lengths {
        subjects.push("a".repeat(n));
        for at in [0usize, 61, 62, 63, 64, 65, 127, 128] {
            if at < n {
                let mut s: Vec<char> = "a".repeat(n).chars().collect();
                s[at] = 'b';
                subjects.push(s.into_iter().collect());
            }
        }
    }
    let checked = big_stack(move || {
        let mut checked = 0;
        for (p, anchored) in [(&anchored, true), (&inner, false)] {
            let r = Regex::new(p).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(r.ir.lookarounds, 64);
            let crate::Plan::Look(l) = &r.plan else {
                panic!("{r:?}")
            };
            // The outermost lookahead takes the shortcut in `^L`.
            assert_eq!(l.shortcuts(), usize::from(anchored), "{r:?}");
            assert!(l.passes_on_l1() == 64 && l.main.is_ok(), "{r:?}");
            let f = Reference::new(p, &Options::new()).unwrap();
            for s in &subjects {
                let c: Vec<char> = s.chars().collect();
                let want = if anchored {
                    c.get(62) == Some(&'b')
                } else {
                    c.iter().skip(62).any(|&x| x == 'b')
                };
                let n = c.len();
                assert_eq!(r.is_match(s), want, "{anchored} on {n}: {s:?}");
                assert_eq!(r.run_l3(s, &mut NoCount), want, "L3, {anchored} on {n}");
                assert_eq!(
                    f.is_match(s, 50_000_000),
                    Some(want),
                    "the reference, {anchored} on {n}"
                );
                let d = r.compare_look_rungs(s);
                assert!(d.differences.is_empty(), "{n}: {:?}", d.differences);
                checked += 1;
            }
        }
        checked
    });
    assert!(checked > 120, "{checked}");
}
