//! L1 on its own: the alphabet against every scalar value, verdicts against
//! L3 at every kind of boundary, minimal state counts on patterns whose
//! minimal DFA is known, minimisation against a naive refinement (Moore's)
//! on generated patterns, the validator, the budget, and the step bound.

use super::*;
use crate::common::gen::{self, Features, Rng};
use crate::ir::lower;
use crate::parse::parse;
use crate::pikevm::{self, Steps};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};
use std::println;

fn nfa_with(p: &str, o: &Options) -> Nfa {
    let ir = lower(&parse(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}")), o)
        .unwrap_or_else(|e| panic!("{p:?}: {e}"));
    Nfa::new(&ir).unwrap_or_else(|e| panic!("{p:?}: {e:?}"))
}

fn nfa(p: &str) -> Nfa {
    nfa_with(p, &Options::default())
}

fn dfa(p: &str) -> Dfa {
    Dfa::new(&nfa(p), &Options::default()).unwrap_or_else(|e| panic!("{p:?}: {e:?}"))
}

fn flags(m: bool, s: bool) -> Options {
    let mut o = Options::new();
    o.multiline = m;
    o.dot_all = s;
    o
}

/// Every scalar value: two code points of one class are in the same sets
/// of the NFA (and, where the pattern's assertions read them, the same
/// kind); and the classes are exactly the distinct membership vectors, so
/// the partition is the coarsest one.
#[test]
fn the_alphabet_partitions_every_scalar_value() {
    for (p, o) in [
        ("a", flags(false, false)),
        ("[a-z]+\\d|.x", flags(false, false)),
        (
            "[^\\u{100}-\\u{D7FF}][\\u{E000}-\\u{10FFFF}]",
            flags(false, false),
        ),
        ("\\s\\S\\w\\W", flags(false, false)),
        ("\\bfoo\\B", flags(false, false)),
        ("^a$|[\\u{1F600}-\\u{1F64F}]", flags(true, false)),
        ("[\\u{D7FF}\\u{E000}]x[^\\u{D7FF}]", flags(false, false)),
        ("[]|[^]", flags(false, false)),
        (".", flags(false, true)),
    ] {
        let n = nfa_with(p, &o);
        let d = Dfa::new(&n, &o).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
        let sets: Vec<&[(u32, u32)]> = n
            .insts
            .iter()
            .filter_map(|i| match *i {
                Inst::Set { first, len, .. } => Some(n.set(first, len)),
                _ => None,
            })
            .collect();
        let word = n.insts.iter().any(|i| {
            matches!(
                i,
                Inst::Assert(Assertion::WordBoundary | Assertion::NotWordBoundary, _)
            )
        });
        let line = n.insts.iter().any(|i| {
            matches!(
                i,
                Inst::Assert(Assertion::LineStart | Assertion::LineEnd, _)
            )
        });
        let a = d.alphabet();
        let mut seen: Vec<Option<Vec<bool>>> = vec![None; a.len()];
        let mut vectors: BTreeSet<Vec<bool>> = BTreeSet::new();
        for c in (0..=MAX).filter_map(char::from_u32) {
            let cp = u32::from(c);
            let mut v: Vec<bool> = sets.iter().map(|s| set_contains(s, cp)).collect();
            if word {
                v.push(set_contains(set::WORD, cp));
            }
            if line {
                v.push(set_contains(set::LINE_TERMINATOR, cp));
            }
            let k = a.class(c);
            assert!(k < a.len(), "{p:?}: {c:?} has class {k}");
            match &seen[k] {
                None => seen[k] = Some(v.clone()),
                Some(w) => assert_eq!(&v, w, "{p:?}: {c:?} in class {k}"),
            }
            vectors.insert(v);
        }
        assert!(seen.iter().all(Option::is_some), "{p:?}: an empty class");
        assert_eq!(vectors.len(), a.len(), "{p:?}: not the coarsest partition");
    }
}

/// Strings that reach every kind of boundary: both ends, line
/// terminators, word and non-word neighbours, non-ASCII and astral code
/// points.
const STRINGS: &[&str] = &[
    "",
    "a",
    "b",
    "ab",
    "ba",
    "abc",
    "aab",
    "abab",
    "a\nb",
    "a\rb\n",
    "\n",
    "\u{2028}a\u{2029}",
    "a b",
    " a ",
    "_a1",
    "\u{e9}a\u{e9}",
    "\u{1F600}",
    "a\u{1F600}b",
    "xyz",
    "aaaaaaaaab",
    "1-2",
    "--",
    "a-",
];

#[test]
fn agrees_with_l3() {
    let mut patterns: Vec<(&str, bool, bool)> = Vec::new();
    for p in [
        "",
        "a",
        "ab|ba",
        "^a",
        "a$",
        "^ab$",
        "^$",
        "$",
        "^",
        "[]",
        "a*",
        "a+b",
        "(?:a|b)*c",
        "^(?:a|b)*$",
        "\\b",
        "\\B",
        "\\ba",
        "a\\b",
        "\\Ba\\B",
        "^\\b\\w+\\b$",
        "(?:^|-)a(?:-|$)",
        "(?:\\b|$)",
        "^(?:\\b[a-z]+\\b\\s?)+$",
        ".",
        "^.+$",
        "a.b",
        "[^a]",
        "\\s",
        "\\S+$",
        "[\\u{1F600}-\\u{1F64F}]",
        "^[\\u{80}-\\u{10FFFF}]+$",
        "(?:a|b){2,4}",
        "a{0}",
        "(?:a?){3}a{3}",
        "^\\B$",
    ] {
        for (m, s) in [(false, false), (true, false), (false, true), (true, true)] {
            patterns.push((p, m, s));
        }
    }
    for (p, m, s) in patterns {
        let o = flags(m, s);
        let n = nfa_with(p, &o);
        for minimise in [true, false] {
            let d = Dfa::build(&n, &o, minimise).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
            for &t in STRINGS {
                let mut steps = Steps::default();
                let got = d.run(t, &mut steps);
                assert_eq!(
                    got,
                    pikevm::is_match(&n, t),
                    "{p:?} (m {m}, s {s}, minimised {minimise}) on {t:?}"
                );
                assert_eq!(got, d.is_match(t));
                assert!(steps.0 <= t.chars().count() as u64 + 1, "{p:?} on {t:?}");
            }
        }
    }
}

/// Minimal DFAs whose size is known by hand (the dead and accept states
/// always counted).
#[test]
fn minimal_state_counts() {
    for (p, states, classes) in [
        // Nothing seen, `a`, `ab`; `c` accepts at once.
        ("abc", 5, 4),
        // Nothing, `a`, `ab`, `abc` (accepts at the end only).
        ("^abc$", 6, 4),
        ("^abc", 5, 4),
        // Matches everywhere, or nowhere: the start is a special state.
        ("a*", 2, 2),
        ("", 2, 1),
        ("$", 2, 1),
        ("^", 2, 1),
        ("[]", 2, 1),
        ("$a", 2, 2),
        // One state waiting for a word character next to a non-word one.
        ("\\b", 3, 2),
        // Unanchored, only the first `a` since the last code point outside
        // [ab] counts: nothing, then 0, 1 or 2 [ab]s after it.
        ("(?:a|b)*a(?:a|b){3}", 6, 3),
        // Anchored at the end: the last four code points, 2^4.
        ("(?:a|b)*a(?:a|b){3}$", 18, 3),
        ("^(?:a|b)*a(?:a|b){3}$", 18, 3),
    ] {
        let d = dfa(p);
        assert_eq!((d.states(), d.classes()), (states, classes), "{p:?}: {d:?}");
    }
}

/// Moore's refinement, the naive one: the number of classes of states with
/// the same future, over all states, reachable or not.
fn moore(table: &[u16], eoi: &[bool], stride: usize) -> usize {
    let n = eoi.len();
    let mut block: Vec<usize> = eoi.iter().map(|&f| usize::from(f)).collect();
    let mut count = block.iter().collect::<BTreeSet<_>>().len();
    loop {
        let mut ids: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
        let mut next = vec![0; n];
        for q in 0..n {
            let mut sig = vec![block[q]];
            sig.extend(
                table[q * stride..(q + 1) * stride]
                    .iter()
                    .map(|&t| block[usize::from(t)]),
            );
            let len = ids.len();
            next[q] = *ids.entry(sig).or_insert(len);
        }
        let new_count = ids.len();
        block = next;
        if new_count == count {
            return count;
        }
        count = new_count;
    }
}

/// Valmari and Lehtinen's minimisation finds as many states as Moore's on
/// the unminimised DFAs of generated patterns, and the two DFAs agree with
/// each other and with L3 on generated subjects.
#[test]
fn minimisation_agrees_with_moore() {
    let mut rng = Rng::new(0x5EED_E2B0_0003);
    let regular = Features {
        lookaround: false,
        backreference: false,
        unicode: false,
    };
    let (mut built, mut shrunk) = (0usize, 0usize);
    for _ in 0..1_500 {
        let p = gen::pattern(&mut rng, regular);
        let o = flags(p.multiline, p.dot_all);
        let Ok(ast) = parse(&p.source, &o) else {
            continue;
        };
        let Ok(ir) = lower(&ast, &o) else { continue };
        let Ok(n) = Nfa::new(&ir) else { continue };
        let (Ok(raw), Ok(min)) = (Dfa::build(&n, &o, false), Dfa::build(&n, &o, true)) else {
            continue;
        };
        built += 1;
        let want = moore(&raw.table, &raw.eoi, raw.stride);
        assert_eq!(min.states(), want, "{:?} /{}", p.source, p.flags());
        assert!(min.states() <= raw.states());
        shrunk += usize::from(min.states() < raw.states());
        for _ in 0..6 {
            let s = gen::subject(&mut rng, 12);
            let want = pikevm::is_match(&n, &s);
            assert_eq!(raw.is_match(&s), want, "{:?} on {s:?}", p.source);
            assert_eq!(min.is_match(&s), want, "{:?} on {s:?}", p.source);
        }
    }
    println!("minimisation: {built} DFAs, {shrunk} made smaller");
    assert!(built > 1_000 && shrunk > 100, "{built} {shrunk}");
}

#[test]
fn the_validator_rejects_bad_tables() {
    let good = dfa("(?:a|b)*c");
    assert!(good.check());
    let bad = |f: &dyn Fn(&mut Dfa)| {
        let mut d = good.clone();
        f(&mut d);
        assert!(!d.check(), "{d:?}");
    };
    let n = u16::try_from(good.states()).unwrap();
    bad(&|d| d.table[2 * d.stride] = n);
    bad(&|d| d.start = n);
    bad(&|d| d.table[0] = ACCEPT);
    bad(&|d| d.table[d.stride] = DEAD);
    bad(&|d| d.eoi[0] = true);
    bad(&|d| d.eoi[1] = false);
    bad(&|d| {
        d.eoi.pop();
    });
    bad(&|d| {
        d.table.pop();
    });
    bad(&|d| d.stride += 1);
    bad(&|d| d.alphabet.ascii[b'c' as usize] = 200);
    bad(&|d| d.alphabet.starts[0] = 129);
    bad(&|d| d.alphabet.starts.push(5));
    bad(&|d| d.alphabet.classes.push(0));
    bad(&|d| d.alphabet.classes[0] = 9);
    bad(&|d| d.alphabet.len = 0);
    bad(&|d| d.alphabet.len = 256);
}

/// A pattern whose subset construction needs 2^11 + 2 states keeps L3
/// under the default budget, and `Regex` still answers correctly; so do one
/// whose minimal DFA is over the budget too, one over a small byte budget,
/// one with too many classes, and one over the work limit.
#[test]
fn the_budget_keeps_l3() {
    let o = Options::default();
    // The budget counts the states of the subset construction, before
    // minimisation: here every set of positions of an `a` among the last
    // eleven [ab]s, although the minimal DFA has 14 states.
    for p in ["(?:a|b)*a(?:a|b){11}", "(?:a|b)*a(?:a|b){11}$"] {
        assert_eq!(Dfa::new(&nfa(p), &o).unwrap_err(), Refusal::States, "{p:?}");
        let r = crate::Regex::new(p).unwrap();
        assert!(matches!(r.plan, crate::Plan::Nfa(Refusal::States)), "{r:?}");
        assert!(r.is_match(&["a", &"b".repeat(11)].concat()));
        assert!(r.is_match(&["bab", &"a".repeat(12)].concat()));
        assert!(!r.is_match(&"b".repeat(40)));
        assert!(!r.is_match(&["a", &"b".repeat(10), "c", &"b".repeat(5)].concat()));
    }
    let r = crate::Regex::new("(?:a|b)*a(?:a|b){11}$").unwrap();
    assert!(!r.is_match(&["a", &"b".repeat(12)].concat()));
    // One fewer counted copy fits the construction (2^10 + 2 states) and
    // minimises to 13: nothing, or 0 to 9 [ab]s since the first `a`.
    let n10 = nfa("(?:a|b)*a(?:a|b){10}");
    assert_eq!(Dfa::build(&n10, &o, false).unwrap().states(), 1_026);
    assert_eq!(Dfa::new(&n10, &o).unwrap().states(), 13);
    // The state budget, set low.
    let mut small = Options::new();
    small.max_dfa_states = 9;
    assert_eq!(
        Dfa::new(&nfa("(?:a|b)*a(?:a|b){3}"), &small).unwrap_err(),
        Refusal::States
    );
    small.max_dfa_states = 1;
    assert_eq!(Dfa::new(&nfa("a"), &small).unwrap_err(), Refusal::States);
    // The byte budget: 10 states of 3 classes need 10·3·2 + 10 + 128 + 5.
    let mut bytes = Options::new();
    bytes.max_dfa_bytes = 202;
    assert_eq!(
        Dfa::new(&nfa("(?:a|b)*a(?:a|b){3}"), &bytes).unwrap_err(),
        Refusal::Bytes
    );
    bytes.max_dfa_bytes = 2_000;
    let d = Dfa::new(&nfa("(?:a|b)*a(?:a|b){3}"), &bytes).unwrap();
    assert!(d.bytes() <= 2_000, "{}", d.bytes());
    bytes.max_dfa_bytes = 100;
    assert_eq!(Dfa::new(&nfa("a"), &bytes).unwrap_err(), Refusal::Bytes);
    // More than 255 classes: 300 code points apart from each other.
    let mut alts = String::from("(?:");
    for i in 0..300u32 {
        if i > 0 {
            alts.push('|');
        }
        alts.push(char::from_u32(0x100 + 2 * i).unwrap());
    }
    alts.push_str(")+!");
    assert_eq!(Dfa::new(&nfa(&alts), &o).unwrap_err(), Refusal::Classes);
    let r = crate::Regex::new(&alts).unwrap();
    assert!(
        matches!(r.plan, crate::Plan::Nfa(Refusal::Classes)),
        "{r:?}"
    );
    assert!(r.is_match("x\u{102}\u{100}!"));
    assert!(!r.is_match("x\u{101}!"));
    // 255 classes fit: 254 code points and the rest.
    let mut fit = String::from("(?:");
    for i in 0..254u32 {
        if i > 0 {
            fit.push('|');
        }
        fit.push(char::from_u32(0x100 + 2 * i).unwrap());
    }
    fit.push_str(")+");
    assert_eq!(Dfa::new(&nfa(&fit), &o).unwrap().classes(), 255);
    // A few states, each holding twenty thousand instructions: over the
    // work limit of a small state budget, within the default one.
    let wide = "(?:a*){20000}b";
    let mut work = Options::new();
    work.max_dfa_states = 8;
    assert_eq!(Dfa::new(&nfa(wide), &work).unwrap_err(), Refusal::Work);
    let d = Dfa::new(&nfa(wide), &o).unwrap();
    assert!(d.is_match("xaab") && !d.is_match("aaa"));
}

/// At most n + 1 table steps on n code points, on long strings, the
/// adversarial patterns of L3's bound test among them where they fit.
#[test]
fn step_bound() {
    let a = |n: usize| "a".repeat(n);
    let cases: Vec<(&str, String)> = vec![
        ("(a|a)*b", a(3000)),
        ("(a*)*b", a(3000)),
        ("(a+)+b", a(3000)),
        ("^(a|aa)+$", a(2999) + "b"),
        ("^(a|aa)+$", a(3000)),
        ("(?:a?){30}a{30}", a(3000)),
        ("^(?:a?){30}a{30}$", a(29)),
        (".*.*.*=.*", a(3000)),
        (".*.*.*=.*", a(1500) + "=" + &a(1500)),
        ("^(?:\\b\\w+\\b\\s*)+$", a(2000) + "!"),
        ("(?:x|.)*y", a(3000)),
        ("\\B$", "ab ".repeat(1000)),
        ("^[\\u{1F600}-\\u{1F64F}]*$", "\u{1F600}".repeat(1000)),
    ];
    println!(
        "{:<28} {:>6} {:>7} {:>7}",
        "pattern", "n", "steps", "states"
    );
    for (p, s) in &cases {
        let n = nfa(p);
        let d = Dfa::new(&n, &Options::default()).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
        let mut steps = Steps::default();
        let got = d.run(s, &mut steps);
        assert_eq!(got, pikevm::is_match(&n, s), "{p:?}");
        let len = s.chars().count() as u64;
        assert!(steps.0 <= len + 1, "{p:?}: {} steps on {len}", steps.0);
        println!("{:<28} {:>6} {:>7} {:>7}", p, len, steps.0, d.states());
    }
}

/// The DFA's `Debug` names its size, and the `Regex` that runs it says so.
#[test]
fn debug_and_dispatch() {
    let r = crate::Regex::new("^[a-z]+\\d$").unwrap();
    let s = format!("{r:?}");
    assert!(s.contains("L1, ") && s.contains("states"), "{s}");
    assert!(matches!(r.plan, crate::Plan::Dfa(_)));
    assert!(r.is_match("ab1") && !r.is_match("ab"));
}

/// Moore's refinement for a DFA with lookaround bits (`width` patterns of
/// them) and, for a pass, outputs on its transitions: the first partition
/// by the outputs (end-of-input verdicts, and for a pass every
/// transition's), refined by the targets' blocks.
fn moore_outputs(table: &[u16], eoi: &[bool], stride: usize, width: usize, pass: bool) -> usize {
    let n = eoi.len() / width;
    let mask = if pass { !OUT } else { u16::MAX };
    let mut ids: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    let mut block: Vec<usize> = (0..n)
        .map(|q| {
            let mut sig: Vec<usize> = eoi[q * width..(q + 1) * width]
                .iter()
                .map(|&e| usize::from(e))
                .collect();
            if pass {
                sig.extend(
                    table[q * stride..(q + 1) * stride]
                        .iter()
                        .map(|&t| usize::from(t & OUT != 0)),
                );
            }
            let len = ids.len();
            *ids.entry(sig).or_insert(len)
        })
        .collect();
    let mut count = ids.len();
    loop {
        let mut ids: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
        let mut next = vec![0; n];
        for q in 0..n {
            let mut sig = vec![block[q]];
            sig.extend(
                table[q * stride..(q + 1) * stride]
                    .iter()
                    .map(|&t| block[usize::from(t & mask)]),
            );
            let len = ids.len();
            next[q] = *ids.entry(sig).or_insert(len);
        }
        let new_count = ids.len();
        block = next;
        if new_count == count {
            return count;
        }
        count = new_count;
    }
}

/// Lookaround passes on L1 (a Mealy machine, read left to right for a
/// lookbehind and right to left on the reversed NFA for a lookahead, the
/// inner lookarounds as input bits) and the main pass reading the rows:
/// on generated patterns with lookarounds, under arbitrary rows for the
/// lookarounds they read (random bits, not only consistent ones), each
/// DFA, minimised and not, gives L3's row at every boundary and L3's
/// verdict; minimisation finds as many states as Moore's refinement.
#[test]
fn passes_and_main_passes_with_bits_agree_with_l3() {
    use crate::ir::IrKind;
    use crate::look::Table;
    let mut rng = Rng::new(0x5EED_E600_0003);
    let f = Features {
        lookaround: true,
        backreference: false,
        unicode: false,
    };
    let (mut passes, mut mains, mut rows_checked, mut shrunk) = (0usize, 0usize, 0usize, 0usize);
    for _ in 0..3_000 {
        let p = gen::pattern(&mut rng, f);
        let o = flags(p.multiline, p.dot_all);
        let Ok(ast) = parse(&p.source, &o) else {
            continue;
        };
        let Ok(ir) = lower(&ast, &o) else { continue };
        if ir.lookarounds == 0 {
            continue;
        }
        let k = ir.lookarounds as usize;
        let sizes = ir.sizes();
        let main = Nfa::new(&ir).unwrap();
        // (the NFA, its mode, the lookarounds it may read)
        let mut automata: Vec<(Nfa, Mode, bool)> = Vec::new();
        for (i, node) in ir.nodes.iter().enumerate() {
            if let IrKind::Look {
                behind, negative, ..
            } = node.kind
            {
                let nfa = Nfa::body(&ir, i as u32, &sizes).unwrap();
                let mode = Mode {
                    reverse: !behind,
                    pass: true,
                    anchored: false,
                };
                automata.push((nfa, mode, negative));
            }
        }
        automata.push((main, Mode::default(), false));
        for (nfa, mode, negative) in &automata {
            let built = (
                Dfa::with_mode(nfa, &o, *mode, &mut Work::one(&o), false),
                Dfa::with_mode(nfa, &o, *mode, &mut Work::one(&o), true),
            );
            let (Ok(raw), Ok(min)) = built else {
                assert!(
                    !matches!(built.0, Err(Refusal::Invalid))
                        && !matches!(built.1, Err(Refusal::Invalid)),
                    "{:?}: {built:?}",
                    p.source
                );
                continue;
            };
            let width = 1 << raw.bits;
            let want = moore_outputs(&raw.table, &raw.eoi, raw.stride, width, mode.pass);
            assert_eq!(min.states(), want, "{:?} /{} {mode:?}", p.source, p.flags());
            shrunk += usize::from(min.states() < raw.states());
            if mode.pass {
                passes += 1;
            } else {
                mains += 1;
            }
            for _ in 0..6 {
                let s = gen::subject(&mut rng, 12);
                let n = s.chars().count();
                let per_row = n / 64 + 1;
                let words: Vec<u64> = (0..k * per_row).map(|_| rng.next_u64()).collect();
                let rows = Table {
                    words: &words,
                    per_row,
                };
                if mode.pass {
                    let mut l3 = vec![0u64; per_row];
                    pikevm::pass(
                        nfa,
                        &s,
                        n,
                        mode.reverse,
                        *negative,
                        &rows,
                        &mut l3,
                        &mut NoCount,
                    );
                    for d in [&raw, &min] {
                        let mut l1 = vec![0u64; per_row];
                        let mut steps = Steps::default();
                        d.pass(&s, n, *negative, &rows, &mut l1, &mut steps);
                        let mask = if n + 1 == 64 {
                            u64::MAX
                        } else {
                            (1u64 << (n + 1)) - 1
                        };
                        assert_eq!(
                            l1[0] & mask,
                            l3[0] & mask,
                            "{:?} /{} {mode:?} on {s:?}",
                            p.source,
                            p.flags()
                        );
                        assert!(steps.0 <= n as u64 + 1);
                        rows_checked += 1;
                    }
                } else {
                    let want = pikevm::run_rows(nfa, &s, &rows, &mut NoCount);
                    for d in [&raw, &min] {
                        let mut steps = Steps::default();
                        assert_eq!(
                            d.run_rows(&s, &rows, &mut steps),
                            want,
                            "{:?} /{} on {s:?}",
                            p.source,
                            p.flags()
                        );
                        assert!(steps.0 <= n as u64 + 1);
                    }
                }
            }
        }
    }
    println!(
        "passes on L1: {passes} pass DFAs ({rows_checked} rows checked), {mains} main DFAs \
         with bits, {shrunk} made smaller by minimisation"
    );
    assert!(
        passes > 500 && mains > 300 && shrunk > 100,
        "{passes} {mains} {shrunk}"
    );
}
