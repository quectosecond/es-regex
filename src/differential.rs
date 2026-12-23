//! The rungs against each other and against the reference matcher, on
//! generated patterns and subjects (`PLAN.md`, "Testing"): the engine's set
//! semantics against ECMA-262's backtracking semantics, which tests the
//! premise of `ARCHITECTURE.md` ("The semantics the engine computes") on
//! every case rather than assuming it, and L0 (`literal.rs`) and L1
//! (`dfa.rs`) against L3 (`pikevm.rs`) wherever they apply.
//!
//! Five sets of patterns: regular ones of every kind from
//! `tests/common/gen.rs` (no lookaround, no backreference), each with
//! random flags `m` and `s`, against short random subjects; patterns of
//! L0's shapes and near misses ([`gen::shaped`]), against subjects over an
//! alphabet with every line terminator; regular ones with property
//! escapes, the `i` flag and `(?i:` modifiers (`Features::unicode`),
//! against subjects over an alphabet whose code points fold in every way
//! that matters; and the first and third again with lookarounds
//! (`Features::lookaround`: all four kinds, nested, with assertions in
//! their bodies; one pattern in four behind a leading lookahead, the
//! boundary-0 shortcut's shape), which the engine matches by one pass per
//! lookaround (`look.rs`). On those, the plan's rows (a shortcut's at
//! boundary 0) and each pass on L1 are compared with the full passes on
//! L3 on every case, and the suites count how often the shortcut is taken
//! and how often a lookaround decides the verdict (removing it changes
//! the verdict), each with a floor, so that they cannot pass on
//! lookarounds that never matter. Two more sets are patterns of the
//! bounded backreference class ([`gen::backref_class`], stage E7), over a
//! few letters and over letters whose case folding matters (one in three
//! under `i`): unset groups (an alternative not taken, forward references,
//! references inside their own group), `\k` over duplicate names, nested
//! groups, references in quantifiers, `(?i:` around a group or a
//! reference, lookarounds beside them; one in eight a near miss, which must
//! be refused for the condition it breaks. On those, every rung of the
//! product runs against the reference matcher on subjects of which most
//! are walks through the product's NFA or that of the pattern without its
//! backreferences (near a match), the product keeps a product's IR
//! invariants, and the suites count how often a backreference decides the
//! verdict (the pattern with each backreference written `(?:)` gives the
//! other), overall and by what the generator wrote, each with a floor.
//! The PRNG is seeded, so every run makes the same cases. A case the reference leaves undecided (out of fuel) is
//! counted apart; on every other, L3 must give the reference's verdict, and on every case
//! every other rung that applies must give L3's, `Regex::is_match` (the
//! rung the plan picked) included. Each case also checks L3's step bound,
//! 4·(k + 1)·(E + 1)·(n + 1) with the lookarounds' passes counted, and the
//! NFA's size bound (`pikevm.rs`, `look.rs`, `nfa.rs`), and L1's: at most
//! n + 1 table steps on n code points. Longer subjects, which the
//! exponential reference cannot take, compare the rungs with L3 alone. Run
//! with `cargo test --release differential -- --nocapture` for the counts.
//!
//! This is a test of the crate, not in `tests/`, because the reference
//! matcher is compiled for the crate's own tests only.

use crate::analysis;
use crate::common::big_stack;
use crate::common::gen::{self, Features, Pattern, Rng};
use crate::dfa::{Dfa, Refusal};
use crate::literal::Literal;
use crate::options::Options;
use crate::pikevm::Steps;
use crate::reference::Reference;
use crate::Regex;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use std::println;

/// The seed of the generated cases, fixed so that every run is the same.
const SEED: u64 = 0x5EED_E2A0_0001;
/// The seed of the shaped patterns.
const SHAPE_SEED: u64 = 0x5EED_E2B0_0001;
/// The patterns generated.
const PATTERNS: usize = 4_000;
/// The shaped patterns generated.
const SHAPED: usize = 3_000;
/// The subjects per pattern.
const SUBJECTS: usize = 8;
/// The longer subjects per pattern, for the rungs against L3 alone.
const LONG_SUBJECTS: usize = 4;
/// The reference's fuel per case.
const FUEL: u64 = 200_000;

#[derive(Debug, Default)]
struct Counts {
    patterns: usize,
    refused: usize,
    cases: usize,
    decided: usize,
    undecided: usize,
    matched: usize,
    /// Patterns with an L0 shape, and with a DFA built.
    l0_patterns: usize,
    l1_patterns: usize,
    /// Cases the reference decided on patterns with each rung.
    l0_cases: usize,
    l1_cases: usize,
    /// The longer cases, compared with L3 alone.
    long_cases: usize,
    long_l0: usize,
    long_l1: usize,
    /// The most L1 table steps seen, per code point plus one.
    l1_worst: f64,
    /// The most L3 steps seen (the lookarounds' passes and the main pass),
    /// as a share of the bound 4·(k + 1)·(E + 1)·(n + 1).
    worst: f64,
    /// Patterns with lookarounds, and the cases the reference decided on
    /// them.
    look_patterns: usize,
    look_cases: usize,
    /// The lookarounds of those patterns, and how many of their passes
    /// run on L1; the patterns whose main pass runs on L1; the cases on
    /// which every pass and the main pass ran on L1, and the most table
    /// steps one took, as a share of (k + 1)·(n + 1).
    look_passes: usize,
    look_passes_l1: usize,
    look_main_l1: usize,
    look_all_l1_cases: usize,
    look_l1_worst: f64,
    /// The patterns with a lookahead that takes the boundary-0 shortcut,
    /// and those lookaheads.
    look_shortcut_patterns: usize,
    look_shortcuts: usize,
    /// What `compare_look_rungs` compared, over every case: the plan's
    /// rows of full passes and the rows of passes on L1 against L3's at
    /// every boundary, and the rows of shortcuts at boundary 0 (a shortcut
    /// taken).
    look_rows: usize,
    look_l1_rows: usize,
    look_bit0: usize,
    /// The decided cases with lookarounds in which one decides the verdict
    /// (removing it changes the verdict), and those in which a lookahead
    /// that takes the shortcut does.
    look_deciding: usize,
    look_shortcut_deciding: usize,
}

/// The rungs of one pattern.
struct Rungs {
    regex: Regex,
    reference: Reference,
    shape: Option<Literal>,
    dfa: Option<Dfa>,
}

/// Compiles `p` for every rung; `None` if it is refused (a disagreement
/// between the engine and the reference about that recorded).
fn rungs(p: &Pattern, c: &mut Counts, failures: &mut Vec<String>) -> Option<Rungs> {
    c.patterns += 1;
    let mut o = Options::new();
    o.multiline = p.multiline;
    o.dot_all = p.dot_all;
    o.ignore_case = p.ignore_case;
    let (regex, reference) = match (
        Regex::with_options(&p.source, &o),
        Reference::new(&p.source, &o),
    ) {
        (Ok(r), Ok(f)) => (r, f),
        (Err(a), Err(b)) if a.kind() == b.kind() => {
            c.refused += 1;
            return None;
        }
        (a, b) => {
            failures.push(format!(
                "{:?} /{}: the engine says {:?}, the reference {:?}",
                p.source,
                p.flags(),
                a.err(),
                b.err()
            ));
            return None;
        }
    };
    let e = u64::from(regex.ir.expanded_size);
    let l = regex.nfa.len() as u64;
    if l > 2 * e {
        failures.push(format!("{:?}: {l} instructions, E {e}", p.source));
    }
    let shape = analysis::shape(&regex.ir);
    // A table the validator refuses, or a failed minimisation, would only
    // send the pattern to L3: here it is a failure.
    let dfa = match Dfa::new(&regex.nfa, &o) {
        Err(Refusal::Invalid) => {
            failures.push(format!("{:?}: the DFA failed its validator", p.source));
            None
        }
        d => d.ok(),
    };
    c.l0_patterns += usize::from(shape.is_some());
    c.l1_patterns += usize::from(dfa.is_some());
    c.look_patterns += usize::from(regex.ir.lookarounds > 0);
    if let crate::Plan::Look(l) = &regex.plan {
        c.look_passes += l.len();
        c.look_passes_l1 += l.passes_on_l1();
        c.look_main_l1 += usize::from(l.main.is_ok());
        c.look_shortcuts += l.shortcuts();
        c.look_shortcut_patterns += usize::from(l.shortcuts() > 0);
    }
    Some(Rungs {
        regex,
        reference,
        shape,
        dfa,
    })
}

/// Runs every rung on `s` against L3 and, if `reference`, L3 against the
/// reference matcher.
fn case(
    p: &Pattern,
    r: &Rungs,
    s: &str,
    reference: bool,
    c: &mut Counts,
    failures: &mut Vec<String>,
) -> Option<bool> {
    let e = u64::from(r.regex.ir.expanded_size);
    let n = s.chars().count() as u64;
    let mut steps = Steps::default();
    // L3, after the lookarounds' passes on L3 if the pattern has any.
    let got = r.regex.run_l3(s, &mut steps);
    let bound = r.regex.l3_bound(n);
    if steps.0 > bound {
        failures.push(format!(
            "{:?} on {s:?}: {} steps, E {e}, k {}, n {n}, over {bound}",
            p.source, r.regex.ir.lookarounds, steps.0
        ));
    }
    c.worst = c.worst.max(steps.0 as f64 / bound as f64);
    let mut others: Vec<(&str, bool)> = Vec::new();
    // A pattern with lookarounds: the plan's rows (a shortcut's at
    // boundary 0) and each pass on L1 against L3, row by row, and the
    // plan's run, with its table steps when all of it is on L1.
    let compared = r.regex.compare_look_rungs(s);
    for d in compared.differences {
        failures.push(format!("{:?} /{} on {s:?}: {d}", p.source, p.flags()));
    }
    c.look_rows += compared.rows;
    c.look_l1_rows += compared.l1_rows;
    c.look_bit0 += compared.bit0;
    let mut planned = Steps::default();
    if let Some((v, all_l1)) = r.regex.run_looks(s, &mut planned) {
        others.push(("the lookaround plan", v));
        if all_l1 {
            let k = u64::from(r.regex.ir.lookarounds);
            c.look_all_l1_cases += 1;
            c.look_l1_worst = c
                .look_l1_worst
                .max(planned.0 as f64 / ((k + 1) * (n + 1)) as f64);
            if planned.0 > (k + 1) * (n + 1) {
                failures.push(format!(
                    "{:?} on {s:?}: {} table steps, over (k + 1)·(n + 1)",
                    p.source, planned.0
                ));
            }
        }
    }
    others.push(("Regex", r.regex.is_match(s)));
    if let Some(l) = &r.shape {
        others.push(("L0", l.is_match(s)));
    }
    if let Some(d) = &r.dfa {
        let mut steps = Steps::default();
        others.push(("L1", d.run(s, &mut steps)));
        if steps.0 > n + 1 {
            failures.push(format!(
                "{:?} on {s:?}: L1 took {} table steps for {n} code points",
                p.source, steps.0
            ));
        }
        c.l1_worst = c.l1_worst.max(steps.0 as f64 / (n + 1) as f64);
    }
    for &(rung, v) in &others {
        if v != got {
            failures.push(format!(
                "{:?} /{} on {s:?}: L3 {got}, {rung} {v}",
                p.source,
                p.flags()
            ));
        }
    }
    if !reference {
        c.long_cases += 1;
        c.long_l0 += usize::from(r.shape.is_some());
        c.long_l1 += usize::from(r.dfa.is_some());
        return None;
    }
    c.cases += 1;
    let decided = r.reference.is_match(s, FUEL);
    match decided {
        None => c.undecided += 1,
        Some(want) => {
            c.decided += 1;
            c.matched += usize::from(want);
            c.l0_cases += usize::from(r.shape.is_some());
            c.l1_cases += usize::from(r.dfa.is_some());
            if let crate::Plan::Look(l) = &r.regex.plan {
                c.look_cases += 1;
                let deciding = r.regex.look_deciding(s);
                c.look_deciding += usize::from(deciding.contains(&true));
                c.look_shortcut_deciding += usize::from(
                    deciding
                        .iter()
                        .zip(&l.passes)
                        .any(|(&d, p)| d && p.first().is_some()),
                );
            }
            if got != want {
                failures.push(format!(
                    "{:?} /{} on {s:?}: L3 {got}, the reference {want}",
                    p.source,
                    p.flags()
                ));
            }
        }
    }
    decided
}

fn report(what: &str, seed: u64, c: &Counts) {
    println!(
        "{what} (seed {seed:#x}): {} patterns ({} refused by both), {} cases, {} decided \
         ({} matching, {} not), {} undecided",
        c.patterns,
        c.refused,
        c.cases,
        c.decided,
        c.matched,
        c.decided - c.matched,
        c.undecided
    );
    println!(
        "  L0: {} patterns, {} decided cases; L1: {} patterns, {} decided cases, \
         at most {:.3}·(n + 1) table steps",
        c.l0_patterns, c.l0_cases, c.l1_patterns, c.l1_cases, c.l1_worst
    );
    println!(
        "  longer subjects against L3 alone: {} cases, L0 on {}, L1 on {}",
        c.long_cases, c.long_l0, c.long_l1
    );
    println!(
        "  with lookarounds: {} patterns, {} decided cases; L3 at most {:.3} of \
         4·(k + 1)·(E + 1)·(n + 1) steps",
        c.look_patterns, c.look_cases, c.worst
    );
    if c.look_patterns > 0 {
        println!(
            "  their passes: {} of {} on L1; main pass on L1 in {} patterns; {} cases \
             entirely on L1, at most {:.3}·(k + 1)·(n + 1) table steps",
            c.look_passes_l1, c.look_passes, c.look_main_l1, c.look_all_l1_cases, c.look_l1_worst
        );
        println!(
            "  the boundary-0 shortcut: {} lookaheads in {} patterns, taken {} times; rows \
             against L3: {} of the plan's and {} on L1 at every boundary, {} shortcuts' at \
             boundary 0",
            c.look_shortcuts,
            c.look_shortcut_patterns,
            c.look_bit0,
            c.look_rows,
            c.look_l1_rows,
            c.look_bit0
        );
        println!(
            "  a lookaround decides the verdict (removing it changes it) in {} of {} decided \
             cases ({:.1}%), a shortcut's in {}",
            c.look_deciding,
            c.look_cases,
            100.0 * c.look_deciding as f64 / c.look_cases.max(1) as f64,
            c.look_shortcut_deciding
        );
    }
}

/// Generates `count` patterns with `make` and compares every rung on them.
fn compare(
    seed: u64,
    count: usize,
    make: fn(&mut Rng) -> Pattern,
    alphabet: &'static [char],
) -> (Counts, Vec<String>) {
    big_stack(move || {
        let mut rng = Rng::new(seed);
        // The longer subjects from a sequence of their own, so that the
        // patterns and short subjects stay those of earlier stages.
        let mut long_rng = Rng::new(!seed);
        let mut c = Counts::default();
        let mut failures: Vec<String> = Vec::new();
        for _ in 0..count {
            let p = make(&mut rng);
            let subjects: Vec<String> = (0..SUBJECTS)
                .map(|_| gen::subject_from(&mut rng, alphabet, 8))
                .collect();
            let long: Vec<String> = (0..LONG_SUBJECTS)
                .map(|_| gen::subject_from(&mut long_rng, alphabet, 40))
                .collect();
            let Some(r) = rungs(&p, &mut c, &mut failures) else {
                continue;
            };
            for s in &subjects {
                case(&p, &r, s, true, &mut c, &mut failures);
            }
            for s in &long {
                case(&p, &r, s, false, &mut c, &mut failures);
            }
        }
        (c, failures)
    })
}

fn regular(rng: &mut Rng) -> Pattern {
    gen::pattern(
        rng,
        Features {
            lookaround: false,
            backreference: false,
            unicode: false,
        },
    )
}

#[test]
fn l3_agrees_with_the_reference_matcher() {
    let (counts, failures) = compare(SEED, PATTERNS, regular, gen::ALPHABET);
    report("The rungs against the reference", SEED, &counts);
    assert!(
        failures.is_empty(),
        "{} disagreements:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // The generator and the subjects exercise both verdicts, nearly all
    // cases are decided, and nearly every pattern gets a DFA.
    assert!(counts.decided > PATTERNS * SUBJECTS * 9 / 10, "{counts:?}");
    assert!(counts.matched > counts.decided / 5, "{counts:?}");
    assert!(
        counts.decided - counts.matched > counts.decided / 5,
        "{counts:?}"
    );
    assert!(
        counts.l1_patterns > (counts.patterns - counts.refused) * 9 / 10,
        "{counts:?}"
    );
}

/// L0's shapes, and near misses, against L1, L3 and the reference.
#[test]
fn shapes_agree_with_the_other_rungs() {
    let (counts, failures) = compare(SHAPE_SEED, SHAPED, gen::shaped, gen::SHAPE_ALPHABET);
    report("Shaped patterns against the reference", SHAPE_SEED, &counts);
    assert!(
        failures.is_empty(),
        "{} disagreements:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // Most shaped patterns are shapes, and both verdicts occur.
    assert!(counts.l0_patterns > SHAPED / 2, "{counts:?}");
    assert!(counts.matched > counts.decided / 10, "{counts:?}");
    assert!(
        counts.decided - counts.matched > counts.decided / 10,
        "{counts:?}"
    );
}

/// The seed of the patterns with property escapes and `i`.
const UNICODE_SEED: u64 = 0x5EED_E500_0001;
/// The patterns with property escapes and `i` generated.
const UNICODE_PATTERNS: usize = 4_000;

fn with_unicode(rng: &mut Rng) -> Pattern {
    gen::pattern(
        rng,
        Features {
            lookaround: false,
            backreference: false,
            unicode: true,
        },
    )
}

/// Patterns with property escapes, the `i` flag and `(?i:` modifiers, over
/// an alphabet whose code points fold in every way that matters: every
/// rung against L3 and L3 against the reference matcher, whose
/// CharacterSetMatcher compares Canonicalize of both sides rather than
/// reading a closed set.
#[test]
fn unicode_patterns_agree_with_the_reference_matcher() {
    let (counts, failures) = compare(
        UNICODE_SEED,
        UNICODE_PATTERNS,
        with_unicode,
        gen::UNICODE_ALPHABET,
    );
    report(
        "Property escapes and i against the reference",
        UNICODE_SEED,
        &counts,
    );
    assert!(
        failures.is_empty(),
        "{} disagreements:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(
        counts.decided > UNICODE_PATTERNS * SUBJECTS * 9 / 10,
        "{counts:?}"
    );
    assert!(counts.matched > counts.decided / 5, "{counts:?}");
    assert!(
        counts.decided - counts.matched > counts.decided / 5,
        "{counts:?}"
    );
    assert!(
        counts.l1_patterns > (counts.patterns - counts.refused) * 8 / 10,
        "{counts:?}"
    );
}

/// The seed of the patterns with lookarounds.
const LOOK_SEED: u64 = 0x5EED_E600_0001;
/// The seed of the patterns with lookarounds, property escapes and `i`.
const LOOK_UNICODE_SEED: u64 = 0x5EED_E600_0002;
/// The patterns with lookarounds generated, per suite.
const LOOK_PATTERNS: usize = 4_000;
/// One pattern in this many is put behind a leading lookahead
/// ([`leading_lookahead`]).
const LEADING: usize = 4;

/// A generated pattern with lookarounds; one in [`LEADING`] put behind a
/// leading lookahead.
fn lookaround_pattern(rng: &mut Rng, f: Features) -> Pattern {
    let p = gen::pattern(rng, f);
    if rng.one_in(LEADING) {
        leading_lookahead(rng, f, p)
    } else {
        p
    }
}

/// `p` behind a leading lookahead, the shape the boundary-0 shortcut takes
/// (`look.rs`), which the generator alone writes too rarely to test it:
/// `^(?=B)(?:P)` or `^(?!B)(?:P)`, the lookahead before the `^`, in a loop
/// with it (`(?:(?!B)^)+(?:P)`), or in an alternative with it
/// (`(?:(?=B)|^)^(?:P)`), for P the pattern and B another (its group
/// names renamed, so that the two do not clash). Under `m` the `^` is
/// either `(?-m:^)`, the input's start, or a line start, for which the
/// shortcut must not be taken.
fn leading_lookahead(rng: &mut Rng, f: Features, mut p: Pattern) -> Pattern {
    let body = gen::pattern(rng, f)
        .source
        .replace("(?<g", "(?<h")
        .replace("(?<d", "(?<e");
    let open = *rng.pick(&["(?=", "(?!"]);
    let caret = if p.multiline && rng.one_in(2) {
        "(?-m:^)"
    } else {
        "^"
    };
    let rest = &p.source;
    p.source = match rng.below(4) {
        0 => format!("{caret}{open}{body})(?:{rest})"),
        1 => format!("{open}{body}){caret}(?:{rest})"),
        2 => format!("(?:{open}{body}){caret})+(?:{rest})"),
        _ => format!("(?:{open}{body})|{caret}){caret}(?:{rest})"),
    };
    p
}

fn with_lookarounds(rng: &mut Rng) -> Pattern {
    lookaround_pattern(
        rng,
        Features {
            lookaround: true,
            backreference: false,
            unicode: false,
        },
    )
}

fn with_lookarounds_and_unicode(rng: &mut Rng) -> Pattern {
    lookaround_pattern(
        rng,
        Features {
            lookaround: true,
            backreference: false,
            unicode: true,
        },
    )
}

/// Checks a lookaround suite's counts: no disagreement, nearly every case
/// decided, both verdicts common, and enough patterns with lookarounds.
fn check_look_suite(what: &str, seed: u64, counts: &Counts, failures: &[String]) {
    report(what, seed, counts);
    assert!(
        failures.is_empty(),
        "{} disagreements:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(
        counts.decided > LOOK_PATTERNS * SUBJECTS * 9 / 10,
        "{counts:?}"
    );
    assert!(counts.matched > counts.decided / 5, "{counts:?}");
    assert!(
        counts.decided - counts.matched > counts.decided / 5,
        "{counts:?}"
    );
    // The generator writes a lookaround in about one term in ten.
    assert!(counts.look_patterns > LOOK_PATTERNS / 4, "{counts:?}");
    assert!(counts.look_cases > counts.decided / 4, "{counts:?}");
    assert!(counts.worst <= 1.0, "{counts:?}");
    // Most passes, and most main passes, run on L1.
    assert!(
        counts.look_passes_l1 > counts.look_passes * 8 / 10,
        "{counts:?}"
    );
    assert!(
        counts.look_main_l1 > counts.look_patterns * 7 / 10,
        "{counts:?}"
    );
    // The boundary-0 shortcut is taken often, and decides verdicts.
    assert!(
        counts.look_shortcut_patterns > LOOK_PATTERNS / 8,
        "{counts:?}"
    );
    assert!(
        counts.look_bit0 > counts.look_shortcut_patterns * (SUBJECTS + LONG_SUBJECTS) * 3 / 4,
        "{counts:?}"
    );
    assert!(counts.look_shortcut_deciding > 1_000, "{counts:?}");
    // The plan's rows are compared on every case with lookarounds.
    assert!(counts.look_rows > counts.look_cases, "{counts:?}");
    assert!(counts.look_l1_rows > counts.look_rows / 2, "{counts:?}");
    // Lookarounds decide the verdict in a good share of the cases (17.8%
    // and 19.7% of them at these seeds): the suites cannot pass on
    // lookarounds that never matter.
    assert!(
        counts.look_deciding > counts.look_cases * 3 / 20,
        "{counts:?}"
    );
}

/// Patterns with lookarounds of all four kinds, nested, with assertions
/// in their bodies (the generator's lookaround knob): the lookarounds'
/// passes and the main pass on L3 against the reference matcher, whose
/// lookarounds are §22.2.2's, backtracking and atomic, and every other
/// rung against L3.
#[test]
fn lookarounds_agree_with_the_reference_matcher() {
    let (counts, failures) = compare(LOOK_SEED, LOOK_PATTERNS, with_lookarounds, gen::ALPHABET);
    check_look_suite(
        "Lookarounds against the reference",
        LOOK_SEED,
        &counts,
        &failures,
    );
}

/// Lookarounds with property escapes, `i` and `(?i:`, over the alphabet
/// whose code points fold in every way that matters.
#[test]
fn lookarounds_with_unicode_agree_with_the_reference_matcher() {
    let (counts, failures) = compare(
        LOOK_UNICODE_SEED,
        LOOK_PATTERNS,
        with_lookarounds_and_unicode,
        gen::UNICODE_ALPHABET,
    );
    check_look_suite(
        "Lookarounds with property escapes and i against the reference",
        LOOK_UNICODE_SEED,
        &counts,
        &failures,
    );
}

/// The seed of the patterns of the backreference class.
const BACKREF_SEED: u64 = 0x5EED_E700_0001;
/// The seed of those with property-free `i` cases, over the alphabet whose
/// letters fold.
const BACKREF_UNICODE_SEED: u64 = 0x5EED_E700_0002;
/// The patterns of the class generated, per suite.
const BACKREF_PATTERNS: usize = 4_000;
/// One pattern in this many is a near miss, outside the class.
const NEAR_MISS: usize = 8;

/// What a backreference suite saw, beyond the rungs' [`Counts`].
#[derive(Debug, Default)]
struct BackrefCounts {
    /// The near misses, refused for the condition they break, by it.
    refused: alloc::collections::BTreeMap<&'static str, usize>,
    /// The patterns whose product carries a group's value, the values
    /// carried, and the largest product (its E over the pattern's).
    carried: usize,
    values: usize,
    growth: f64,
    /// The decided cases on which a backreference decides the verdict:
    /// the pattern with every backreference replaced by `(?:)` gives the
    /// other verdict.
    deciding: usize,
    /// Patterns, and deciding cases, by what the generator wrote.
    kinds: alloc::collections::BTreeMap<&'static str, (usize, usize)>,
    /// The subjects made by a walk through an NFA.
    walked: usize,
    /// The patterns of the class refused by a limit, by kind.
    limited: alloc::collections::BTreeMap<String, usize>,
}

/// A string the NFA may accept: a random walk from its start to its
/// `Match`, each set read as a code point of `alphabet` in it if there is
/// one (else its first), assertions and lookarounds passed as if true, so
/// that the subject is near a match; `None` past 40 steps.
pub(crate) fn walk(nfa: &crate::nfa::Nfa, rng: &mut Rng, alphabet: &[char]) -> Option<String> {
    use crate::nfa::Inst;
    let mut pc = nfa.start;
    let mut out = String::new();
    for _ in 0..40 {
        match *nfa.insts.get(pc as usize)? {
            Inst::Set { first, len, next } => {
                let r = nfa
                    .ranges
                    .get(first as usize..(first + len) as usize)
                    .unwrap_or(&[]);
                let inside: Vec<char> = alphabet
                    .iter()
                    .copied()
                    .filter(|&c| r.iter().any(|&(lo, hi)| (lo..=hi).contains(&u32::from(c))))
                    .collect();
                let c = if inside.is_empty() {
                    char::from_u32(r.first()?.0)?
                } else {
                    *rng.pick(&inside)
                };
                out.push(c);
                pc = next;
            }
            Inst::Split(a, b) => pc = if rng.one_in(2) { a } else { b },
            Inst::Assert(_, next) | Inst::Look { next, .. } => pc = next,
            Inst::Match => return Some(out),
        }
    }
    None
}

/// The class's suite: [`gen::backref_class`] patterns, every rung of the
/// product against the reference matcher (`case`), the near misses refused
/// for the condition they break, the product's invariants, and how often a
/// backreference decides the verdict.
fn compare_backrefs(seed: u64, unicode: bool) -> (Counts, BackrefCounts, Vec<String>) {
    big_stack(move || {
        let mut rng = Rng::new(seed);
        let mut c = Counts::default();
        let mut b = BackrefCounts::default();
        let mut failures: Vec<String> = Vec::new();
        let alphabet = if unicode {
            gen::BACKREF_UNICODE_ALPHABET
        } else {
            gen::BACKREF_ALPHABET
        };
        for _ in 0..BACKREF_PATTERNS {
            let g = gen::backref_class(&mut rng, unicode, true, NEAR_MISS);
            let p = &g.pattern;
            let mut o = Options::new();
            o.multiline = p.multiline;
            o.dot_all = p.dot_all;
            o.ignore_case = p.ignore_case;
            let mut subjects: Vec<String> = (0..SUBJECTS / 2)
                .map(|_| gen::subject_from(&mut rng, alphabet, 8))
                .collect();
            if let Some(why) = g.breaks {
                // A near miss: refused for the condition it breaks, while
                // the reference matcher runs it (no panic).
                match Regex::with_options(&p.source, &o) {
                    Err(e) if format!("{:?}", e.kind()) == format!("Backreference({why})") => {
                        *b.refused.entry(why).or_default() += 1;
                    }
                    other => failures.push(format!(
                        "{:?} /{}: a near miss ({why}), but {:?}",
                        p.source,
                        p.flags(),
                        other.map(drop)
                    )),
                }
                let f = Reference::new(&p.source, &o);
                match f {
                    Ok(f) => {
                        for s in &subjects {
                            let _ = f.is_match(s, FUEL);
                        }
                    }
                    Err(e) => {
                        failures.push(format!("{:?}: the reference refuses it: {e}", p.source))
                    }
                }
                continue;
            }
            // A limit of the product decides nothing: counted apart (the
            // count of a group's strings is an upper bound, loosest under
            // `i`).
            if let Err(e) = Regex::with_options(&p.source, &o) {
                if e.kind().is_limit() {
                    *b.limited.entry(format!("{:?}", e.kind())).or_default() += 1;
                    continue;
                }
            }
            let Some(r) = rungs(p, &mut c, &mut failures) else {
                continue;
            };
            r.regex.ir.check_product_invariants(p.source.len());
            let Some(sum) = r.regex.backrefs else {
                failures.push(format!("{:?}: no backreference product", p.source));
                continue;
            };
            if sum.groups > 0 {
                b.carried += 1;
                b.values += sum.values as usize;
                b.growth = b
                    .growth
                    .max(f64::from(r.regex.ir.expanded_size) / f64::from(sum.expanded_size));
            }
            // The pattern without its backreferences, written so, and the
            // product told to read nothing: the same verdicts.
            let without = Regex::with_options(&g.without, &o);
            let empty = Regex::without_backreferences(&p.source, &o);
            let (Ok(without), Ok(empty)) = (without, empty) else {
                failures.push(format!(
                    "{:?}: its form without backreferences refused",
                    g.without
                ));
                continue;
            };
            // Subjects near a match, from walks through the product and,
            // one in three, through the pattern without its
            // backreferences.
            for i in 0..SUBJECTS - subjects.len() {
                let nfa = if i % 3 == 2 {
                    &without.nfa
                } else {
                    &r.regex.nfa
                };
                match walk(nfa, &mut rng, alphabet) {
                    Some(w) if w.chars().count() <= 10 => {
                        b.walked += 1;
                        let mut s = String::new();
                        if rng.one_in(3) {
                            s.push(*rng.pick(alphabet));
                        }
                        s.push_str(&w);
                        subjects.push(s);
                    }
                    _ => subjects.push(gen::subject_from(&mut rng, alphabet, 8)),
                }
            }
            let kinds = [
                ("forward", g.kinds.forward),
                ("inside", g.kinds.inside),
                ("alternative", g.kinds.alternative),
                ("duplicate", g.kinds.duplicate),
                ("ignore case split", g.kinds.ignore_case_split),
                ("quantified", g.kinds.quantified),
                ("nested", g.kinds.nested),
                ("lookaround", g.kinds.lookaround),
                ("optional", g.kinds.optional),
            ];
            for (k, on) in kinds {
                if on {
                    b.kinds.entry(k).or_default().0 += 1;
                }
            }
            for s in &subjects {
                let w = without.is_match(s);
                if empty.is_match(s) != w {
                    failures.push(format!(
                        "{:?} on {s:?}: read as empty {}, written without {w}",
                        p.source, !w
                    ));
                }
                if let Some(want) = case(p, &r, s, true, &mut c, &mut failures) {
                    if want != w {
                        b.deciding += 1;
                        for (k, on) in kinds {
                            if on {
                                b.kinds.entry(k).or_default().1 += 1;
                            }
                        }
                    }
                }
            }
        }
        (c, b, failures)
    })
}

fn check_backref_suite(what: &str, seed: u64, c: &Counts, b: &BackrefCounts, failures: &[String]) {
    report(what, seed, c);
    println!(
        "  near misses refused, by condition: {:?}; products carrying a value: {} ({} values; \
         E grown at most {:.1} times); subjects from walks: {}; refused by a limit: {:?}",
        b.refused, b.carried, b.values, b.growth, b.walked, b.limited
    );
    println!(
        "  a backreference decides the verdict in {} of {} decided cases ({:.1}%); by kind \
         (patterns, deciding cases): {:?}",
        b.deciding,
        c.decided,
        100.0 * b.deciding as f64 / c.decided.max(1) as f64,
        b.kinds
    );
    assert!(
        failures.is_empty(),
        "{} disagreements:\n{}",
        failures.len(),
        failures.join("\n")
    );
    let compiled = c.patterns - c.refused;
    // Few patterns of the class meet a limit.
    let limited: usize = b.limited.values().sum();
    assert!(limited * 50 < BACKREF_PATTERNS, "{:?}", b.limited);
    assert!(compiled > BACKREF_PATTERNS * 3 / 4, "{c:?}");
    assert!(c.decided > compiled * SUBJECTS * 9 / 10, "{c:?}");
    assert!(c.matched > c.decided / 5, "{c:?}");
    assert!(c.decided - c.matched > c.decided / 5, "{c:?}");
    assert!(c.worst <= 1.0, "{c:?}");
    // Every near miss kind is refused, often.
    for why in [
        "GroupInQuantifier",
        "GroupInLookaround",
        "InLookaround",
        "GroupNotFinite",
    ] {
        assert!(
            b.refused.get(why).copied().unwrap_or(0) > BACKREF_PATTERNS / NEAR_MISS / 8,
            "{why}: {b:?}"
        );
    }
    // Most products carry a value (65% and 64% of the compiled patterns at
    // these seeds; the others read only forward references, references
    // inside their own group, or groups of another alternative), and
    // backreferences decide often (in 10.1% and 8.7% of the decided cases):
    // the suite cannot pass on backreferences that never matter.
    assert!(b.carried > compiled * 3 / 5, "{b:?}");
    assert!(b.deciding > c.decided / 14, "{b:?}");
    for (k, &(patterns, deciding)) in &b.kinds {
        assert!(patterns > BACKREF_PATTERNS / 20, "{k}: {patterns} patterns");
        // A forward reference, or one inside its own group, reads nothing,
        // so it decides nothing by itself; the others must decide.
        if !matches!(*k, "forward" | "inside") {
            assert!(deciding > 100, "{k}: {deciding} deciding cases");
        }
    }
    assert_eq!(b.kinds.len(), 9, "{b:?}");
}

/// The bounded backreference class (stage E7): unset groups (an
/// alternative not taken, forward references, references inside their
/// own group), `\k` over duplicate names, nested groups, references in
/// quantifiers, lookarounds beside them; every rung of the product against
/// the reference matcher, and the near misses refused.
#[test]
fn backreferences_agree_with_the_reference_matcher() {
    let (c, b, failures) = compare_backrefs(BACKREF_SEED, false);
    check_backref_suite(
        "Backreferences against the reference",
        BACKREF_SEED,
        &c,
        &b,
        &failures,
    );
}

/// The same over letters whose simple case folding matters, one pattern
/// in three under `i`, with `(?i:` and `(?-i:` around groups and
/// references.
#[test]
fn backreferences_under_i_agree_with_the_reference_matcher() {
    let (c, b, failures) = compare_backrefs(BACKREF_UNICODE_SEED, true);
    check_backref_suite(
        "Backreferences under i against the reference",
        BACKREF_UNICODE_SEED,
        &c,
        &b,
        &failures,
    );
}
