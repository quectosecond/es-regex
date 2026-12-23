//! The engine and the reference matcher against V8, through Node.js
//! (`PLAN.md`, "Testing"; download D4): (a) the engine's syntax verdict
//! against V8's, (b) L3's match verdicts, and L1's and L0's where they
//! apply (the pattern's DFA within the default budget, its literal shape),
//! and (c) the reference matcher's against V8's, on generated patterns
//! (every feature the parser accepts, lookarounds and backreferences
//! included; a second set with property escapes, `i` and `(?i:`) and on
//! the patterns test262 writes, each against a few generated subjects;
//! and (d) every property value's code points ([`properties_against_v8`]),
//! on a sample of code points. For lookarounds (stage E6) also: every
//! test262 literal that spells one, whatever its flags but `v`, run in `u`
//! mode against its file's own strings (`test262-look`), and patterns with
//! lookarounds of a shape V8 matches in polynomial time against subjects
//! of 60 to 140 code points, past the rows' one-word form, one pattern in
//! three under `i`, without the reference (`look-long`). For a pattern
//! with lookarounds, (b)'s L3 is every pass and the main pass on L3, and
//! `Regex::is_match` (its plan: the passes and the main pass on L1 where
//! built, the boundary-0 shortcut) must give L3's verdict on every
//! subject, and the plan's rows (a shortcut's at boundary 0) and each
//! pass on L1 must give L3's (`Regex::compare_look_rungs`). For
//! backreferences (stage E7) also: generated patterns of the bounded class
//! ([`gen::backref_class`], with lookarounds, one in eight a near miss that
//! the engine refuses and V8 accepts, a syntax verdict of "valid"), over a
//! few letters (`backref`) and over letters whose case folding matters,
//! one in three under `i` (`backref-i`), half their subjects walks through
//! the compiled NFA; and every test262 literal that spells a backreference,
//! whatever its flags but `v`, run in `u` mode against its file's own
//! strings (`test262-backref`). For a pattern with backreferences, the
//! rungs are its product's.
//!
//! Runs only where `node` is on `PATH` and has the pinned Node.js's V8
//! (`tests/common/node.rs`): otherwise it prints a note and passes, unless
//! `ES_REGEX_REQUIRE_NODE=1` is set, which makes its absence a failure.
//! The oracle is `tools/node_oracle.mjs`, run once for every query
//! (`tests/common/node.rs`). Refusals by a limit are counted
//! apart; a refusal as a backreference outside the bounded class
//! ([`ErrorKind::Backreference`]) is a syntax verdict of "valid" (it comes
//! only once the pattern has been parsed and lowered), with nothing for L3
//! to match, counted by the condition it fails.
//!
//! [`ErrorKind::Backreference`]: crate::ErrorKind::Backreference
//!
//! **V8's Unicode version.** V8 takes its Unicode data from the ICU it is
//! built with, not from this engine's tables. The pinned Node.js 22.22.2
//! (V8 12.4, ICU 78.2) has Unicode 17.0, the version of those tables, as
//! 22.19.0 (ICU 77.1, Unicode 16.0) did not. Where a verdict differs
//! because of the Unicode version (a script or a character new in the
//! engine's version, a property value that changed), the difference is
//! listed with that reason, and the engine keeps the pinned version's
//! answer.
//!
//! So that the reference's agreement means something, each origin must
//! show that it decided enough: of the reference's cases, at least
//! [`MIN_DECIDED`] percent decided within the fuel (an undecided case is
//! counted, not compared), each verdict more than [`MIN_VERDICT`] percent
//! of the decided ones, and at least [`MIN_CASES`] decided. A pattern V8
//! accepts that `Reference::new` refuses (other than one the engine finds
//! invalid, a syntax disagreement reported as such) is a failure.
//!
//! Every disagreement fails the test unless it is listed, with its reason,
//! in `tests/node/disagreements.txt`; an entry that no longer disagrees
//! fails it too. Run with `cargo test --release node_differential --
//! --nocapture` for the counts.
//!
//! This is a test of the crate, not in `tests/`, because the reference
//! matcher is compiled for the crate's own tests only.

use crate::analysis;
use crate::common::gen::{self, Features, Rng};
use crate::common::node::{self, Answer, Expected, Query};
use crate::common::{big_stack, test262};
use crate::dfa::Dfa;
use crate::reference::Reference;
use crate::{Error, Options, Regex};
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use std::path::Path;
use std::{fs, println};

/// The seed of the generated cases.
const SEED: u64 = 0x5EED_E2A0_0002;
/// The seed of the generated cases with property escapes and `i`.
const UNICODE_SEED: u64 = 0x5EED_E500_0002;
/// The patterns with property escapes and `i` generated.
const UNICODE_PATTERNS: usize = 2_000;
/// The patterns generated.
const PATTERNS: usize = 2_000;
/// The subjects per generated pattern.
const SUBJECTS: usize = 6;
/// The subjects per test262 pattern.
const T262_SUBJECTS: usize = 4;
/// The reference's fuel per case.
const FUEL: u64 = 200_000;

/// A pattern, its flags and its subjects.
struct Item {
    origin: &'static str,
    /// Whether the reference matcher is compared too (its subjects are
    /// short enough).
    reference: bool,
    pattern: String,
    multiline: bool,
    dot_all: bool,
    ignore_case: bool,
    subjects: Vec<String>,
}

impl Item {
    fn flags(&self) -> String {
        let mut f = String::new();
        if self.ignore_case {
            f.push('i');
        }
        if self.multiline {
            f.push('m');
        }
        if self.dot_all {
            f.push('s');
        }
        f
    }

    fn options(&self) -> Options {
        let mut o = Options::new();
        o.ignore_case = self.ignore_case;
        o.multiline = self.multiline;
        o.dot_all = self.dot_all;
        o
    }
}

/// The engine's syntax verdict.
enum Verdict {
    /// Compiled: the rungs run it (boxed: a `Regex` holds its tables).
    Compiled(Box<Regex>),
    /// Valid, refused as a backreference outside the bounded class.
    ValidRefused(Error),
    /// Refused by a limit: no verdict.
    Apart(Error),
    /// Invalid.
    Invalid(Error),
}

fn verdict(item: &Item) -> Verdict {
    match Regex::with_options(&item.pattern, &item.options()) {
        Ok(r) => Verdict::Compiled(Box::new(r)),
        Err(e) if e.kind().is_backreference() => Verdict::ValidRefused(e),
        Err(e) if e.kind().is_limit() => Verdict::Apart(e),
        Err(e) => Verdict::Invalid(e),
    }
}

/// The generated items, test262's, and the generated ones with property
/// escapes and `i`.
fn items() -> (Vec<Item>, usize) {
    let mut rng = Rng::new(SEED);
    let mut items = Vec::new();
    let every = Features {
        lookaround: true,
        backreference: true,
        unicode: false,
    };
    for _ in 0..PATTERNS {
        let p = gen::pattern(&mut rng, every);
        let subjects = (0..SUBJECTS).map(|_| gen::subject(&mut rng, 8)).collect();
        items.push(Item {
            origin: "generated",
            reference: true,
            pattern: p.source,
            multiline: p.multiline,
            dot_all: p.dot_all,
            ignore_case: false,
            subjects,
        });
    }
    let base = test262::root();
    if !base.join("test").is_dir() {
        crate::common::data_missing(&format!(
            "test262 not found at {}: its patterns skipped",
            base.display()
        ));
        unicode_items(&mut items);
        long_items(&mut items);
        backref_items(&mut items);
        return (items, 0);
    }
    let mut seen: BTreeMap<(String, bool, bool, bool), ()> = BTreeMap::new();
    let mut skips = BTreeMap::new();
    let mut n = 0;
    for f in test262::files(&base) {
        let rel = f
            .strip_prefix(&base)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let src = fs::read_to_string(&f).unwrap();
        for case in test262::extract(&rel, &src, &mut skips) {
            let key = (
                case.pattern.clone(),
                case.flags.contains('m'),
                case.flags.contains('s'),
                case.flags.contains('i'),
            );
            if seen.insert(key.clone(), ()).is_some() {
                continue;
            }
            // The subjects favour the pattern's own characters.
            let mut alphabet: Vec<char> = Vec::new();
            for c in case.pattern.chars() {
                if !"\\^$.*+?()[]{}|/-,=:!<>".contains(c) && !alphabet.contains(&c) {
                    alphabet.push(c);
                }
            }
            alphabet.truncate(8);
            alphabet.extend_from_slice(gen::ALPHABET);
            let subjects = (0..T262_SUBJECTS)
                .map(|_| gen::subject_from(&mut rng, &alphabet, 8))
                .collect();
            items.push(Item {
                origin: "test262",
                reference: true,
                pattern: key.0,
                multiline: key.1,
                dot_all: key.2,
                ignore_case: key.3,
                subjects,
            });
            n += 1;
        }
    }
    test262_look_items(&base, &mut seen, &mut items);
    unicode_items(&mut items);
    long_items(&mut items);
    backref_items(&mut items);
    test262_backref_items(&base, &mut items);
    (items, n)
}

/// The seed of the generated patterns of the backreference class.
const BACKREF_SEED: u64 = 0x5EED_E700_0003;
/// The patterns of the class generated, per alphabet.
const BACKREF_PATTERNS: usize = 1_500;

/// Generated patterns of the bounded backreference class
/// ([`gen::backref_class`], one in eight a near miss, which the engine
/// refuses and V8 accepts: a syntax verdict of "valid"), with lookarounds:
/// over a few letters (`backref`), and over letters whose case folding
/// matters, one in three under `i` (`backref-i`); half the subjects are
/// walks through the compiled pattern's NFA, near a match.
fn backref_items(items: &mut Vec<Item>) {
    for (origin, unicode) in [("backref", false), ("backref-i", true)] {
        let mut rng = Rng::new(BACKREF_SEED ^ u64::from(unicode));
        let alphabet = if unicode {
            gen::BACKREF_UNICODE_ALPHABET
        } else {
            gen::BACKREF_ALPHABET
        };
        for _ in 0..BACKREF_PATTERNS {
            let g = gen::backref_class(&mut rng, unicode, true, 8);
            let p = g.pattern;
            let mut subjects: Vec<String> = (0..SUBJECTS / 2)
                .map(|_| gen::subject_from(&mut rng, alphabet, 8))
                .collect();
            let mut o = Options::new();
            o.ignore_case = p.ignore_case;
            o.multiline = p.multiline;
            o.dot_all = p.dot_all;
            let compiled = Regex::with_options(&p.source, &o).ok();
            while subjects.len() < SUBJECTS {
                let walked = compiled
                    .as_ref()
                    .and_then(|r| crate::differential::walk(&r.nfa, &mut rng, alphabet))
                    .filter(|w| w.chars().count() <= 10);
                subjects.push(walked.unwrap_or_else(|| gen::subject_from(&mut rng, alphabet, 8)));
            }
            items.push(Item {
                origin,
                reference: true,
                pattern: p.source,
                multiline: p.multiline,
                dot_all: p.dot_all,
                ignore_case: p.ignore_case,
                subjects,
            });
        }
    }
}

/// The seed of the subjects of test262's backreference literals.
const T262_BACKREF_SEED: u64 = 0x5EED_E700_0005;

/// test262's backreference patterns: every regular-expression literal of
/// every file read that spells a backreference (`\1` to `\9`, `\k<`),
/// whatever its flags but `v`, run here in `u` mode with its `i`, `m` and
/// `s`, as the lookaround literals are ([`test262_look_items`]): the
/// subjects are the file's own string literals of at most 24 code points
/// and strings over the pattern's own characters. Those the engine
/// refuses are compared for their syntax verdict.
fn test262_backref_items(base: &Path, items: &mut Vec<Item>) {
    let mut rng = Rng::new(T262_BACKREF_SEED);
    let mut seen: BTreeMap<(String, bool, bool, bool), ()> = BTreeMap::new();
    for f in test262::files(base) {
        let src = fs::read_to_string(&f).unwrap();
        let Ok((toks, _)) = test262::lex(&src) else {
            continue;
        };
        let strings: Vec<String> = toks
            .iter()
            .filter_map(|t| match t {
                test262::Tok::Str(Some(s)) if s.chars().count() <= 24 => Some(s.clone()),
                _ => None,
            })
            .collect();
        for t in &toks {
            let test262::Tok::Regex { body, flags } = t else {
                continue;
            };
            let spells = body.contains("\\k<")
                || body
                    .as_bytes()
                    .windows(2)
                    .any(|w| w[0] == b'\\' && (b'1'..=b'9').contains(&w[1]));
            if flags.contains('v') || !spells {
                continue;
            }
            let key = (
                body.clone(),
                flags.contains('m'),
                flags.contains('s'),
                flags.contains('i'),
            );
            if seen.insert(key.clone(), ()).is_some() {
                continue;
            }
            let mut alphabet: Vec<char> = Vec::new();
            for c in body.chars() {
                if !"\\^$.*+?()[]{}|/-,=:!<>".contains(c) && !alphabet.contains(&c) {
                    alphabet.push(c);
                }
            }
            alphabet.truncate(8);
            alphabet.extend_from_slice(gen::ALPHABET);
            let mut subjects: Vec<String> = strings.iter().take(16).cloned().collect();
            subjects.extend((0..T262_SUBJECTS).map(|_| gen::subject_from(&mut rng, &alphabet, 8)));
            items.push(Item {
                origin: "test262-backref",
                reference: true,
                pattern: key.0,
                multiline: key.1,
                dot_all: key.2,
                ignore_case: key.3,
                subjects,
            });
        }
    }
}

/// The seed of the subjects of test262's lookaround literals.
const T262_LOOK_SEED: u64 = 0x5EED_E600_0005;

/// test262's lookaround patterns: every regular-expression literal of
/// every file read that spells a lookaround (`lookBehind/` and the
/// lookahead tests among them), whatever its flags but `v`, which
/// `test262::extract` keeps only in `u` mode, run here in `u` mode with
/// its `i`, `m` and `s`; the subjects are the file's own string literals
/// of at most 24 code points, which the tests match against these
/// patterns, and strings over the pattern's own characters.
fn test262_look_items(
    base: &Path,
    seen: &mut BTreeMap<(String, bool, bool, bool), ()>,
    items: &mut Vec<Item>,
) {
    let mut rng = Rng::new(T262_LOOK_SEED);
    for f in test262::files(base) {
        let src = fs::read_to_string(&f).unwrap();
        let Ok((toks, _)) = test262::lex(&src) else {
            continue;
        };
        let strings: Vec<String> = toks
            .iter()
            .filter_map(|t| match t {
                test262::Tok::Str(Some(s)) if s.chars().count() <= 24 => Some(s.clone()),
                _ => None,
            })
            .collect();
        for t in &toks {
            let test262::Tok::Regex { body, flags } = t else {
                continue;
            };
            if flags.contains('v')
                || !["(?=", "(?!", "(?<=", "(?<!"]
                    .iter()
                    .any(|o| body.contains(o))
            {
                continue;
            }
            let key = (
                body.clone(),
                flags.contains('m'),
                flags.contains('s'),
                flags.contains('i'),
            );
            if seen.insert(key.clone(), ()).is_some() {
                continue;
            }
            let mut alphabet: Vec<char> = Vec::new();
            for c in body.chars() {
                if !"\\^$.*+?()[]{}|/-,=:!<>".contains(c) && !alphabet.contains(&c) {
                    alphabet.push(c);
                }
            }
            alphabet.truncate(8);
            alphabet.extend_from_slice(gen::ALPHABET);
            let mut subjects: Vec<String> = strings.iter().take(12).cloned().collect();
            subjects.extend((0..T262_SUBJECTS).map(|_| gen::subject_from(&mut rng, &alphabet, 8)));
            items.push(Item {
                origin: "test262-look",
                reference: true,
                pattern: key.0,
                multiline: key.1,
                dot_all: key.2,
                ignore_case: key.3,
                subjects,
            });
        }
    }
}

/// The generated patterns with property escapes, `i` and `(?i:`, from a
/// sequence of their own, so that the other items stay those of earlier
/// stages.
fn unicode_items(items: &mut Vec<Item>) {
    let mut rng = Rng::new(UNICODE_SEED);
    let f = Features {
        lookaround: true,
        backreference: true,
        unicode: true,
    };
    for _ in 0..UNICODE_PATTERNS {
        let p = gen::pattern(&mut rng, f);
        let subjects = (0..SUBJECTS)
            .map(|_| gen::subject_from(&mut rng, gen::UNICODE_ALPHABET, 8))
            .collect();
        items.push(Item {
            origin: "unicode",
            reference: true,
            pattern: p.source,
            multiline: p.multiline,
            dot_all: p.dot_all,
            ignore_case: p.ignore_case,
            subjects,
        });
    }
}

/// The seed of the generated lookaround patterns with long subjects.
const LONG_SEED: u64 = 0x5EED_E600_0004;
/// The lookaround patterns with long subjects.
const LONG_PATTERNS: usize = 1_000;
/// The long subjects per pattern.
const LONG_SUBJECTS: usize = 4;

/// The atoms of a [`long_pattern`]: literals, sets and classes over
/// [`gen::ALPHABET`].
const LONG_ATOMS: &[&str] = &[
    "a", "b", "1", " ", "\\n", "\u{E9}", ".", "[ab]", "[^a]", "\\w", "\\W", "\\s", "\\d", "[^]",
    "[a1]",
];

/// The atoms of a [`long_pattern`] matched under `i`, over
/// [`gen::UNICODE_ALPHABET`]: letters whose simple case folding matters
/// (`k`, `K` and U+212A; `s`, `S` and U+017F; `ß` and U+1E9E; `ω` and
/// U+2126), sets of them, and the word classes, which under `i` hold
/// U+017F and U+212A.
const LONG_ATOMS_I: &[&str] = &[
    "k", "K", "s", "\u{17F}", "\u{212A}", "\u{DF}", "\u{3C9}", "a", ".", "[ks]", "[^k]", "[a-z]",
    "\\w", "\\W", "[^]",
];

/// One term of a [`long_pattern`]: one of `atoms`, or an assertion, or one
/// of `atoms` with a quantifier if `quantify`.
fn long_term(rng: &mut Rng, atoms: &[&str], quantify: bool, out: &mut String) {
    const ASSERTIONS: &[&str] = &["^", "$", "\\b", "\\B"];
    if rng.one_in(5) {
        out.push_str(rng.pick(ASSERTIONS));
        return;
    }
    out.push_str(rng.pick(atoms));
    if quantify {
        out.push_str(rng.pick(&["*", "+", "?", "{1,3}", "{2}", "*?"]));
    }
}

/// A pattern for subjects past 64 code points, of `atoms`: two to five
/// terms, one or two of them a lookaround of any kind whose body is one to
/// three terms, with at most one quantifier outside the lookarounds and
/// one in each body, and no nesting, so that V8's backtracking stays
/// polynomial (at most about n² steps a start) on 140 code points: a
/// generated pattern can make it exponential (V8 ran 5 minutes on one such
/// set), and the reference matcher cannot take such subjects at all.
fn long_pattern(rng: &mut Rng, atoms: &[&str]) -> String {
    let mut out = String::new();
    let terms = 2 + rng.below(4);
    let looks = 1 + rng.below(2);
    let look_at: Vec<usize> = (0..looks).map(|_| rng.below(terms)).collect();
    let quantified = rng.below(terms + 1);
    for t in 0..terms {
        if look_at.contains(&t) {
            out.push_str(rng.pick(&["(?=", "(?!", "(?<=", "(?<!"]));
            let body = 1 + rng.below(3);
            let q = rng.below(body + 1);
            for b in 0..body {
                long_term(rng, atoms, b == q, &mut out);
            }
            out.push(')');
        } else {
            long_term(rng, atoms, t == quantified, &mut out);
        }
    }
    out
}

/// Generated patterns with lookarounds of every kind ([`long_pattern`]),
/// one in three under `i` ([`LONG_ATOMS_I`], subjects over
/// [`gen::UNICODE_ALPHABET`]), against subjects of 60 to 140 code points,
/// past the 64 boundaries of the rows' one-word form: the engine against
/// V8 alone, since the exponential reference matcher cannot take such
/// subjects, with the plan's rows and each pass on L1 against the full
/// passes on L3 (`Regex::compare_look_rungs`).
fn long_items(items: &mut Vec<Item>) {
    let mut rng = Rng::new(LONG_SEED);
    for _ in 0..LONG_PATTERNS {
        let ignore_case = rng.one_in(3);
        let (atoms, alphabet) = if ignore_case {
            (LONG_ATOMS_I, gen::UNICODE_ALPHABET)
        } else {
            (LONG_ATOMS, gen::ALPHABET)
        };
        let pattern = long_pattern(&mut rng, atoms);
        let (multiline, dot_all) = (rng.one_in(4), rng.one_in(4));
        let subjects = (0..LONG_SUBJECTS)
            .map(|_| {
                let n = 60 + rng.below(81);
                let mut s = gen::subject_from(&mut rng, alphabet, n);
                while s.chars().count() < 60 {
                    s.push_str(&gen::subject_from(&mut rng, alphabet, n));
                }
                s.chars().take(140).collect()
            })
            .collect();
        items.push(Item {
            origin: "look-long",
            reference: false,
            pattern,
            multiline,
            dot_all,
            ignore_case,
            subjects,
        });
    }
}

#[derive(Debug, Default)]
struct Row {
    syntax_agree: usize,
    syntax_agree_invalid: usize,
    syntax_listed: usize,
    valid_refused: usize,
    apart: usize,
    ignore_case: usize,
    l3_agree: usize,
    l3_listed: usize,
    l1_agree: usize,
    l1_listed: usize,
    l0_agree: usize,
    l0_listed: usize,
    reference_agree: usize,
    reference_listed: usize,
    reference_undecided: usize,
    /// The cases the reference decided (agreeing, listed or not), and those
    /// it decided as a match.
    reference_decided: usize,
    reference_matched: usize,
    /// The patterns `Reference::new` refused, by kind (V8 accepting them,
    /// the engine not finding them invalid).
    reference_refused: BTreeMap<String, usize>,
    /// The patterns the engine refused as a backreference outside the
    /// bounded class (valid, a syntax verdict), by condition.
    backref_refused: BTreeMap<String, usize>,
    /// The compiled patterns with backreferences, and their L3 match
    /// verdicts agreeing with V8's.
    backref_patterns: usize,
    backref_agree: usize,
    /// The compiled patterns with lookarounds, and their L3 match verdicts
    /// agreeing with V8's (the plan's, each pass and the main pass on L1
    /// where built, equal to L3's on every subject).
    look_patterns: usize,
    look_agree: usize,
    /// What `Regex::compare_look_rungs` compared on their subjects: rows
    /// at every boundary (the plan's, and those of passes on L1), and
    /// shortcuts' rows at boundary 0.
    look_rows: usize,
    look_bit0: usize,
}

/// The least share of the reference's cases it must decide within its
/// fuel, per origin, in percent. At the seeds above it decides every case:
/// 11,358 generated, 14,680 of test262's and 11,610 with property escapes and
/// `i`.
const MIN_DECIDED: usize = 99;
/// The least share of each verdict (match, no match) among the cases the
/// reference decided, per origin, in percent (strictly more than this).
/// At the seeds above: 54.8% of the generated cases match, 43.8% of
/// test262's, 51.4% of those with property escapes and `i`.
const MIN_VERDICT: usize = 30;
/// The least number of cases the reference must decide, per origin: a
/// floor under the shares, so that a collapse in the number of cases
/// compared (patterns refused wholesale, subjects lost) fails too; about
/// nine tenths of the counts above.
const MIN_CASES: &[(&str, usize)] = &[
    ("generated", 10_000),
    ("test262", 13_000),
    ("unicode", 10_000),
    ("test262-look", 1_400),
];

/// Whether the environment requires `node` (`ES_REGEX_REQUIRE_NODE=1`):
/// then a missing `node` fails the test rather than skipping it.
fn node_required() -> bool {
    std::env::var_os("ES_REGEX_REQUIRE_NODE").is_some_and(|v| v == "1")
}

#[test]
fn against_v8() {
    if let Some(why) = node::absent() {
        assert!(
            !node_required(),
            "{why}, and ES_REGEX_REQUIRE_NODE=1 requires it"
        );
        println!(
            "{why}: the differential tests against V8 skipped \
             (set ES_REGEX_REQUIRE_NODE=1 to make this a failure)"
        );
        return;
    }
    let Outcome {
        rows,
        failures,
        apart,
        listed,
    } = big_stack(run);
    println!(
        "{:<10} {:>7} {:>8} {:>7} {:>9} {:>6} {:>6} {:>8} {:>7} {:>8} {:>7} {:>8} {:>7} {:>8} {:>7} {:>9}",
        "origin",
        "syntax=",
        "invalid=",
        "listed",
        "valid,ref",
        "apart",
        "i",
        "L3=",
        "listed",
        "L1=",
        "listed",
        "L0=",
        "listed",
        "ref=",
        "listed",
        "undecided"
    );
    for (o, r) in &rows {
        println!(
            "{:<10} {:>7} {:>8} {:>7} {:>9} {:>6} {:>6} {:>8} {:>7} {:>8} {:>7} {:>8} {:>7} {:>8} {:>7} {:>9}",
            o,
            r.syntax_agree,
            r.syntax_agree_invalid,
            r.syntax_listed,
            r.valid_refused,
            r.apart,
            r.ignore_case,
            r.l3_agree,
            r.l3_listed,
            r.l1_agree,
            r.l1_listed,
            r.l0_agree,
            r.l0_listed,
            r.reference_agree,
            r.reference_listed,
            r.reference_undecided
        );
    }
    println!("refused without a verdict, by kind:");
    for (k, n) in &apart {
        println!("  {n:>6}  {k}");
    }
    println!("listed disagreements: {listed}");
    assert!(
        failures.is_empty(),
        "{} unexpected results against V8:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // The reference matcher must decide enough, and both ways, for its
    // agreement with V8 to mean something; and it may refuse only what
    // waits for the Unicode tables.
    let mut weak = Vec::new();
    for (o, r) in &rows {
        println!(
            "{o}: {} compiled patterns with lookarounds, {} of their match verdicts agreeing; \
             rows against L3: {} at every boundary, {} shortcuts' at boundary 0",
            r.look_patterns, r.look_agree, r.look_rows, r.look_bit0
        );
        println!(
            "{o}: {} compiled patterns with backreferences, {} of their match verdicts \
             agreeing; valid but refused as outside the bounded class: {:?}",
            r.backref_patterns, r.backref_agree, r.backref_refused
        );
        if o.starts_with("backref") {
            // The class's own: many compiled and compared, the near misses
            // refused (each a syntax verdict V8 agrees with).
            let refused: usize = r.backref_refused.values().sum();
            if r.backref_agree < BACKREF_PATTERNS * SUBJECTS * 6 / 10 || refused < 100 {
                weak.push(format!(
                    "{o}: only {} backreference verdicts, {refused} refused",
                    r.backref_agree
                ));
            }
        }
        if *o == "test262-backref" && (r.backref_agree < 300 || r.backref_refused.is_empty()) {
            weak.push(format!(
                "{o}: only {} backreference verdicts, refused {:?}",
                r.backref_agree, r.backref_refused
            ));
        }
        if *o == "look-long" {
            // No reference here: the engine against V8 alone, which must
            // have compared enough, under `i` too, with the rows of every
            // case compared on both rungs.
            if r.look_agree < LONG_PATTERNS * LONG_SUBJECTS * 9 / 10 {
                weak.push(format!("{o}: only {} verdicts compared", r.look_agree));
            }
            if r.ignore_case < LONG_PATTERNS / 4 {
                weak.push(format!("{o}: only {} patterns under i", r.ignore_case));
            }
            if r.look_rows < r.look_agree {
                weak.push(format!("{o}: only {} rows compared", r.look_rows));
            }
            continue;
        }
        let cases = r.reference_decided + r.reference_undecided;
        let (d, m) = (r.reference_decided, r.reference_matched);
        println!(
            "{o}: the reference decided {d} of {cases} cases ({:.1}%), {m} matching ({:.1}%), \
             {} not; Reference::new refused {} patterns: {:?}",
            100.0 * d as f64 / cases.max(1) as f64,
            100.0 * m as f64 / d.max(1) as f64,
            d - m,
            r.reference_refused.values().sum::<usize>(),
            r.reference_refused
        );
        if d * 100 < cases * MIN_DECIDED {
            weak.push(format!(
                "{o}: the reference decided {d} of {cases} cases, under {MIN_DECIDED}%"
            ));
        }
        // test262's lookaround and backreference literals come with the
        // strings their tests match, which mostly match: their balance is
        // not asked. The class's generated patterns are anchored, over a
        // few letters, and match less often: their floor is half.
        let floor = if o.starts_with("backref") {
            MIN_VERDICT / 2
        } else {
            MIN_VERDICT
        };
        if !o.starts_with("test262-") && (m * 100 <= d * floor || (d - m) * 100 <= d * floor) {
            weak.push(format!(
                "{o}: of {d} decided cases {m} match and {} do not: a verdict at or under \
                 {MIN_VERDICT}%",
                d - m
            ));
        }
        if let Some(&(_, floor)) = MIN_CASES.iter().find(|(name, _)| name == o) {
            if d < floor {
                weak.push(format!(
                    "{o}: the reference decided {d} cases, under the floor of {floor}"
                ));
            }
        }
    }
    assert!(
        rows.contains_key("generated"),
        "no generated cases were compared"
    );
    assert!(weak.is_empty(), "{}", weak.join("\n"));
}

/// What [`run`] found: the rows by origin, the failures, the refusals
/// without a verdict by kind, and the number of listed disagreements.
struct Outcome {
    rows: BTreeMap<&'static str, Row>,
    failures: Vec<String>,
    apart: BTreeMap<String, usize>,
    listed: usize,
}

/// The whole comparison.
fn run() -> Outcome {
    let (items, from_test262) = items();
    let mut queries = Vec::new();
    for it in &items {
        let flags = it.flags();
        queries.push(Query {
            pattern: it.pattern.clone(),
            flags: flags.clone(),
            subject: None,
        });
        for s in &it.subjects {
            queries.push(Query {
                pattern: it.pattern.clone(),
                flags: flags.clone(),
                subject: Some(s.clone()),
            });
        }
    }
    let answers = node::ask(&queries);
    let list = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/node/disagreements.txt");
    let mut expected = Expected::load(&list);
    let mut failures = Vec::new();
    let mut rows: BTreeMap<&'static str, Row> = BTreeMap::new();
    let mut apart: BTreeMap<String, usize> = BTreeMap::new();
    // Refusals by `Reference::new` of a kind it may not refuse.
    let mut refused: Vec<String> = Vec::new();
    // The plan's rows, or a pass on L1, against L3's.
    let mut look_failures: Vec<String> = Vec::new();
    let mut next = 0;
    for it in &items {
        let row = rows.entry(it.origin).or_default();
        let flags = it.flags();
        let v8_syntax = &answers[next];
        let v8_matches = &answers[next + 1..next + 1 + it.subjects.len()];
        next += 1 + it.subjects.len();
        let v8_valid = *v8_syntax == Answer::Valid;
        if let Answer::Error(e) = v8_syntax {
            assert!(
                e.starts_with("SyntaxError"),
                "{:?}: V8 threw {e}",
                it.pattern
            );
        }
        let mut disagree =
            |kind: &str, subject: Option<&str>, what: String, row_listed: &mut usize| {
                let key = Expected::key(kind, &it.pattern, &flags, subject);
                if expected.listed(&key) {
                    *row_listed += 1;
                } else {
                    failures.push(format!("{key}: {what}"));
                }
            };
        // (a) Syntax: valid (`Ok`), invalid (`Err`), or no verdict.
        let (ours, regex) = match verdict(it) {
            Verdict::Compiled(r) => (Some(Ok(())), Some(r)),
            Verdict::ValidRefused(e) => {
                *row.backref_refused
                    .entry(format!("{:?}", e.kind()))
                    .or_default() += 1;
                (Some(Ok(())), None)
            }
            Verdict::Invalid(e) => (Some(Err(e)), None),
            Verdict::Apart(e) => {
                row.apart += 1;
                *apart.entry(format!("{:?}", e.kind())).or_default() += 1;
                (None, None)
            }
        };
        // The engine found it invalid: a syntax disagreement, reported above.
        let ours_invalid = matches!(ours, Some(Err(_)));
        match ours {
            None => {}
            Some(Ok(())) if v8_valid => {
                row.syntax_agree += 1;
                if regex.is_none() {
                    row.valid_refused += 1;
                }
            }
            Some(Err(_)) if !v8_valid => {
                row.syntax_agree += 1;
                row.syntax_agree_invalid += 1;
            }
            Some(Err(e)) => disagree(
                "syntax",
                None,
                format!("refused ({e}), V8 accepts it"),
                &mut row.syntax_listed,
            ),
            Some(Ok(())) => disagree(
                "syntax",
                None,
                format!("accepted, V8 refuses it: {v8_syntax:?}"),
                &mut row.syntax_listed,
            ),
        }
        if !v8_valid {
            continue;
        }
        // The items compared under `i`, counted.
        row.ignore_case += usize::from(it.ignore_case);
        // (b) L3, and L1 and L0 where they apply; `Regex::is_match` runs
        // one of the three.
        if let Some(r) = &regex {
            row.look_patterns += usize::from(r.ir.lookarounds > 0);
            row.backref_patterns += usize::from(r.backrefs.is_some());
            let dfa = Dfa::new(&r.nfa, &it.options()).ok();
            let shape = analysis::shape(&r.ir);
            for (s, a) in it.subjects.iter().zip(v8_matches) {
                let &Answer::Match(want) = a else {
                    panic!("{:?}: V8 answered {a:?} to a match", it.pattern)
                };
                let got = r.run_l3(s, &mut crate::pikevm::NoCount);
                if got == want {
                    row.l3_agree += 1;
                    row.look_agree += usize::from(r.ir.lookarounds > 0);
                    row.backref_agree += usize::from(r.backrefs.is_some());
                } else {
                    disagree(
                        "l3",
                        Some(s),
                        format!("L3 {got}, V8 {want}"),
                        &mut row.l3_listed,
                    );
                }
                if let Some(d) = &dfa {
                    let got = d.is_match(s);
                    if got == want {
                        row.l1_agree += 1;
                    } else {
                        disagree(
                            "l1",
                            Some(s),
                            format!("L1 {got}, V8 {want}"),
                            &mut row.l1_listed,
                        );
                    }
                }
                if let Some(l) = &shape {
                    let got = l.is_match(s);
                    if got == want {
                        row.l0_agree += 1;
                    } else {
                        disagree(
                            "l0",
                            Some(s),
                            format!("L0 {got}, V8 {want}"),
                            &mut row.l0_listed,
                        );
                    }
                }
                assert_eq!(
                    r.is_match(s),
                    got,
                    "{:?} on {s:?}: Regex::is_match against L3",
                    it.pattern
                );
                // The plan's rows (a shortcut's at boundary 0) and each
                // pass on L1 against the full passes on L3.
                let compared = r.compare_look_rungs(s);
                row.look_rows += compared.rows + compared.l1_rows;
                row.look_bit0 += compared.bit0;
                look_failures.extend(
                    compared
                        .differences
                        .into_iter()
                        .map(|d| format!("{:?} /{flags} on {s:?}: {d}", it.pattern)),
                );
            }
        }
        // (c) The reference matcher, where the subjects are short.
        if !it.reference {
            continue;
        }
        let reference = match Reference::new(&it.pattern, &it.options()) {
            Ok(f) => f,
            Err(e) => {
                // Any refusal is a failure, but where the engine found the
                // pattern invalid too (a syntax disagreement, reported above,
                // since both read the same parser).
                if !ours_invalid {
                    *row.reference_refused
                        .entry(format!("{:?}", e.kind()))
                        .or_default() += 1;
                    refused.push(format!(
                        "{:?} /{flags}: Reference::new refused it ({e}), V8 accepts it",
                        it.pattern
                    ));
                }
                continue;
            }
        };
        for (s, a) in it.subjects.iter().zip(v8_matches) {
            let &Answer::Match(want) = a else {
                panic!("{:?}: V8 answered {a:?} to a match", it.pattern)
            };
            let decided = reference.is_match(s, FUEL);
            if let Some(got) = decided {
                row.reference_decided += 1;
                row.reference_matched += usize::from(got);
            }
            match decided {
                None => row.reference_undecided += 1,
                Some(got) if got == want => row.reference_agree += 1,
                Some(got) => disagree(
                    "reference",
                    Some(s),
                    format!("the reference {got}, V8 {want}"),
                    &mut row.reference_listed,
                ),
            }
        }
    }
    assert_eq!(next, answers.len());
    failures.extend(refused);
    failures.extend(look_failures);
    for e in expected.unused() {
        failures.push(format!(
            "listed in tests/node/disagreements.txt but agrees, or no such case: {e}"
        ));
    }
    let listed = expected.count();
    println!(
        "{} generated patterns (seed {SEED:#x}), {from_test262} distinct test262 patterns, \
         {} queries",
        PATTERNS,
        queries.len()
    );
    Outcome {
        rows,
        failures,
        apart,
        listed,
    }
}

/// The code points every property value is compared at: spread over the
/// Basic Multilingual Plane, the Supplementary Multilingual Plane and the
/// rest (surrogates skipped), plus a few chosen ones.
fn sample_code_points() -> Vec<char> {
    let mut v: Vec<char> = Vec::new();
    let spans = [
        (7u32, 0xFFFF, 263u32),
        (0x1_0000, 0x1_FFFF, 997),
        (0x2_0000, 0x10_FFFF, 65_521),
    ];
    for (lo, hi, step) in spans {
        let mut c = lo;
        while c <= hi {
            v.extend(char::from_u32(c));
            c += step;
        }
    }
    v.extend([
        'a',
        'Z',
        '_',
        '0',
        '\u{A0}',
        '\u{E9}',
        '\u{17F}',
        '\u{212A}',
        '\u{3C9}',
        '\u{640}',
        '\u{663}',
        '\u{951}',
        '\u{2028}',
        '\u{3000}',
        '\u{65E5}',
        '\u{FEFF}',
        '\u{10400}',
        '\u{1F600}',
        '\u{E0001}',
        '\u{10FFFF}',
    ]);
    v.sort_unstable();
    v.dedup();
    v
}

/// The binary properties that no assignment of a code point changes, whose
/// differences at a newly assigned code point are never excused: `Any`,
/// `ASCII` and `ASCII_Hex_Digit` are fixed sets, and Unicode's stability
/// policy fixes Noncharacter_Code_Point, Pattern_Syntax and
/// Pattern_White_Space, each spelling listed.
const UNCHANGED_BY_ASSIGNMENT: &[&str] = &[
    "Any",
    "ASCII",
    "AHex",
    "ASCII_Hex_Digit",
    "NChar",
    "Noncharacter_Code_Point",
    "Pat_Syn",
    "Pattern_Syntax",
    "Pat_WS",
    "Pattern_White_Space",
];

/// (d) Every property value's code points against V8's: the syntax of every
/// spelling `\p{...}` accepts, and for one spelling per value, whether
/// `^\p{...}$` matches each sampled code point.
///
/// **The excuse for new characters.** A difference at a code point that V8
/// finds unassigned (`\p{Cn}`) and Unicode 17.0.0 assigns (the engine's
/// `\p{Cn}` refuses it) is excused, and counted apart by property value,
/// only where the new assignment explains it: either the engine finds the
/// property at the code point (the new character has it), or V8's verdict
/// there is its verdict at a code point unassigned in both versions (V8
/// gives the code point the value every unassigned one has, such as
/// `Cn`, `C` or `Script=Unknown`, which the assignment took away). Never
/// for the properties no assignment changes ([`UNCHANGED_BY_ASSIGNMENT`]),
/// and never where V8 gives the unassigned code point a property that the
/// other unassigned code points lack (a block default, such as
/// Extended_Pictographic's reserved ranges): those, and every other
/// difference, must be listed, with its reason, in
/// `tests/node/properties.txt` (whose entries must each still disagree).
#[test]
fn properties_against_v8() {
    if let Some(why) = node::absent() {
        assert!(
            !node_required(),
            "{why}, and ES_REGEX_REQUIRE_NODE=1 requires it"
        );
        println!("{why}: the property values against V8 skipped");
        return;
    }
    let spellings = crate::unicode::spellings();
    let samples = sample_code_points();
    let mut queries = Vec::new();
    for (s, first) in &spellings {
        let pattern = format!("^\\p{{{s}}}$");
        queries.push(Query {
            pattern: pattern.clone(),
            flags: String::new(),
            subject: None,
        });
        if *first {
            for c in &samples {
                queries.push(Query {
                    pattern: pattern.clone(),
                    flags: String::new(),
                    subject: Some(c.to_string()),
                });
            }
        }
    }
    let answers = node::ask(&queries);
    // V8's unassigned code points, from its answers for `\p{Cn}`.
    let mut next = 0;
    let mut v8_cn: Vec<bool> = Vec::new();
    for (s, first) in &spellings {
        next += 1;
        if *first {
            if s == "Cn" {
                v8_cn = answers[next..next + samples.len()]
                    .iter()
                    .map(|a| *a == Answer::Match(true))
                    .collect();
            }
            next += samples.len();
        }
    }
    assert_eq!(v8_cn.len(), samples.len(), "no answers for \\p{{Cn}}");
    let cn = Regex::new("^\\p{Cn}$").unwrap();
    // A sampled code point unassigned in both versions, and not a
    // noncharacter: what V8 answers there is what it gives every
    // unassigned code point outside a block with defaults of its own.
    let nchar = Regex::new("^\\p{NChar}$").unwrap();
    let unassigned = samples
        .iter()
        .zip(&v8_cn)
        .position(|(c, &v8)| {
            let s = c.to_string();
            v8 && cn.is_match(&s) && !nchar.is_match(&s)
        })
        .expect("a sampled code point unassigned in both versions");
    let mut excused: BTreeMap<String, usize> = BTreeMap::new();
    let list = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/node/properties.txt");
    let mut expected = Expected::load(&list);
    let mut failures = Vec::new();
    let (mut syntax, mut members, mut listed, mut newer, mut values) = (0, 0, 0, 0, 0);
    let mut next = 0;
    for (s, first) in &spellings {
        let pattern = format!("^\\p{{{s}}}$");
        let v8_valid = answers[next] == Answer::Valid;
        next += 1;
        let ours = Regex::new(&pattern);
        if ours.is_ok() == v8_valid {
            syntax += 1;
        } else if expected.listed(&Expected::key("syntax", &pattern, "", None)) {
            listed += 1;
        } else {
            failures.push(format!(
                "{}: ours {:?}, V8 {:?}",
                Expected::key("syntax", &pattern, "", None),
                ours.as_ref().map(drop),
                answers[next - 1]
            ));
        }
        if !*first {
            continue;
        }
        let v8 = &answers[next..next + samples.len()];
        next += samples.len();
        let (Ok(r), true) = (ours, v8_valid) else {
            continue;
        };
        values += 1;
        for ((c, a), &unassigned_in_v8) in samples.iter().zip(v8).zip(&v8_cn) {
            let want = *a == Answer::Match(true);
            let subject = c.to_string();
            let got = r.is_match(&subject);
            if got == want {
                members += 1;
            } else if unassigned_in_v8
                && !cn.is_match(&subject)
                && !UNCHANGED_BY_ASSIGNMENT.contains(&s.as_str())
                && (got || want == (v8[unassigned] == Answer::Match(true)))
            {
                newer += 1;
                *excused.entry(s.clone()).or_default() += 1;
            } else if expected.listed(&Expected::key("property", &pattern, "", Some(&subject))) {
                listed += 1;
            } else {
                failures.push(format!(
                    "{}: ours {got}, V8 {want}",
                    Expected::key("property", &pattern, "", Some(&subject))
                ));
            }
        }
    }
    assert_eq!(next, answers.len());
    println!(
        "property values against V8: {} spellings ({syntax} syntax verdicts agreeing), \
         {values} values at {} code points ({members} agreeing, {newer} on code points \
         unassigned in V8's Unicode version and assigned in 17.0.0), {listed} listed",
        spellings.len(),
        samples.len()
    );
    println!(
        "  excused as new in 17.0.0, by property value (the code point sampled as unassigned \
         in both: U+{:04X}): {excused:?}",
        u32::from(samples[unassigned])
    );
    for e in expected.unused() {
        failures.push(format!(
            "listed in tests/node/properties.txt but agrees, or no such case: {e}"
        ));
    }
    assert!(
        failures.is_empty(),
        "{} unexpected results against V8:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// (e) Simple case folding against V8's, which takes it from ICU, not from
/// this engine's tables: so a mistake in the generator's reading of
/// CaseFolding.txt (its C and S filter, say), which the generator's own
/// checks and the reference matcher would share, shows here.
///
/// For every code point X of every folding class (the source and target
/// of each of the 1,512 mappings), and for every code point Rust's `core`
/// gives a one-character lower or upper case different from itself (an
/// independent source of candidates: such as U+0130, whose mapping to `i`
/// is CaseFolding.txt's T, which `u` mode does not apply), the subjects
/// are the members of X's folding class and the one-character lower and
/// upper cases of each, and the question is whether `^(?i:\u{X})$`
/// matches the subject, X written as an escape. The engine and V8 must
/// agree on every subject; a difference must be listed, with its reason,
/// in `tests/node/folding.txt` (whose entries must each still disagree),
/// and must involve a code point V8 finds unassigned (a mapping new in
/// Unicode 17.0.0), which the test checks.
#[test]
fn case_folding_against_v8() {
    use crate::unicode::codec;
    if let Some(why) = node::absent() {
        assert!(
            !node_required(),
            "{why}, and ES_REGEX_REQUIRE_NODE=1 requires it"
        );
        println!("{why}: the case folding against V8 skipped");
        return;
    }
    // The folding classes from the engine's table: by folding, its members.
    let (fold, deltas) = crate::unicode::fold_tables();
    let mut classes: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut class_of: BTreeMap<u32, u32> = BTreeMap::new();
    for &e in fold {
        let (source, target) = (codec::key(e), codec::other(e, deltas, false).unwrap());
        classes
            .entry(target)
            .or_insert_with(|| alloc::vec![target])
            .push(source);
        class_of.insert(source, target);
        class_of.insert(target, target);
    }
    assert_eq!(fold.len(), 1_512, "the simple folding mappings");
    let one = |s: &mut dyn Iterator<Item = char>| -> Option<char> {
        let c = s.next()?;
        s.next().is_none().then_some(c)
    };
    let cases = |c: char| -> Vec<char> {
        [one(&mut c.to_lowercase()), one(&mut c.to_uppercase())]
            .into_iter()
            .flatten()
            .filter(|&x| x != c)
            .collect()
    };
    // The patterns' code points: every class member, and every code point
    // with a one-character case different from itself.
    let mut xs: Vec<u32> = class_of.keys().copied().collect();
    let from_classes = xs.len();
    xs.extend(
        (0..=0x10_FFFFu32)
            .filter_map(char::from_u32)
            .filter(|&c| !cases(c).is_empty())
            .map(u32::from),
    );
    xs.sort_unstable();
    xs.dedup();
    let mut queries = Vec::new();
    let mut cases_of: Vec<(u32, Vec<char>)> = Vec::new();
    let mut from_core = 0usize;
    for &x in &xs {
        let members: Vec<u32> = class_of
            .get(&x)
            .and_then(|f| classes.get(f))
            .cloned()
            .unwrap_or_else(|| alloc::vec![x]);
        let mut subjects: Vec<char> = members.iter().filter_map(|&m| char::from_u32(m)).collect();
        for m in members.iter().filter_map(|&m| char::from_u32(m)) {
            for c in cases(m) {
                if !members.contains(&u32::from(c)) {
                    from_core += 1;
                    subjects.push(c);
                }
            }
        }
        subjects.sort_unstable();
        subjects.dedup();
        let pattern = format!("^(?i:\\u{{{x:X}}})$");
        for c in &subjects {
            queries.push(Query {
                pattern: pattern.clone(),
                flags: String::new(),
                subject: Some(c.to_string()),
            });
        }
        cases_of.push((x, subjects));
    }
    let answers = node::ask(&queries);
    let list = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/node/folding.txt");
    let mut expected = Expected::load(&list);
    let mut failures = Vec::new();
    let (mut agree, mut listed, mut matched) = (0usize, 0usize, 0usize);
    let mut listed_pairs: Vec<(u32, u32, String)> = Vec::new();
    let mut answer = answers.iter();
    for (x, subjects) in &cases_of {
        let pattern = format!("^(?i:\\u{{{x:X}}})$");
        let r = Regex::new(&pattern).unwrap_or_else(|e| panic!("{pattern}: {e}"));
        for c in subjects {
            let subject = c.to_string();
            let Some(&Answer::Match(want)) = answer.next() else {
                panic!("{pattern}: V8 gave no match verdict");
            };
            let got = r.is_match(&subject);
            matched += usize::from(got);
            let key = Expected::key("fold", &pattern, "", Some(&subject));
            if got == want {
                agree += 1;
            } else if expected.listed(&key) {
                listed += 1;
                listed_pairs.push((*x, u32::from(*c), key));
            } else {
                failures.push(format!("{key}: ours {got}, V8 {want}"));
            }
        }
    }
    assert!(answer.next().is_none());
    // A listed difference must involve a code point V8 finds unassigned
    // (`\p{Cn}`): a mapping new in Unicode 17.0.0, which is the only
    // reason the list may give.
    let cn_queries: Vec<Query> = listed_pairs
        .iter()
        .flat_map(|&(x, c, _)| [x, c])
        .map(|cp| Query {
            pattern: "^\\p{Cn}$".to_string(),
            flags: String::new(),
            subject: Some(char::from_u32(cp).unwrap().to_string()),
        })
        .collect();
    let cn_answers = node::ask(&cn_queries);
    for ((_, _, key), pair) in listed_pairs.iter().zip(cn_answers.chunks(2)) {
        if !pair.contains(&Answer::Match(true)) {
            failures.push(format!(
                "{key}: listed, but V8 assigns both code points, so Unicode's version \
                 does not explain it"
            ));
        }
    }
    println!(
        "case folding against V8: {} mappings in {} classes; {} patterns ({from_classes} \
         class members, {} more from core's case mappings), {} subjects ({from_core} from \
         core's case mappings outside the class), {agree} agreeing ({matched} matching in \
         the engine), {listed} listed",
        fold.len(),
        classes.len(),
        xs.len(),
        xs.len() - from_classes,
        queries.len()
    );
    for e in expected.unused() {
        failures.push(format!(
            "listed in tests/node/folding.txt but agrees, or no such case: {e}"
        ));
    }
    assert!(
        failures.is_empty(),
        "{} unexpected results against V8:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
