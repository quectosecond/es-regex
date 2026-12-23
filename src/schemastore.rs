//! SchemaStore's lookaround patterns (`docs/prior-art/pattern_census.md`,
//! "The lookaround patterns"): the 44 distinct patterns of the catalogue
//! that use lookahead (none uses lookbehind), taken from schema positions
//! as the census takes them (`pattern` strings and `patternProperties`
//! keys, `plan_census.rs`'s walk), from every schema of
//! `src/schemas/json/`, the whole catalogue, which the census reads too.
//! Every one must compile; then, on the strings of SchemaStore's own test
//! instances of the schemas that use each (`src/test/<schema>/*.json`,
//! every string value and object key, where the file parses), on
//! generated strings over the pattern's own characters (some past 64 code
//! points, the row form's boundary), and on strings guided by the
//! pattern's own automata ([`guided`]), the plan's verdict (each pass and
//! the main pass on L1 where built) must equal L3's, the plan's rows (a
//! shortcut's at boundary 0) and each pass on L1 must give L3's, L3 must
//! stay within its step bound, and L3 must agree with the reference
//! matcher wherever it decides within its fuel and with V8 (through
//! Node.js) when `node` is on `PATH`. The run counts what it compared,
//! and the cases in which a lookaround decides the verdict (removing it
//! changes it), each against a floor, so that it cannot pass vacuously.
//!
//! These schemas are in neither of json-schema-check's benchmark sets (its
//! pool excludes patterns it refuses, these among them), and its held-out
//! set is not read. `#[ignore]`d, because it reads a checkout of that
//! validator, which nothing else in the tests needs
//! (`../json-schema-check`, or the directory `ES_REGEX_JSC` names), as
//! `plan_census.rs` does. Run with
//! `cargo test --release schemastore -- --ignored --nocapture`.

use crate::common::big_stack;
use crate::common::gen::{self, Rng};
use crate::common::json::Json;
use crate::common::node::{self, Answer, Query};
use crate::ir::IrKind;
use crate::nfa::{Inst, Nfa};
use crate::pikevm::Steps;
use crate::plan_census::{read, walk};
use crate::reference::Reference;
use crate::Regex;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use std::path::{Path, PathBuf};
use std::{env, fs, println};

/// The distinct lookaround patterns the census counts.
const CENSUS: usize = 44;
/// The reference matcher's fuel per case.
const FUEL: u64 = 2_000_000;
/// Instance strings longer than this (in code points) are left to L3 and
/// V8: the reference matcher is exponential.
const REFERENCE_MAX: usize = 200;
/// The most instance strings per pattern, the shortest first.
const MAX_STRINGS: usize = 400;
/// Generated strings per pattern.
const GENERATED: usize = 60;
/// The least counts of a run, about nine tenths of those of the run that
/// set them (2026-11-08, Node.js on `PATH`; in comments), so that a run
/// cannot pass on a catalogue read wrongly, strings lost, or lookarounds
/// that never matter: instance strings (5,118),
const MIN_REAL: usize = 4_600;
/// strings past 64 code points (257),
const MIN_LONG: usize = 230;
/// cases the reference matcher decided (10,385),
const MIN_DECIDED: usize = 9_300;
/// rows compared, at every boundary or a shortcut's at boundary 0 (33,634),
const MIN_ROWS: usize = 30_000;
/// cases in which a lookaround decides the verdict (675),
const MIN_DECIDING: usize = 600;
/// patterns of the 44 with such a case (34),
const MIN_DECIDING_PATTERNS: usize = 30;
/// and cases in which a lookahead that takes the shortcut decides (551).
const MIN_DECIDING_SHORTCUT: usize = 490;

/// Guided strings per pattern ([`guided`]).
const GUIDED: usize = 60;

/// Where a case's string comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum From {
    /// SchemaStore's test instances.
    Instance,
    /// Drawn over the pattern's own characters.
    Generated,
    /// Guided by the pattern's automata ([`guided`]).
    Guided,
}

/// Whether `p` spells a lookaround (a candidate; compiling decides).
fn spells_lookaround(p: &str) -> bool {
    ["(?=", "(?!", "(?<=", "(?<!"].iter().any(|o| p.contains(o))
}

/// A string `nfa` reads on its way to `Match`, by a random walk from its
/// start: a random way at each split, a code point of each set (its
/// interval's first, or one drawn from it), assertions and lookarounds
/// passed as if they held. A candidate, then, not always a member of the
/// language; `None` past `max` code points or a bounded number of steps.
fn sample(nfa: &Nfa, rng: &mut Rng, max: usize) -> Option<String> {
    let mut out = String::new();
    let mut taken = 0;
    let mut pc = nfa.start;
    for _ in 0..64 * (max + 1) * nfa.len().max(1) {
        match *nfa.insts.get(pc as usize)? {
            Inst::Match => return Some(out),
            Inst::Split(a, b) => pc = if rng.one_in(2) { a } else { b },
            Inst::Assert(_, next) | Inst::Look { next, .. } => pc = next,
            Inst::Set { first, len, next } => {
                let set = nfa.set(first, len);
                if taken == max || set.is_empty() {
                    return None;
                }
                let &(lo, hi) = rng.pick(set);
                let c = if rng.one_in(2) {
                    lo
                } else {
                    lo + rng.below((hi - lo) as usize + 1) as u32
                };
                out.push(char::from_u32(c)?);
                taken += 1;
                pc = next;
            }
        }
    }
    None
}

/// [`GUIDED`] strings for `r` from its own automata, which make its
/// lookarounds decide far more often than strings drawn at random do (a
/// lookahead's body, such as `variables$`, is rarely drawn): strings the
/// pattern's NFA reads, strings a lookaround's body reads, and the two
/// spliced together, each of at most 24 code points ([`sample`]).
fn guided(r: &Regex, rng: &mut Rng) -> Vec<String> {
    let sizes = r.ir.sizes();
    let bodies: Vec<Nfa> =
        r.ir.nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| matches!(n.kind, IrKind::Look { .. }))
            .filter_map(|(i, _)| Nfa::body_as_written(&r.ir, i as u32, &sizes).ok())
            .collect();
    let mut out = Vec::new();
    while out.len() < GUIDED {
        let whole = sample(&r.nfa, rng, 24).unwrap_or_default();
        let part = if bodies.is_empty() {
            None
        } else {
            sample(rng.pick(&bodies), rng, 24)
        }
        .unwrap_or_default();
        out.push(match rng.below(4) {
            0 => whole,
            1 => part,
            2 => {
                let at = rng.below(whole.chars().count() + 1);
                let mut s: String = whole.chars().take(at).collect();
                s.push_str(&part);
                s.extend(whole.chars().skip(at));
                s
            }
            _ => part + &whole,
        });
    }
    out
}

/// Every string value and object key in `v`.
fn strings(v: &Json, out: &mut BTreeSet<String>) {
    let mut stack = alloc::vec![v];
    while let Some(v) = stack.pop() {
        match v {
            Json::Str(s) => {
                out.insert(s.clone());
            }
            Json::Arr(a) => stack.extend(a.iter()),
            Json::Obj(m) => {
                for (k, x) in m {
                    out.insert(k.clone());
                    stack.push(x);
                }
            }
            _ => {}
        }
    }
}

/// The JSON files under `dir`, sorted, recursively.
fn json_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = alloc::vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "json") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

#[derive(Debug, Default)]
struct Counts {
    patterns: usize,
    passes: usize,
    passes_l1: usize,
    main_l1: usize,
    shortcuts: usize,
    main_l3: BTreeMap<String, usize>,
    instance_files: usize,
    unreadable: usize,
    real: usize,
    generated: usize,
    guided: usize,
    /// Guided strings dropped for a code point new to V8.
    newer: usize,
    long: usize,
    reference_decided: usize,
    reference_undecided: usize,
    matched: usize,
    v8: usize,
    worst: f64,
    /// The plan's rows compared with L3's at every boundary, and the
    /// shortcuts' at boundary 0 (`Looks::compare_rungs`).
    rows: usize,
    bit0: usize,
    /// The cases in which a lookaround decides the verdict (removing it
    /// changes it), and the patterns with at least one such case.
    deciding: usize,
    deciding_patterns: usize,
    /// The cases in which a lookahead that takes the boundary-0 shortcut
    /// decides the verdict.
    deciding_shortcut: usize,
}

#[test]
#[ignore = "reads SchemaStore from json-schema-check's sibling checkout"]
fn schemastore_lookarounds() {
    let root = env::var_os("ES_REGEX_JSC").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../json-schema-check"),
        PathBuf::from,
    );
    let store = root.join("data/bench/schemastore/src");
    assert!(
        store.join("schemas/json").is_dir(),
        "SchemaStore not found at {}",
        store.display()
    );
    let (c, failures) = big_stack(move || run(&store));
    println!("{c:#?}");
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // Enough was compared for the agreement to mean something: every
    // census pattern (checked above), the instance strings and the
    // generated ones, the reference's verdicts, V8's where it runs, and
    // lookarounds that decide verdicts, in most of the patterns.
    let mut weak = Vec::new();
    for (what, got, floor) in [
        ("instance strings", c.real, MIN_REAL),
        ("generated strings", c.generated, CENSUS * GENERATED),
        ("guided strings", c.guided, CENSUS * GUIDED * 9 / 10),
        ("strings past 64 code points", c.long, MIN_LONG),
        (
            "cases the reference decided",
            c.reference_decided,
            MIN_DECIDED,
        ),
        ("rows compared", c.rows + c.bit0, MIN_ROWS),
        ("cases a lookaround decides", c.deciding, MIN_DECIDING),
        (
            "patterns whose lookarounds decide a case",
            c.deciding_patterns,
            MIN_DECIDING_PATTERNS,
        ),
        (
            "cases a shortcut's lookahead decides",
            c.deciding_shortcut,
            MIN_DECIDING_SHORTCUT,
        ),
    ] {
        if got < floor {
            weak.push(format!("{what}: {got}, under {floor}"));
        }
    }
    if node::available() && c.v8 < c.real + c.generated + c.guided {
        weak.push(format!("V8's verdicts: {}", c.v8));
    }
    assert!(weak.is_empty(), "{}", weak.join("\n"));
}

fn run(store: &Path) -> (Counts, Vec<String>) {
    let mut c = Counts::default();
    let mut failures = Vec::new();
    // The lookaround patterns, with the schemas that use them.
    let mut by_pattern: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for f in json_files(&store.join("schemas/json")) {
        let Some(v) = read(&f) else { continue };
        let mut found = Vec::new();
        walk(&v, &mut found);
        let stem = f.file_stem().map(|s| s.to_string_lossy().into_owned());
        for p in found.into_iter().filter(|p| spells_lookaround(p)) {
            by_pattern.entry(p).or_default().extend(stem.clone());
        }
    }
    // Every candidate compiles; those with a lookaround are the census's.
    let mut compiled: Vec<(String, Regex, Reference, BTreeSet<String>)> = Vec::new();
    for (p, schemas) in by_pattern {
        match (Regex::new(&p), Reference::new(&p, &crate::Options::new())) {
            (Ok(r), Ok(f)) => {
                if r.ir.lookarounds > 0 {
                    compiled.push((p, r, f, schemas));
                }
            }
            (a, b) => failures.push(format!(
                "{p:?}: the engine {:?}, the reference {:?}",
                a.err(),
                b.err()
            )),
        }
    }
    c.patterns = compiled.len();
    if c.patterns != CENSUS {
        failures.push(format!(
            "{} distinct lookaround patterns, the census counts {CENSUS}",
            c.patterns
        ));
    }
    // The cases: (pattern index, subject, where it comes from).
    let mut cases: Vec<(usize, String, From)> = Vec::new();
    let mut rng = Rng::new(0x5EED_E600_5C00);
    // The guided strings from a sequence of their own, so that the
    // generated ones stay as they were.
    let mut guided_rng = Rng::new(0x5EED_E600_5C01);
    for (i, (p, r, _, schemas)) in compiled.iter().enumerate() {
        if let crate::Plan::Look(l) = &r.plan {
            c.passes += l.len();
            c.passes_l1 += l.passes_on_l1();
            c.main_l1 += usize::from(l.main.is_ok());
            c.shortcuts += l.shortcuts();
            if let Err(why) = &l.main {
                *c.main_l3.entry(format!("{why:?}")).or_default() += 1;
            }
        }
        let mut real: BTreeSet<String> = BTreeSet::new();
        for s in schemas {
            for f in json_files(&store.join("test").join(s)) {
                c.instance_files += 1;
                match read(&f) {
                    Some(v) => strings(&v, &mut real),
                    None => c.unreadable += 1,
                }
            }
        }
        let mut real: Vec<String> = real.into_iter().collect();
        real.sort_by_key(|s| (s.chars().count(), s.clone()));
        real.truncate(MAX_STRINGS);
        for s in real {
            cases.push((i, s, From::Instance));
        }
        // Generated over the pattern's own characters and the tests'
        // alphabet, some past 64 code points.
        let mut alphabet: Vec<char> = Vec::new();
        for ch in p.chars() {
            if !"\\^$.*+?()[]{}|/-,=:!<>".contains(ch) && !alphabet.contains(&ch) {
                alphabet.push(ch);
            }
        }
        alphabet.truncate(12);
        alphabet.extend_from_slice(gen::ALPHABET);
        for j in 0..GENERATED {
            let max = if j % 6 == 5 { 140 } else { 24 };
            cases.push((
                i,
                gen::subject_from(&mut rng, &alphabet, max),
                From::Generated,
            ));
        }
        for s in guided(r, &mut guided_rng) {
            cases.push((i, s, From::Guided));
        }
    }
    // The guided strings draw code points from whole property sets,
    // Unicode 17.0.0's, which V8's may predate: one holding a code point
    // V8 finds unassigned (`\p{Cn}`) and the engine assigned is dropped,
    // as `node_differential.rs` excuses such code points ("The excuse for
    // new characters").
    if node::available() {
        let drawn: BTreeSet<char> = cases
            .iter()
            .filter(|x| x.2 == From::Guided)
            .flat_map(|x| x.1.chars())
            .collect();
        let queries: Vec<Query> = drawn
            .iter()
            .map(|ch| Query {
                pattern: "^\\p{Cn}$".into(),
                flags: String::new(),
                subject: Some(ch.to_string()),
            })
            .collect();
        let cn = Regex::new("^\\p{Cn}$").unwrap();
        let newer: BTreeSet<char> = drawn
            .iter()
            .zip(node::ask(&queries))
            .filter(|(ch, a)| *a == Answer::Match(true) && !cn.is_match(&ch.to_string()))
            .map(|(&ch, _)| ch)
            .collect();
        let before = cases.len();
        cases.retain(|x| x.2 != From::Guided || !x.1.chars().any(|ch| newer.contains(&ch)));
        c.newer = before - cases.len();
    }
    // V8's verdicts, if `node` runs.
    let v8: Option<Vec<Answer>> = node::available().then(|| {
        let queries: Vec<Query> = cases
            .iter()
            .map(|(i, s, _)| Query {
                pattern: compiled[*i].0.clone(),
                flags: String::new(),
                subject: Some(s.clone()),
            })
            .collect();
        node::ask(&queries)
    });
    if v8.is_none() {
        assert!(
            std::env::var_os("ES_REGEX_REQUIRE_NODE").is_none_or(|v| v != "1"),
            "no node with the pinned V8 on PATH, and ES_REGEX_REQUIRE_NODE=1 requires it"
        );
        println!("no node with the pinned V8 on PATH: the comparison with V8 skipped");
    }
    // Whether a lookaround of each pattern decides some verdict.
    let mut decided_in = alloc::vec![false; compiled.len()];
    for (q, (i, s, from)) in cases.iter().enumerate() {
        let (p, r, f, _) = &compiled[*i];
        let n = s.chars().count();
        c.real += usize::from(*from == From::Instance);
        c.generated += usize::from(*from == From::Generated);
        c.guided += usize::from(*from == From::Guided);
        c.long += usize::from(n >= 64);
        let mut steps = Steps::default();
        let l3 = r.run_l3(s, &mut steps);
        let bound = r.l3_bound(n as u64);
        c.worst = c.worst.max(steps.0 as f64 / bound as f64);
        if steps.0 > bound {
            failures.push(format!("{p:?} on {s:?}: {} steps over {bound}", steps.0));
        }
        let plan = r.is_match(s);
        if plan != l3 {
            failures.push(format!("{p:?} on {s:?}: the plan {plan}, L3 {l3}"));
        }
        let compared = r.compare_look_rungs(s);
        for d in compared.differences {
            failures.push(format!("{p:?} on {s:?}: {d}"));
        }
        c.rows += compared.rows;
        c.bit0 += compared.bit0;
        let deciding = r.look_deciding(s);
        if deciding.contains(&true) {
            c.deciding += 1;
            decided_in[*i] = true;
        }
        if let crate::Plan::Look(l) = &r.plan {
            c.deciding_shortcut += usize::from(
                deciding
                    .iter()
                    .zip(&l.passes)
                    .any(|(&d, p)| d && p.first().is_some()),
            );
        }
        c.matched += usize::from(l3);
        if n <= REFERENCE_MAX {
            match f.is_match(s, FUEL) {
                Some(want) => {
                    c.reference_decided += 1;
                    if want != l3 {
                        failures.push(format!("{p:?} on {s:?}: L3 {l3}, the reference {want}"));
                    }
                }
                None => c.reference_undecided += 1,
            }
        }
        if let Some(answers) = &v8 {
            match answers.get(q) {
                Some(&Answer::Match(want)) => {
                    c.v8 += 1;
                    if want != l3 {
                        failures.push(format!("{p:?} on {s:?}: L3 {l3}, V8 {want}"));
                    }
                }
                a => failures.push(format!("{p:?} on {s:?}: V8 answered {a:?}")),
            }
        }
    }
    c.deciding_patterns = decided_in.iter().filter(|&&d| d).count();
    (c, failures)
}
