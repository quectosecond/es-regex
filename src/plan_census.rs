//! Which rung json-schema-check's tuning set's patterns get, and how large
//! their DFAs are (`ARCHITECTURE.md`, "Open questions", 2: the tuning set's
//! state counts are to decide the L1 budget).
//!
//! `#[ignore]`d, because it reads a checkout of json-schema-check, the
//! validator the engine was written for, which nothing else in the tests
//! needs: its `bench/sets/tuning.txt` and the files it names under
//! `data/bench/` (the `schema` and `resource` lines), and `jsonschema`'s
//! keyword cases (`keywords.json`), the files `tools/pattern-census`'s
//! `set` and `cases` modes read. The patterns are taken as that tool takes
//! them: `pattern` strings and `patternProperties` keys under every
//! subschema keyword of drafts 7 to 2020-12. **Only the tuning set**: the
//! held-out set (`heldout.txt`) is never read, as it is never used to
//! choose anything. The checkout is `../json-schema-check` beside this one,
//! or the directory `ES_REGEX_JSC` names. Run with
//! `cargo test --release plan_census -- --ignored --nocapture`.

use crate::common::big_stack;
use crate::common::json::{self, Json};
use crate::dfa::Dfa;
use crate::{Options, Plan, Regex};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use std::path::{Path, PathBuf};
use std::{env, fs, println};

/// The keywords whose values are maps of subschemas.
const MAPS: &[&str] = &[
    "properties",
    "$defs",
    "definitions",
    "dependentSchemas",
    "dependencies",
];

/// The keywords whose values are a subschema or an array of them.
const SUBSCHEMAS: &[&str] = &[
    "allOf",
    "anyOf",
    "oneOf",
    "prefixItems",
    "items",
    "additionalItems",
    "not",
    "if",
    "then",
    "else",
    "additionalProperties",
    "unevaluatedProperties",
    "unevaluatedItems",
    "contains",
    "propertyNames",
    "contentSchema",
];

/// Every pattern of the schema `v`, from schema positions only (the census
/// tool's walk, with an explicit stack).
pub(crate) fn walk(v: &Json, out: &mut Vec<String>) {
    let mut stack = vec![v];
    while let Some(v) = stack.pop() {
        let Json::Obj(m) = v else { continue };
        for (k, x) in m {
            match k.as_str() {
                "pattern" => {
                    if let Json::Str(s) = x {
                        out.push(s.clone());
                    }
                }
                "patternProperties" => {
                    if let Json::Obj(pp) = x {
                        for (key, s) in pp {
                            out.push(key.clone());
                            stack.push(s);
                        }
                    }
                }
                k if MAPS.contains(&k) => {
                    if let Json::Obj(mm) = x {
                        stack.extend(mm.iter().map(|(_, s)| s));
                    }
                }
                k if SUBSCHEMAS.contains(&k) => match x {
                    Json::Arr(a) => stack.extend(a.iter()),
                    _ => stack.push(x),
                },
                _ => {}
            }
        }
    }
}

/// Reads one JSON file (a byte-order mark dropped); `None` if it does not
/// parse.
pub(crate) fn read(path: &Path) -> Option<Json> {
    let bytes = fs::read(path).ok()?;
    let b = bytes
        .strip_prefix(b"\xEF\xBB\xBF")
        .unwrap_or(&bytes)
        .to_vec();
    std::panic::catch_unwind(move || json::parse(&b)).ok()
}

/// The `p`th percentile of sorted `v`, nearest rank.
fn pct(v: &[usize], p: usize) -> usize {
    if v.is_empty() {
        return 0;
    }
    let i = (v.len() * p).div_ceil(100).max(1) - 1;
    v[i.min(v.len() - 1)]
}

struct Census {
    files: usize,
    unread: usize,
    occurrences: usize,
    patterns: BTreeMap<String, usize>,
}

/// The tuning set's patterns, with how often each occurs.
fn collect(root: &Path) -> Census {
    let setfile = root.join("bench/sets/tuning.txt");
    assert!(setfile.file_name().is_some_and(|f| f == "tuning.txt"));
    let text =
        fs::read_to_string(&setfile).unwrap_or_else(|e| panic!("{}: {e}", setfile.display()));
    let data = root.join("data/bench");
    let mut paths: BTreeSet<PathBuf> = BTreeSet::new();
    for line in text.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() >= 3 && (w[0] == "schema" || w[0] == "resource") {
            paths.insert(data.join(w[2]));
        }
    }
    let mut c = Census {
        files: 0,
        unread: 0,
        occurrences: 0,
        patterns: BTreeMap::new(),
    };
    let mut found: Vec<String> = Vec::new();
    for p in &paths {
        c.files += 1;
        match read(p) {
            Some(v) => walk(&v, &mut found),
            None => c.unread += 1,
        }
    }
    // jsonschema's keyword cases: an array of {"schema", ...}.
    let kw = data.join("jsonschema/crates/benchmark/data/keywords.json");
    c.files += 1;
    match read(&kw) {
        Some(Json::Arr(cases)) => {
            for case in &cases {
                if let Some(s) = case.get("schema") {
                    walk(s, &mut found);
                }
            }
        }
        _ => c.unread += 1,
    }
    c.occurrences = found.len();
    for p in found {
        *c.patterns.entry(p).or_default() += 1;
    }
    c
}

#[test]
#[ignore = "reads json-schema-check's tuning set from a sibling checkout"]
fn plan_census() {
    let root = env::var_os("ES_REGEX_JSC").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../json-schema-check"),
        PathBuf::from,
    );
    let report = big_stack(move || run(&root));
    println!("{report}");
}

fn run(root: &Path) -> String {
    let c = collect(root);
    let mut out = String::new();
    let mut line = |s: String| {
        out.push_str(&s);
        out.push('\n');
    };
    line(format!(
        "tuning set: {} files read ({} unreadable), {} occurrences, {} distinct patterns",
        c.files - c.unread,
        c.unread,
        c.occurrences,
        c.patterns.len()
    ));
    let o = Options::default();
    let mut shapes: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut l1: Vec<(usize, usize, usize, String)> = Vec::new();
    // The states of the subset construction, before minimisation: what
    // the budget counts.
    let mut built: Vec<usize> = Vec::new();
    let mut l3: Vec<(String, String)> = Vec::new();
    let mut refused: Vec<(String, String)> = Vec::new();
    for p in c.patterns.keys() {
        match Regex::with_options(p, &o) {
            Ok(r) => match &r.plan {
                Plan::Literal(l) => *shapes.entry(l.name()).or_default() += 1,
                Plan::Dfa(d) => {
                    l1.push((d.states(), d.bytes(), d.classes(), p.clone()));
                    if let Ok(raw) = Dfa::build(&r.nfa, &o, false) {
                        built.push(raw.states());
                    }
                }
                Plan::Nfa(why) => l3.push((format!("{why:?}"), p.clone())),
                // The tuning set holds no lookaround (the validator refuses
                // them today): counted with L3 if one appears.
                Plan::Look(_) => l3.push(("lookarounds".into(), p.clone())),
            },
            Err(e) => refused.push((format!("{:?}", e.kind()), p.clone())),
        }
    }
    let l0: usize = shapes.values().sum();
    line(format!(
        "L0 {l0}, L1 {}, L3 {}, refused {}",
        l1.len(),
        l3.len(),
        refused.len()
    ));
    line("L0 by shape:".to_string());
    for (s, n) in &shapes {
        line(format!("  {n:>5}  {s}"));
    }
    let mut states: Vec<usize> = l1.iter().map(|x| x.0).collect();
    let mut bytes: Vec<usize> = l1.iter().map(|x| x.1).collect();
    let mut classes: Vec<usize> = l1.iter().map(|x| x.2).collect();
    states.sort_unstable();
    bytes.sort_unstable();
    classes.sort_unstable();
    built.sort_unstable();
    for (what, v) in [
        ("states", &states),
        ("states before minimisation", &built),
        ("bytes", &bytes),
        ("classes", &classes),
    ] {
        line(format!(
            "L1 {what}: median {}, 90th percentile {}, 99th {}, max {}",
            pct(v, 50),
            pct(v, 90),
            pct(v, 99),
            v.last().copied().unwrap_or(0)
        ));
    }
    line("L1 states, distribution:".to_string());
    for (lo, hi) in [
        (0, 8),
        (9, 16),
        (17, 32),
        (33, 64),
        (65, 128),
        (129, 256),
        (257, 512),
        (513, 1024),
        (1025, 2048),
    ] {
        let n = states.iter().filter(|&&s| s >= lo && s <= hi).count();
        line(format!("  {lo:>5} to {hi:>5}: {n}"));
    }
    l1.sort();
    line("L1, the five largest by states:".to_string());
    for (s, b, k, p) in l1.iter().rev().take(5) {
        line(format!(
            "  {s:>5} states {b:>7} bytes {k:>3} classes  {}",
            short(p)
        ));
    }
    // What the patterns that kept L3 would need: their DFA under a budget
    // raised eightfold in states, with the work that permits, and no limit
    // on bytes.
    let mut big = Options::new();
    big.max_dfa_states = 1 << 14;
    big.max_dfa_bytes = u32::MAX;
    line(format!("L3 (the DFA over the budget): {}", l3.len()));
    for (why, p) in &l3 {
        let need = Regex::with_options(p, &o)
            .ok()
            .map(|r| match (Dfa::new(&r.nfa, &big), Dfa::build(&r.nfa, &big, false)) {
                (Ok(d), Ok(raw)) => format!(
                    "{} states ({} before minimisation), {} bytes, {} classes under the raised budget",
                    d.states(),
                    raw.states(),
                    d.bytes(),
                    d.classes()
                ),
                (Ok(d), Err(_)) => format!("{} states under the raised budget", d.states()),
                (Err(e), _) => format!("over the raised budget too: {e:?}"),
            })
            .unwrap_or_default();
        line(format!("  {why}: {need}: {}", short(p)));
    }
    line(format!("refused: {}", refused.len()));
    for (why, p) in &refused {
        line(format!("  {why}: {}", short(p)));
    }
    out
}

/// A pattern cut to 80 characters for the report.
fn short(p: &str) -> String {
    let n = p.chars().count();
    if n <= 80 {
        p.to_string()
    } else {
        let head: String = p.chars().take(77).collect();
        format!("{head}... ({n} characters)")
    }
}
