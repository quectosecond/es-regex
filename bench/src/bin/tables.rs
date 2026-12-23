//! Reads timed sessions (tools/bench.sh) and prints the tables, the cells,
//! the A/A noise and the score (AGENTS.md, "How a change is judged";
//! bench/README.md, "The protocol").
//!
//!   tables table <session-dir> [--noise <aa-dir>] [--compile <session-dir>] [--workload <file>]
//!                                                    the summary, every binary in the session
//!   tables cells <session-dir> <binary>              one line per cell: set/id r
//!   tables aa <session-dir> <engine:binary> <engine:binary>
//!                                                    A/A; writes aa-cells.txt and aa-ratios.txt there
//!   tables score <before-cells> <after-cells> <aa-cells> [--workload <file>]
//!   tables guard <before-cells> <after-cells> <aa-cells> [--workload <file>]
//!
//! A session's files are `match.<binary>.<run>.txt` (is_match rows) and
//! `compile.<binary>.<run>.txt` (compilation rows), each one process of
//! `es-regex-bench run` or `compile`. Pooling is smalti-json's and
//! json-schema-check's: a row's time is the median, over the session's
//! runs, of each run's median (ns per call).
//!
//! A cell is one distinct pattern of a set, on one core; its ratio r is
//! es-regex's time per call over the yardstick's, both from the same binary
//! (below 1: es-regex is faster). The yardstick is `regex` on the tuning
//! and held-out sets and fancy-regex on the lookaround set, which `regex`
//! cannot compile.
//!
//! **The weighting is per source schema** (PLAN.md, Decisions,
//! 2026-11-08): each source schema's cells' log r averaged first, then every
//! schema counted once, as json-schema-check pools its keyword micro cases;
//! a pattern in several schemas counts in each. One schema holds 457 of the
//! tuning set's 742 patterns, so counting every pattern once would let that
//! one family decide the score. The per-pattern figure (every distinct
//! pattern one cell of equal weight) is printed beside it, unscored.
//!
//! The score (PLAN.md, "Measurement"): over the tuning set, each cell's
//! log r before minus after, zero for a cell that moved by less than its A/A
//! spread, averaged per source schema and summed over the schemas; positive
//! keeps a change. Any cell more than 5% worse beyond its spread breaks the
//! floor, whatever its schema. The held-out guard: the same contributions
//! over the held-out set, averaged per source schema; a schema whose mean
//! loses more than 3% is a loss (for a schema of one cell, a cell losing
//! more than 3% and more than its spread). The held-out cells that lose so
//! on their own are listed beside it, unscored.
//!
//! The source schemas, and each pattern's longest string, come from the
//! workload file (`schemas=`, `maxlen=`; by default
//! `../../../data/bench/workload.txt`, the path from `bench/out/<machine>/`),
//! which `table` checks is the one the session timed; `score` and `guard`
//! stop if a cell has no source schema there.
//!
//! `aa` writes each cell's spread of the yardstick ratio to `aa-cells.txt`
//! (what `score` and `guard` read) and of es-regex's ratio to every other
//! engine timed to `aa-ratios.txt`; `table --noise <aa-dir>` reads the
//! latter, and counts a cell faster or slower than an engine only beyond
//! its spread for that ratio. `--compile <dir>` takes the compilation rows
//! from another session. The long-string report sets apart the cells whose
//! strings include one of more than 256 bytes: reported apart only, they
//! stay in every figure.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::process::exit;

/// The A/A spread a cell without one is given, in percent.
const DEFAULT_NOISE: f64 = 1.0;
/// The floor: no cell more than this much worse beyond its noise, in percent.
const FLOOR: f64 = 5.0;
/// The held-out guard, in percent (or the cell's spread, if wider).
const GUARD: f64 = 3.0;
/// The long-string report: cells with a string longer than this, in bytes
/// (the workload report's "over 256 bytes").
const LONG: usize = 256;
/// The workload file, from `bench/out/<machine>/` (where `tables` runs).
const WORKLOAD: &str = "../../../data/bench/workload.txt";
/// A row whose runs' medians spread by more than this (largest over
/// smallest, in percent) is listed as unstable.
const UNSTABLE: f64 = 10.0;
/// The engines, in the order they are printed.
const ORDER: [&str; 8] = [
    "es", "es2", "regex", "lite", "jsc", "fancy", "regress", "perex",
];

fn yardstick(set: &str) -> &'static str {
    if set == "lookaround" {
        "fancy"
    } else {
        "regex"
    }
}

/// (set, id, engine, mode, binary)
type RowKey = (String, String, String, String, String);

#[derive(Default)]
struct Session {
    rows: BTreeMap<RowKey, Vec<f64>>,
    /// Each run's `dist` histogram of a row, beside `rows`.
    dists: BTreeMap<RowKey, Vec<String>>,
    /// (set, id) -> the `info` line's fields.
    info: BTreeMap<(String, String), BTreeMap<String, String>>,
    /// (set, id, engine, binary) -> reason
    skips: BTreeMap<(String, String, String, String), String>,
    runs: BTreeSet<String>,
    binaries: BTreeSet<String>,
    /// The workloads the session's processes timed (their headers).
    workloads: BTreeSet<String>,
}

fn load(dir: &str) -> Session {
    let mut s = Session::default();
    let mut names: Vec<String> = fs::read_dir(dir)
        .unwrap_or_else(|e| die(&format!("{dir}: {e}")))
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .collect();
    // In run order (run 10 after run 9), so that a row's runs are listed
    // as they were taken.
    names.sort_by_key(|n| {
        let p: Vec<&str> = n.split('.').collect();
        let run = p.get(2).and_then(|r| r.parse::<u32>().ok()).unwrap_or(0);
        (p.first().map(|x| x.to_string()), run, n.clone())
    });
    for name in names {
        let p: Vec<&str> = name.split('.').collect();
        if p.len() != 4 || p[3] != "txt" || !matches!(p[0], "match" | "compile") {
            continue;
        }
        let (binary, run) = (p[1], p[2]);
        s.runs.insert(run.to_string());
        s.binaries.insert(binary.to_string());
        let text = fs::read_to_string(format!("{dir}/{name}"))
            .unwrap_or_else(|e| die(&format!("{name}: {e}")));
        for line in text.lines() {
            let t: Vec<&str> = line.split_whitespace().collect();
            match t.first() {
                Some(&"row") if t.len() > 6 => {
                    let Some(med) = t
                        .iter()
                        .find_map(|x| x.strip_prefix("med=")?.parse::<f64>().ok())
                    else {
                        continue;
                    };
                    let key: RowKey = (
                        t[1].into(),
                        t[2].into(),
                        t[3].into(),
                        t[4].into(),
                        binary.into(),
                    );
                    if let Some(d) = t.iter().find_map(|x| x.strip_prefix("dist=")) {
                        s.dists.entry(key.clone()).or_default().push(d.into());
                    }
                    s.rows.entry(key).or_default().push(med);
                }
                Some(&"info") if t.len() > 3 => {
                    let m = t[3..]
                        .iter()
                        .filter_map(|x| x.split_once('='))
                        .map(|(k, v)| (k.to_string(), v.to_string()))
                        .collect();
                    s.info.insert((t[1].into(), t[2].into()), m);
                }
                Some(&"skip") if t.len() > 4 => {
                    let why = line.splitn(5, ' ').nth(4).unwrap_or("").to_string();
                    s.skips
                        .insert((t[1].into(), t[2].into(), t[3].into(), binary.into()), why);
                }
                Some(&"#") if t.get(1) == Some(&"es-regex-bench") => {
                    if let Some(h) = t.iter().find_map(|x| x.strip_prefix("workload=")) {
                        s.workloads.insert(h.to_string());
                    }
                }
                _ => {}
            }
        }
    }
    s
}

fn median(xs: &[f64]) -> f64 {
    let mut s = xs.to_vec();
    s.sort_by(f64::total_cmp);
    let n = s.len();
    if n == 0 {
        return f64::NAN;
    }
    if n % 2 == 1 {
        s[n / 2]
    } else {
        (s[n / 2 - 1] + s[n / 2]) / 2.0
    }
}

fn pct(xs: &mut [f64], q: f64) -> f64 {
    if xs.is_empty() {
        return f64::NAN;
    }
    xs.sort_by(f64::total_cmp);
    xs[((q * (xs.len() - 1) as f64).floor() as usize).min(xs.len() - 1)]
}

fn geo(xs: &[f64]) -> f64 {
    if xs.is_empty() {
        return f64::NAN;
    }
    (xs.iter().map(|x| x.ln()).sum::<f64>() / xs.len() as f64).exp()
}

type Pooled = BTreeMap<RowKey, f64>;

/// ("set/id", a ratio) for the cells of one comparison.
type Ratios = Vec<(String, f64)>;

/// (set, binary) -> (engine, geometric mean per pattern, per schema).
type Summary = BTreeMap<(String, String), Vec<(String, f64, f64)>>;

fn pooled(s: &Session) -> Pooled {
    s.rows.iter().map(|(k, v)| (k.clone(), median(v))).collect()
}

fn get(p: &Pooled, set: &str, id: &str, engine: &str, mode: &str, bin: &str) -> Option<f64> {
    p.get(&(
        set.into(),
        id.into(),
        engine.into(),
        mode.into(),
        bin.into(),
    ))
    .copied()
}

/// "set/id" -> r: `engine` over the set's yardstick, both on `bin`.
type Cells = BTreeMap<String, f64>;

fn cells(p: &Pooled, engine: &str, bin: &str, mode: &str) -> Cells {
    let mut out = Cells::new();
    for ((set, id, e, m, b), t) in p {
        if e != engine || b != bin || m != mode {
            continue;
        }
        if let Some(y) = get(p, set, id, yardstick(set), mode, bin) {
            out.insert(format!("{set}/{id}"), t / y);
        }
    }
    out
}

/// es-regex's time over `engine`'s on every cell of `set` where both have
/// a row, both on `bin`: ("set/id", ratio).
fn against(p: &Pooled, set: &str, engine: &str, bin: &str, mode: &str) -> Vec<(String, f64)> {
    let mut v = Vec::new();
    for ((st, id, e, m, b), t) in p {
        if st != set || e != "es" || m != mode || b != bin {
            continue;
        }
        if let Some(u) = get(p, st, id, engine, mode, bin) {
            v.push((format!("{st}/{id}"), t / u));
        }
    }
    v
}

fn sets_of(p: &Pooled) -> Vec<String> {
    let mut seen: Vec<String> = Vec::new();
    for set in ["tuning", "heldout", "lookaround"] {
        if p.keys().any(|k| k.0 == set) {
            seen.push(set.into());
        }
    }
    seen
}

fn engines_of(p: &Pooled, mode: &str) -> Vec<&'static str> {
    let present: BTreeSet<&str> = p
        .keys()
        .filter(|k| k.3 == mode)
        .map(|k| k.2.as_str())
        .collect();
    ORDER
        .iter()
        .copied()
        .filter(|e| present.contains(e))
        .collect()
}

/// A ratio to three places, `-` for none (an empty set of cells).
fn f3(x: f64) -> String {
    if x.is_nan() {
        "-".into()
    } else {
        format!("{x:.3}")
    }
}

fn fmt_ns(ns: f64) -> String {
    if ns >= 1e6 {
        format!("{:.2} ms", ns / 1e6)
    } else if ns >= 1e3 {
        format!("{:.2} us", ns / 1e3)
    } else {
        format!("{ns:.2} ns")
    }
}

// ------------------------------------------------------- the workload --

fn fnv64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// What the workload file says of a pattern.
struct Facts {
    schemas: Vec<String>,
    /// Its longest string, in bytes.
    maxlen: usize,
    /// Its text, as the file quotes it.
    text: String,
}

struct Work {
    path: String,
    hash: String,
    /// "set/id" -> its facts.
    facts: BTreeMap<String, Facts>,
}

fn read_workload(path: &str) -> Result<Work, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut facts = BTreeMap::new();
    let mut set = "";
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("set ") {
            set = name;
            continue;
        }
        let Some(rest) = line.strip_prefix("pattern ") else {
            continue;
        };
        let q = rest.find('"').unwrap_or(rest.len());
        let f: Vec<&str> = rest[..q].split_whitespace().collect();
        let field = |k: &str| f.iter().find_map(|x| x.strip_prefix(k)?.strip_prefix('='));
        let (Some(schemas), Some(maxlen)) = (field("schemas"), field("maxlen")) else {
            return Err(format!(
                "{path}: a pattern without schemas= and maxlen=: a workload written before them (tools/bench.sh workload)"
            ));
        };
        facts.insert(
            format!("{set}/{}", f.first().unwrap_or(&"")),
            Facts {
                schemas: schemas
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect(),
                maxlen: maxlen
                    .parse()
                    .map_err(|_| format!("{path}: maxlen={maxlen}"))?,
                text: rest[q..].to_string(),
            },
        );
    }
    Ok(Work {
        path: path.into(),
        hash: format!("{:016x}", fnv64(text.as_bytes())),
        facts,
    })
}

/// Dies unless every process of the session timed this workload.
fn same_workload(dir: &str, s: &Session, w: &Work) {
    if s.workloads.is_empty() {
        die(&format!("{dir}: no process header names its workload"));
    }
    if s.workloads.len() != 1 || !s.workloads.contains(&w.hash) {
        die(&format!(
            "{dir} timed workload {}, but {} is {}: name the one it timed with --workload",
            s.workloads.iter().cloned().collect::<Vec<_>>().join(", "),
            w.path,
            w.hash
        ));
    }
}

/// Each source schema's ratios (a cell in several schemas is in each).
fn by_schema<'a>(v: &'a [(String, f64)], w: &'a Work) -> BTreeMap<&'a str, Vec<f64>> {
    let mut by: BTreeMap<&str, Vec<f64>> = BTreeMap::new();
    for (k, r) in v {
        match w.facts.get(k) {
            Some(f) if !f.schemas.is_empty() => {
                for s in &f.schemas {
                    by.entry(s.as_str()).or_default().push(*r);
                }
            }
            _ => by.entry("?").or_default().push(*r),
        }
    }
    by
}

/// The per-schema weighting: the geometric mean of the schemas' geometric
/// means, and how many schemas.
fn per_schema(v: &[(String, f64)], w: &Work) -> (f64, usize) {
    let by = by_schema(v, w);
    let means: Vec<f64> = by.values().map(|x| geo(x)).collect();
    (geo(&means), means.len())
}

// ----------------------------------------------------------- the noise --

/// (engine, "set/id") -> the A/A spread, in percent, of es-regex's time
/// over that engine's.
type Noise = BTreeMap<(String, String), f64>;

fn read_noise(dir: &str) -> Noise {
    let path = format!("{dir}/aa-ratios.txt");
    let text = fs::read_to_string(&path).unwrap_or_else(|e| die(&format!("{path}: {e}")));
    text.lines()
        .filter(|l| !l.starts_with('#'))
        .filter_map(|l| {
            let mut it = l.split_whitespace();
            let (e, k) = (it.next()?, it.next()?);
            Some(((e.to_string(), k.to_string()), it.next()?.parse().ok()?))
        })
        .collect()
}

/// The cells faster than `engine` beyond their noise, within it, slower
/// beyond it, and those without a spread (given [`DEFAULT_NOISE`]).
/// Without a noise file, faster and slower are r < 1 and r > 1.
fn counts(v: &[(String, f64)], engine: &str, noise: Option<&Noise>) -> [usize; 4] {
    let mut c = [0; 4];
    for (k, r) in v {
        let change = 100.0 * (r - 1.0);
        let nz = match noise {
            None => 0.0,
            Some(n) => n
                .get(&(engine.to_string(), k.clone()))
                .copied()
                .unwrap_or_else(|| {
                    c[3] += 1;
                    DEFAULT_NOISE
                }),
        };
        if change < -nz {
            c[0] += 1;
        } else if change > nz {
            c[2] += 1;
        } else {
            c[1] += 1;
        }
    }
    c
}

/// A table row's figures: cells, schemas, the per-schema geometric mean
/// (the scored weighting), the per-pattern one (unscored), the counts, min
/// and max.
fn figures(v: &[(String, f64)], engine: &str, noise: Option<&Noise>, w: &Work) -> String {
    let rs: Vec<f64> = v.iter().map(|x| x.1).collect();
    let [f, within, s, _] = counts(v, engine, noise);
    let (g, n) = per_schema(v, w);
    let min = rs.iter().copied().fold(f64::INFINITY, f64::min);
    let max = rs.iter().copied().fold(0.0, f64::max);
    format!(
        "| {} | {n} | {g:.3} | {:.3} | {f} | {within} | {s} | {min:.3} | {max:.2} |",
        rs.len(),
        geo(&rs)
    )
}

const FIGURES_HEAD: &str = "cells | schemas | geo mean, per schema | per pattern (unscored) | faster | within noise | slower | min | max |";
const FIGURES_RULE: &str = "---:|---:|---:|---:|---:|---:|---:|---:|---:|";

/// A pattern's text for a table: shortened, `|` escaped.
fn short(text: &str, n: usize) -> String {
    let s = match text.char_indices().nth(n) {
        Some((i, _)) => format!("{}...", &text[..i]),
        None => text.to_string(),
    };
    s.replace('|', "\\|")
}

fn schemas_of(w: &Work, k: &str) -> String {
    match w.facts.get(k).map(|f| f.schemas.as_slice()) {
        Some([]) | None => "?".into(),
        Some([one]) => one.clone(),
        Some([first, rest @ ..]) => format!("{first} (+{})", rest.len()),
    }
}

// ------------------------------------------------------------ table --

struct TableOpts {
    noise: Option<String>,
    compile: Option<String>,
    workload: String,
}

fn cmd_table(dir: &str, o: &TableOpts) {
    let mut s = load(dir);
    let w = read_workload(&o.workload).unwrap_or_else(|e| die(&e));
    same_workload(dir, &s, &w);
    let mut compile_runs = 0;
    if let Some(cd) = &o.compile {
        let c = load(cd);
        same_workload(cd, &c, &w);
        compile_runs = c.runs.len();
        for (k, v) in c.rows.into_iter().filter(|(k, _)| k.3 == "compile") {
            s.rows.entry(k).or_default().extend(v);
        }
        for (k, v) in c.info {
            s.info.entry(k).or_insert(v);
        }
    }
    let p = pooled(&s);
    let noise = o.noise.as_deref().map(read_noise);
    let nz = noise.as_ref();
    let match_bins: BTreeSet<&str> = p
        .keys()
        .filter(|k| k.3 == "match")
        .map(|k| k.4.as_str())
        .collect();
    println!(
        "session {dir}: {} runs, binaries {}; workload {}; time per is_match call, the median of the runs' medians",
        s.runs.len(),
        s.binaries.iter().cloned().collect::<Vec<_>>().join(", "),
        w.hash
    );
    if let Some(cd) = &o.compile {
        println!("compilation rows: session {cd}, {compile_runs} runs (per pattern, translation included; unscored)");
    }
    match &o.noise {
        Some(d) => println!(
            "noise: {d}/aa-ratios.txt ({} spreads); faster and slower are beyond a cell's A/A spread for that ratio",
            noise.as_ref().map_or(0, BTreeMap::len)
        ),
        None => println!("noise: none given (--noise <aa-dir>); faster and slower are r < 1 and r > 1"),
    }
    println!(
        "weighting (PLAN.md, Decisions, 2026-11-08): per schema, each source schema's cells' log r averaged first, \
         then every schema once (a pattern in several schemas counts in each); per pattern, every distinct \
         pattern one cell, beside it, unscored\n"
    );
    let rung = |k: &str| {
        let (st, id) = k.split_once('/').unwrap_or((k, ""));
        s.info
            .get(&(st.to_string(), id.to_string()))
            .and_then(|m| m.get("rung"))
            .cloned()
            .unwrap_or_else(|| "?".into())
    };
    let n_of = |k: &str| {
        let (st, id) = k.split_once('/').unwrap_or((k, ""));
        s.info
            .get(&(st.to_string(), id.to_string()))
            .and_then(|m| m.get("n"))
            .cloned()
            .unwrap_or_else(|| "?".into())
    };
    let engines = engines_of(&p, "match");
    let mut missing_noise = 0;
    let mut summary: Summary = BTreeMap::new();
    for bin in &match_bins {
        for set in sets_of(&p) {
            let yard = yardstick(&set);
            let yv = against(&p, &set, yard, bin, "match");
            if yv.is_empty() {
                continue;
            }
            let time = |k: &str, e: &str| {
                let (st, id) = k.split_once('/').unwrap_or((k, ""));
                get(&p, st, id, e, "match", bin).map_or("-".into(), fmt_ns)
            };
            println!("## {set}, {bin}: r = es-regex's time per call over `{yard}`'s\n");
            println!("| es-regex rung | {FIGURES_HEAD}");
            println!("|---|{FIGURES_RULE}");
            let rungs: BTreeSet<String> = yv.iter().map(|(k, _)| rung(k)).collect();
            for r in rungs.iter().map(String::as_str).chain(["all"]) {
                let v: Vec<(String, f64)> = yv
                    .iter()
                    .filter(|(k, _)| r == "all" || rung(k) == r)
                    .cloned()
                    .collect();
                println!("| {r} {}", figures(&v, yard, nz, &w));
            }
            println!("\nes-regex against every engine timed (es-regex's time over the engine's, the cells both time):\n");
            println!("| engine | {FIGURES_HEAD} es-regex, geo mean time | the engine's |");
            println!("|---|{FIGURES_RULE}---:|---:|");
            let mut sums = Vec::new();
            for e in engines.iter().filter(|e| **e != "es") {
                let v = against(&p, &set, e, bin, "match");
                if v.is_empty() {
                    continue;
                }
                missing_noise += counts(&v, e, nz)[3];
                let abs = |eng: &str| {
                    let t: Vec<f64> = v
                        .iter()
                        .filter_map(|(k, _)| {
                            let (st, id) = k.split_once('/')?;
                            get(&p, st, id, eng, "match", bin)
                        })
                        .collect();
                    geo(&t)
                };
                println!(
                    "| {e} {} {} | {} |",
                    figures(&v, e, nz, &w),
                    fmt_ns(abs("es")),
                    fmt_ns(abs(e))
                );
                let rs: Vec<f64> = v.iter().map(|x| x.1).collect();
                sums.push((e.to_string(), geo(&rs), per_schema(&v, &w).0));
            }
            summary.insert((set.clone(), bin.to_string()), sums);
            // The worst cells.
            let worst = |e: &str, v: &[(String, f64)], n: usize| {
                let mut v = v.to_vec();
                v.sort_by(|a, b| b.1.total_cmp(&a.1));
                println!("\nthe {n} worst cells against `{e}` (largest r):\n");
                println!("| cell | rung | r | es-regex | {e} | strings | longest (bytes) | schemas | pattern |");
                println!("|---|---|---:|---:|---:|---:|---:|---|---|");
                for (k, r) in v.iter().take(n) {
                    let f = w.facts.get(k);
                    println!(
                        "| {k} | {} | {r:.2} | {} | {} | {} | {} | {} | {} |",
                        rung(k),
                        time(k, "es"),
                        time(k, e),
                        n_of(k),
                        f.map_or(0, |f| f.maxlen),
                        schemas_of(&w, k),
                        f.map_or("?".into(), |f| short(&f.text, 60))
                    );
                }
            };
            worst(yard, &yv, 10);
            for e in ["lite", "jsc"] {
                let v = against(&p, &set, e, bin, "match");
                if !v.is_empty() {
                    worst(e, &v, 5);
                }
            }
            // The heaviest schemas.
            let by = by_schema(&yv, &w);
            let mut heavy: Vec<(&str, &Vec<f64>)> = by.iter().map(|(k, v)| (*k, v)).collect();
            heavy.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(b.0)));
            let mut sizes: Vec<f64> = heavy.iter().map(|x| x.1.len() as f64).collect();
            println!(
                "\nsource schemas: {}; cells per schema median {}, max {}; the five with the most cells, r against `{yard}`:\n",
                heavy.len(),
                median(&sizes),
                pct(&mut sizes, 1.0)
            );
            println!("| schema | cells | geo mean r |");
            println!("|---|---:|---:|");
            for (name, v) in heavy.iter().take(5) {
                println!("| {name} | {} | {:.3} |", v.len(), geo(v));
            }
            // The long-string report.
            let is_long = |k: &str| w.facts.get(k).is_some_and(|f| f.maxlen > LONG);
            let (lv, rest): (Ratios, Ratios) = yv.iter().cloned().partition(|(k, _)| is_long(k));
            let lr: Vec<f64> = lv.iter().map(|x| x.1).collect();
            let rr: Vec<f64> = rest.iter().map(|x| x.1).collect();
            println!(
                "\nlong strings (reported apart, kept in every figure above): {} of {} cells have a string over {LONG} bytes; \
                 r against `{yard}`: geo mean {} per schema ({} per pattern, unscored); the other cells {} ({})",
                lv.len(),
                yv.len(),
                f3(per_schema(&lv, &w).0),
                f3(geo(&lr)),
                f3(per_schema(&rest, &w).0),
                f3(geo(&rr))
            );
            if !lv.is_empty() {
                let col = |e: &str, k: &str| {
                    let (st, id) = k.split_once('/').unwrap_or((k, ""));
                    match (
                        get(&p, st, id, "es", "match", bin),
                        get(&p, st, id, e, "match", bin),
                    ) {
                        (Some(a), Some(b)) => format!("{:.2}", a / b),
                        _ => "-".into(),
                    }
                };
                println!();
                println!("| cell | rung | strings | longest (bytes) | es-regex | r vs {yard} | r vs lite | r vs jsc | schemas |");
                println!("|---|---|---:|---:|---:|---:|---:|---:|---|");
                let mut lv = lv.clone();
                lv.sort_by(|a, b| b.1.total_cmp(&a.1));
                for (k, r) in &lv {
                    println!(
                        "| {k} | {} | {} | {} | {} | {r:.2} | {} | {} | {} |",
                        rung(k),
                        n_of(k),
                        w.facts.get(k).map_or(0, |f| f.maxlen),
                        time(k, "es"),
                        col("lite", k),
                        col("jsc", k),
                        schemas_of(&w, k)
                    );
                }
            }
            // Compilation.
            let ce = engines_of(&p, "compile");
            if ce.contains(&"es") {
                println!("\ncompilation (unscored; per pattern, translation included):\n");
                println!(
                    "| engine | cells | geo mean compile time | es-regex over it, per schema | per pattern | min | max |"
                );
                println!("|---|---:|---:|---:|---:|---:|---:|");
                for e in &ce {
                    let t: Vec<f64> = p
                        .iter()
                        .filter(|(k, _)| k.0 == set && k.2 == *e && k.3 == "compile" && k.4 == *bin)
                        .map(|(_, t)| *t)
                        .collect();
                    if t.is_empty() {
                        continue;
                    }
                    let v = against(&p, &set, e, bin, "compile");
                    let rs: Vec<f64> = v.iter().map(|x| x.1).collect();
                    let min = rs.iter().copied().fold(f64::INFINITY, f64::min);
                    let max = rs.iter().copied().fold(0.0, f64::max);
                    println!(
                        "| {e} | {} | {} | {:.3} | {:.3} | {min:.3} | {max:.2} |",
                        t.len(),
                        fmt_ns(geo(&t)),
                        per_schema(&v, &w).0,
                        geo(&rs)
                    );
                }
                let mut es: Vec<(String, f64)> = p
                    .iter()
                    .filter(|(k, _)| k.0 == set && k.2 == "es" && k.3 == "compile" && k.4 == *bin)
                    .map(|(k, t)| (format!("{}/{}", k.0, k.1), *t))
                    .collect();
                es.sort_by(|a, b| b.1.total_cmp(&a.1));
                let mut t: Vec<f64> = es.iter().map(|x| x.1).collect();
                println!(
                    "\nes-regex's compile time: median {}, p90 {}, max {}; the slowest:",
                    fmt_ns(median(&t)),
                    fmt_ns(pct(&mut t, 0.9)),
                    fmt_ns(pct(&mut t, 1.0))
                );
                for (k, t) in es.iter().take(5) {
                    let (st, id) = k.split_once('/').unwrap_or((k, ""));
                    let ycomp = get(&p, st, id, yard, "compile", bin).map_or("-".into(), fmt_ns);
                    println!(
                        "  {k} {} ({yard} {ycomp}), rung {}: {}",
                        fmt_ns(*t),
                        rung(k),
                        w.facts.get(k).map_or("?".into(), |f| short(&f.text, 60))
                    );
                }
            }
            println!();
        }
        stability(&s, bin);
    }
    if missing_noise > 0 {
        println!(
            "# {missing_noise} (cell, engine) ratios had no A/A spread and were given {DEFAULT_NOISE}%\n"
        );
    }
    println!(
        "## Summary: geometric mean r, es-regex over each engine (per schema, the scored weighting; per pattern beside it, unscored)\n"
    );
    println!("| set | binary | engine | per schema | per pattern (unscored) |");
    println!("|---|---|---|---:|---:|");
    for ((set, bin), v) in &summary {
        for (e, g, gs) in v {
            println!("| {set} | {bin} | {e} | {gs:.3} | {g:.3} |");
        }
    }
    let mut per: BTreeMap<(String, String), usize> = BTreeMap::new();
    for (set, _, engine, _) in s.skips.keys() {
        *per.entry((set.clone(), engine.clone())).or_default() += 1;
    }
    if !per.is_empty() {
        println!(
            "\nnot timed (skip lines, summed over the session's files; `check` gives the reasons):"
        );
        for ((set, engine), n) in per {
            println!("  {set} {engine}: {n}");
        }
    }
}

/// The rows of `bin` whose runs disagree: their medians spread by more
/// than [`UNSTABLE`], or a run's samples bimodal (at least 3 within 5% of
/// its best and at least 3 over 1.5 times it, by the `dist` line).
fn stability(s: &Session, bin: &str) {
    let mut by: BTreeMap<(String, String), [usize; 3]> = BTreeMap::new();
    let mut worst: Vec<(f64, &RowKey, &Vec<f64>)> = Vec::new();
    let mut bimodal: Vec<(&RowKey, &Vec<String>)> = Vec::new();
    for (k, v) in &s.rows {
        if k.3 != "match" || k.4 != bin {
            continue;
        }
        let e = by.entry((k.2.clone(), k.0.clone())).or_default();
        e[0] += 1;
        if v.len() >= 2 {
            let lo = v.iter().copied().fold(f64::INFINITY, f64::min);
            let hi = v.iter().copied().fold(0.0, f64::max);
            let spread = 100.0 * (hi / lo - 1.0);
            if spread > UNSTABLE {
                e[1] += 1;
                worst.push((spread, k, v));
            }
        }
        if let Some(ds) = s.dists.get(k) {
            let bi = ds.iter().any(|d| {
                let c: Vec<u32> = d.split('/').filter_map(|x| x.parse().ok()).collect();
                c.len() == 6 && c[0] + c[1] >= 3 && c[5] >= 3
            });
            if bi {
                e[2] += 1;
                bimodal.push((k, ds));
            }
        }
    }
    println!("### Stability, {bin}: rows whose runs' medians spread over {UNSTABLE}%, and rows with a bimodal run\n");
    println!("| engine | set | rows | runs spread over {UNSTABLE}% | bimodal |");
    println!("|---|---|---:|---:|---:|");
    for ((e, set), c) in &by {
        println!("| {e} | {set} | {} | {} | {} |", c[0], c[1], c[2]);
    }
    worst.sort_by(|a, b| b.0.total_cmp(&a.0));
    if !worst.is_empty() {
        println!("\nthe most unstable rows (each run's median, ns per call):");
        for (spread, k, v) in worst.iter().take(10) {
            let runs: Vec<String> = v.iter().map(|x| format!("{x:.2}")).collect();
            println!("  {}/{} {} {spread:.1}%: {}", k.0, k.1, k.2, runs.join(" "));
        }
    }
    if !bimodal.is_empty() {
        println!("\nrows with a bimodal run (dist per run):");
        for (k, ds) in bimodal.iter().take(10) {
            println!("  {}/{} {}: {}", k.0, k.1, k.2, ds.join(" "));
        }
    }
    println!();
}

// --------------------------------------------------- cells, aa, score --

fn cmd_cells(dir: &str, bin: &str) {
    let p = pooled(&load(dir));
    for (k, r) in cells(&p, "es", bin, "match") {
        println!("{k} {r:.5}");
    }
}

fn side(x: &str) -> (String, String) {
    match x.split_once(':') {
        Some((e, b)) => (e.to_string(), b.to_string()),
        None => usage(),
    }
}

fn cmd_aa(dir: &str, a: &str, b: &str) {
    let s = load(dir);
    let p = pooled(&s);
    let ((ea, ba), (eb, bb)) = (side(a), side(b));
    println!(
        "A/A session {dir}: {} runs; {eb} on {bb} against {ea} on {ba}\n",
        s.runs.len()
    );
    // Every engine's rows, where both binaries have them (a process A/A).
    if ba != bb {
        let mut by: BTreeMap<(String, String), Vec<f64>> = BTreeMap::new();
        for ((set, id, e, m, bin), t) in &p {
            if *bin != ba || m != "match" {
                continue;
            }
            if let Some(u) = get(&p, set, id, e, m, &bb) {
                by.entry((e.clone(), set.clone()))
                    .or_default()
                    .push(100.0 * (u / t - 1.0));
            }
        }
        println!("| engine | set | rows | median abs change | p90 | max |");
        println!("|---|---|---:|---:|---:|---:|");
        for ((e, set), v) in &by {
            let mut v: Vec<f64> = v.iter().map(|x| x.abs()).collect();
            let (m, p90, max) = (median(&v), pct(&mut v, 0.9), pct(&mut v, 1.0));
            println!(
                "| {e} | {set} | {} | {m:.2}% | {p90:.2}% | {max:.2}% |",
                v.len()
            );
        }
        println!();
    }
    let (ca, cb) = (cells(&p, &ea, &ba, "match"), cells(&p, &eb, &bb, "match"));
    let spread: Cells = ca
        .iter()
        .filter_map(|(k, ra)| Some((k.clone(), 100.0 * (cb.get(k)? / ra - 1.0))))
        .collect();
    for set in sets_of(&p) {
        let mut v: Vec<f64> = spread
            .iter()
            .filter(|(k, _)| k.split('/').next() == Some(set.as_str()))
            .map(|(_, x)| x.abs())
            .collect();
        if v.is_empty() {
            continue;
        }
        let within = |l: f64| v.iter().filter(|x| **x <= l).count();
        let (w1, w2, w3) = (within(1.0), within(2.0), within(3.0));
        println!(
            "cells' ratio r, {set}: {} cells, |change| median {:.2}%, p90 {:.2}%, max {:.2}%; within 1%: {w1}, 2%: {w2}, 3%: {w3}",
            v.len(),
            median(&v),
            pct(&mut v, 0.9),
            pct(&mut v, 1.0)
        );
    }
    let mut worst: Vec<(&String, &f64)> = spread.iter().collect();
    worst.sort_by(|x, y| y.1.abs().total_cmp(&x.1.abs()));
    println!("\nlargest A/A changes of a cell's ratio:");
    for (k, x) in worst.iter().take(12) {
        println!("  {k:<40} {x:+.2}%");
    }
    let out = format!("{dir}/aa-cells.txt");
    let text: String = spread
        .iter()
        .map(|(k, x)| format!("{k} {:.3}\n", x.abs()))
        .collect();
    fs::write(&out, text).unwrap_or_else(|e| die(&format!("{out}: {e}")));
    println!("\nper-cell A/A spread (%, absolute) written to {out}");
    // The measured side's ratio to every other engine, cell by cell: the
    // noise of `table`'s comparisons with each column.
    println!(
        "\nthe spread of {ea}'s ratio to every other engine (|change| of a cell's ratio, %):\n"
    );
    println!("| over | set | cells | median | p90 | max | within 1% | within 3% |");
    println!("|---|---|---:|---:|---:|---:|---:|---:|");
    let mut text = format!("# {ea} on {ba} against {eb} on {bb}: engine set/id spread (%)\n");
    for e in engines_of(&p, "match") {
        if e == ea || e == eb {
            continue;
        }
        for set in sets_of(&p) {
            let mut v = Vec::new();
            for ((st, id, en, m, bin), ta) in &p {
                if *st != set || *en != ea || m != "match" || *bin != ba {
                    continue;
                }
                let (Some(ua), Some(tb), Some(ub)) = (
                    get(&p, st, id, e, m, &ba),
                    get(&p, st, id, &eb, m, &bb),
                    get(&p, st, id, e, m, &bb),
                ) else {
                    continue;
                };
                let x = (100.0 * ((tb / ub) / (ta / ua) - 1.0)).abs();
                text.push_str(&format!("{e} {st}/{id} {x:.3}\n"));
                v.push(x);
            }
            if v.is_empty() {
                continue;
            }
            let w1 = v.iter().filter(|x| **x <= 1.0).count();
            let w3 = v.iter().filter(|x| **x <= 3.0).count();
            println!(
                "| {e} | {set} | {} | {:.2}% | {:.2}% | {:.2}% | {w1} | {w3} |",
                v.len(),
                median(&v),
                pct(&mut v, 0.9),
                pct(&mut v, 1.0)
            );
        }
    }
    let out = format!("{dir}/aa-ratios.txt");
    fs::write(&out, text).unwrap_or_else(|e| die(&format!("{out}: {e}")));
    println!("\nper-cell spreads of every ratio written to {out} (`table --noise {dir}`)");
}

fn read_cells(path: &str) -> Cells {
    let text = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("{path}: {e}")));
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .filter_map(|l| {
            let (k, v) = l.split_once(' ')?;
            Some((k.to_string(), v.trim().parse().ok()?))
        })
        .collect()
}

/// One cell's move from `before` to `after`: its change in percent (+ is
/// slower), and its contribution, log r before minus after, zero within
/// its A/A spread.
struct Move {
    key: String,
    change: f64,
    noise: f64,
    rb: f64,
    ra: f64,
    d: f64,
}

/// The moves of the cells of `set` (by their "set/" prefix), and how many
/// had no A/A spread (given [`DEFAULT_NOISE`]).
fn moves(b: &Cells, a: &Cells, n: &Cells, set: &str) -> (Vec<Move>, usize) {
    let prefix = format!("{set}/");
    let (mut out, mut missing) = (Vec::new(), 0);
    for (k, rb) in b.iter().filter(|(k, _)| k.starts_with(&prefix)) {
        let Some(&ra) = a.get(k) else {
            println!("missing after: {k}");
            continue;
        };
        let change = 100.0 * (ra / rb - 1.0);
        let noise = n.get(k).copied().unwrap_or_else(|| {
            missing += 1;
            DEFAULT_NOISE
        });
        let d = if change.abs() <= noise {
            0.0
        } else {
            rb.ln() - ra.ln()
        };
        out.push(Move {
            key: k.clone(),
            change,
            noise,
            rb: *rb,
            ra,
            d,
        });
    }
    (out, missing)
}

/// Each source schema's mean contribution and its cells (a cell in several
/// schemas counts in each); dies if a cell has no source schema in the
/// workload, since the scored weighting needs every one.
fn schema_means(m: &[Move], w: &Work) -> BTreeMap<String, (f64, usize)> {
    let mut by: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    for x in m {
        match w.facts.get(&x.key) {
            Some(f) if !f.schemas.is_empty() => {
                for s in &f.schemas {
                    by.entry(s.clone()).or_default().push(x.d);
                }
            }
            _ => die(&format!(
                "{}: no source schema in {} (the workload the cells were timed on?)",
                x.key, w.path
            )),
        }
    }
    by.into_iter()
        .map(|(s, v)| (s, (v.iter().sum::<f64>() / v.len() as f64, v.len())))
        .collect()
}

fn cmd_score(before: &str, after: &str, aa: &str, workload: &str) {
    let (b, a, n) = (read_cells(before), read_cells(after), read_cells(aa));
    let w = read_workload(workload).unwrap_or_else(|e| die(&e));
    let (m, missing) = moves(&b, &a, &n, "tuning");
    let mut floor = Vec::new();
    for x in &m {
        if x.change > FLOOR + x.noise {
            floor.push(x.key.clone());
        }
        if x.d != 0.0 {
            println!(
                "{:<40} {:+6.1}%  r {:.3} -> {:.3}  score {:+.4}  {}",
                x.key,
                -x.change,
                x.rb,
                x.ra,
                x.d,
                schemas_of(&w, &x.key)
            );
        }
    }
    if missing > 0 {
        println!("# {missing} cells had no A/A spread and were given {DEFAULT_NOISE}%");
    }
    let quiet = m.iter().filter(|x| x.d == 0.0).count();
    println!("within noise (zero): {quiet} of {} cells", m.len());
    let means = schema_means(&m, &w);
    let mut moved: Vec<(&String, &(f64, usize))> =
        means.iter().filter(|(_, v)| v.0 != 0.0).collect();
    moved.sort_by(|(_, (x, _)), (_, (y, _))| y.abs().total_cmp(&x.abs()));
    if !moved.is_empty() {
        println!("\nthe source schemas that moved (mean contribution, cells):");
        for (s, (d, c)) in moved {
            println!("  {s:<48} {d:+.4}  ({c} cells)");
        }
    }
    let score: f64 = means.values().map(|v| v.0).sum();
    let per_pattern: f64 = m.iter().map(|x| x.d).sum();
    println!(
        "\nSCORE {score:+.4} ({}; per schema over {} source schemas, the scored weighting, PLAN.md Decisions 2026-11-08; schemas from {})",
        if score > 0.0 { "keep" } else { "reject" },
        means.len(),
        w.path
    );
    println!("per pattern {per_pattern:+.4} (unscored; every cell once)");
    if !floor.is_empty() {
        println!("FLOOR BROKEN (needs the maintainer): {}", floor.join(" "));
    }
}

fn cmd_guard(before: &str, after: &str, aa: &str, workload: &str) {
    let (b, a, n) = (read_cells(before), read_cells(after), read_cells(aa));
    let w = read_workload(workload).unwrap_or_else(|e| die(&e));
    let (m, missing) = moves(&b, &a, &n, "heldout");
    if missing > 0 {
        println!("# {missing} cells had no A/A spread and were given {DEFAULT_NOISE}%");
    }
    // The scored guard: each held-out source schema's mean contribution.
    let means = schema_means(&m, &w);
    let limit = -(1.0 + GUARD / 100.0f64).ln();
    let mut losses = Vec::new();
    for (s, (d, c)) in &means {
        let change = 100.0 * ((-d).exp() - 1.0);
        let flag = if *d < limit { "  LOSS" } else { "" };
        if *d != 0.0 {
            println!("{s:<48} {change:+6.1}%  ({c} cells){flag}");
        }
        if *d < limit {
            losses.push(s.clone());
        }
    }
    // Beside it, unscored: the cells that lose on their own.
    let cell_losses: Vec<&Move> = m.iter().filter(|x| x.change > x.noise.max(GUARD)).collect();
    if !cell_losses.is_empty() {
        println!(
            "\ncells losing more than {GUARD}% and their spread on their own (unscored, beside the guard):"
        );
        for x in &cell_losses {
            println!(
                "  {:<40} {:+6.1}%  (spread {:.1}%)  {}",
                x.key,
                x.change,
                x.noise,
                schemas_of(&w, &x.key)
            );
        }
    }
    println!(
        "\nper pattern (unscored): {} of {} held-out cells lose more than {GUARD}% and their spread",
        cell_losses.len(),
        m.len()
    );
    if losses.is_empty() {
        println!(
            "GUARD clean (per schema over {} source schemas, PLAN.md Decisions 2026-11-08)",
            means.len()
        );
    } else {
        println!("GUARD LOSS (per schema): {}", losses.join(" "));
    }
}

fn die(msg: &str) -> ! {
    eprintln!("{msg}");
    exit(1);
}

fn usage() -> ! {
    let doc = include_str!("tables.rs");
    let text: Vec<&str> = doc
        .lines()
        .skip(4)
        .take_while(|l| l.starts_with("//!   "))
        .map(|l| &l[4..])
        .collect();
    eprintln!("usage:\n{}", text.join("\n"));
    exit(2);
}

/// The positional arguments, and the `--name value` options among them
/// (only those named in `allowed`).
fn split(args: &[String], allowed: &[&str]) -> (Vec<String>, BTreeMap<String, String>) {
    let (mut pos, mut opts) = (Vec::new(), BTreeMap::new());
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if let Some(name) = a.strip_prefix("--") {
            if !allowed.contains(&name) {
                usage();
            }
            let v = it.next().unwrap_or_else(|| usage());
            opts.insert(name.to_string(), v.clone());
        } else {
            pos.push(a.clone());
        }
    }
    (pos, opts)
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let allowed: &[&str] = match a.first().map(String::as_str) {
        Some("table") => &["noise", "compile", "workload"],
        Some("score" | "guard") => &["workload"],
        _ => &[],
    };
    let (a, o) = split(&a, allowed);
    let workload = o
        .get("workload")
        .cloned()
        .unwrap_or_else(|| WORKLOAD.into());
    match (a.first().map(String::as_str), a.len()) {
        (Some("table"), 2) => cmd_table(
            &a[1],
            &TableOpts {
                noise: o.get("noise").cloned(),
                compile: o.get("compile").cloned(),
                workload,
            },
        ),
        (Some("cells"), 3) => cmd_cells(&a[1], &a[2]),
        (Some("aa"), 4) => cmd_aa(&a[1], &a[2], &a[3]),
        (Some("score"), 4) => cmd_score(&a[1], &a[2], &a[3], &workload),
        (Some("guard"), 4) => cmd_guard(&a[1], &a[2], &a[3], &workload),
        _ => usage(),
    }
}
