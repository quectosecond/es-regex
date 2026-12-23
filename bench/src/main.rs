//! The es-regex benchmark harness (PLAN.md, "Measurement"; bench/README.md).
//!
//! ```text
//! es-regex-bench workload <json-schema-check-dir> <out>
//!     writes the workload (src/workload.rs) and prints its report
//! es-regex-bench check <workload> <exclusions-out> [--node <node_oracle.mjs>]
//!         [--reference] [--engines a,b,...] [--timeout-s N] [--slow-ms N]
//!     every engine's verdict on every pair against es-regex's, and
//!     es-regex's against V8's (--node) and the reference matcher's
//!     (--reference, in a build with `--cfg es_regex_reference`); writes
//!     the exclusions: each pattern an engine cannot compile, errs on,
//!     disagrees on or is too slow on, with the reason
//! es-regex-bench run <workload> <exclusions> [options]
//!     times is_match, one row per cell (pattern x engine)
//! es-regex-bench compile <workload> <exclusions> [options]
//!     times compilation, one row per cell
//!   options: --engines a,b,...  (default es,regex,lite,jsc,fancy,regress,perex;
//!                                es2 is es-regex again, the in-process A/A)
//!            --sets s,...       (default tuning,heldout,lookaround)
//!            --limit N          (the first N patterns of each set: a smoke run)
//!            --samples N --warmup N --target-us N   (default 15, 2, 1000)
//! ```
//!
//! `run` and `compile` time only what `check` left in: a pattern es-regex
//! refuses, or on which it disagrees with V8 or the reference matcher, is
//! timed on no engine; a pattern another engine cannot compile, errs on,
//! disagrees on, or is too slow on is left out of that engine's column.
//! Each re-checks every remaining verdict before timing (a guard against a
//! stale exclusions file), and the cells of one pattern are timed
//! interleaved (src/timing.rs).

mod ecma;
mod engines;
mod json;
mod timing;
mod translate;
mod workload;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant};

use workload::{fnv64, Workload};

fn die(msg: &str) -> ! {
    eprintln!("es-regex-bench: {msg}");
    std::process::exit(1);
}

fn usage() -> ! {
    let doc = include_str!("main.rs");
    let text: Vec<&str> = doc
        .lines()
        .skip_while(|l| !l.starts_with("//! ```text"))
        .skip(1)
        .take_while(|l| !l.starts_with("//! ```"))
        .map(|l| l.strip_prefix("//! ").unwrap_or(""))
        .collect();
    eprintln!("usage:\n{}", text.join("\n"));
    std::process::exit(2);
}

/// The options after a command's positional arguments.
struct Opts {
    engines: Vec<&'static str>,
    sets: Vec<String>,
    limit: Option<usize>,
    knobs: timing::Knobs,
    node: Option<String>,
    reference: bool,
    timeout: Duration,
    slow_ns: u128,
}

fn opts(args: &[String]) -> Opts {
    let mut o = Opts {
        engines: engines::DEFAULT.to_vec(),
        sets: workload::SETS.iter().map(|s| s.to_string()).collect(),
        limit: None,
        knobs: timing::Knobs::default(),
        node: None,
        reference: false,
        timeout: Duration::from_secs(20),
        slow_ns: 50_000_000,
    };
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || it.next().cloned().unwrap_or_else(|| usage());
        let num = |v: String| v.parse::<u64>().unwrap_or_else(|_| usage());
        match a.as_str() {
            "--engines" => {
                o.engines = val()
                    .split(',')
                    .map(|e| {
                        *engines::ALL
                            .iter()
                            .find(|x| **x == e)
                            .unwrap_or_else(|| die(&format!("no engine {e}")))
                    })
                    .collect();
                if o.engines.first() != Some(&"es") {
                    die("the engine list starts with es");
                }
            }
            "--sets" => o.sets = val().split(',').map(String::from).collect(),
            "--limit" => o.limit = Some(num(val()) as usize),
            "--samples" => o.knobs.samples = num(val()) as usize,
            "--warmup" => o.knobs.warmup = num(val()) as usize,
            "--target-us" => o.knobs.target_ns = u128::from(num(val())) * 1000,
            "--node" => o.node = Some(val()),
            "--reference" => o.reference = true,
            "--timeout-s" => o.timeout = Duration::from_secs(num(val())),
            "--slow-ms" => o.slow_ns = u128::from(num(val())) * 1_000_000,
            _ => usage(),
        }
    }
    o
}

fn load(path: &str) -> Workload {
    workload::load(Path::new(path)).unwrap_or_else(|e| die(&e))
}

// ------------------------------------------------------------- exclusions --

/// (set, id) -> engine (`all` for every engine) -> reason.
type Exclusions = BTreeMap<(String, String), BTreeMap<String, String>>;

fn read_exclusions(path: &str, w: &Workload) -> (Exclusions, String) {
    let text = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("{path}: {e}")));
    let mut x = Exclusions::new();
    let mut for_workload = None;
    for line in text.lines() {
        if let Some(h) = line.strip_prefix("# workload ") {
            for_workload = Some(h.trim().to_string());
        }
        let Some(rest) = line.strip_prefix("exclude ") else {
            continue;
        };
        let f: Vec<&str> = rest.splitn(4, ' ').collect();
        if f.len() == 4 {
            x.entry((f[0].into(), f[1].into()))
                .or_default()
                .insert(f[2].into(), f[3].into());
        }
    }
    if for_workload.as_deref() != Some(w.hash.as_str()) {
        die(&format!(
            "{path} was written for workload {}, not {}: run `check` again",
            for_workload.unwrap_or_default(),
            w.hash
        ));
    }
    (x, format!("{:016x}", fnv64(text.as_bytes())))
}

// ------------------------------------------------------------------ check --

/// An engine's verdicts on a pattern's strings, from a worker thread (so a
/// backtracking engine that does not return within the timeout can be left
/// behind; the process ends it when it exits), and the nanoseconds of one
/// pass over the strings.
fn verdicts(
    engine: &'static str,
    pattern: &Arc<str>,
    strings: &Arc<Vec<String>>,
    timeout: Duration,
) -> Result<(Vec<bool>, u128), String> {
    let (tx, rx) = mpsc::channel();
    let (p, ss) = (Arc::clone(pattern), Arc::clone(strings));
    let spawned = thread::Builder::new().stack_size(64 << 20).spawn(move || {
        let r = (|| {
            let mut c =
                engines::compile(engine, &p).map_err(|e| format!("does not compile: {e}"))?;
            let t = Instant::now();
            let mut v = Vec::with_capacity(ss.len());
            for (i, s) in ss.iter().enumerate() {
                v.push(c.test(s).map_err(|e| format!("errs on string {i}: {e}"))?);
            }
            Ok((v, t.elapsed().as_nanos()))
        })();
        let _ = tx.send(r);
    });
    if let Err(e) = spawned {
        return Err(format!("no thread: {e}"));
    }
    rx.recv_timeout(timeout).unwrap_or_else(|_| {
        Err(format!(
            "no verdicts within {} s (backtracking; left running)",
            timeout.as_secs()
        ))
    })
}

fn show(s: &str) -> String {
    let q = json::quote(s);
    match q.char_indices().nth(60) {
        Some((i, _)) => format!("{}...\" ({} bytes)", &q[..i], s.len()),
        None => q,
    }
}

/// The first string on which `got` differs from `want`, and how many do.
fn differ(strings: &[String], want: &[bool], got: &[bool]) -> Option<String> {
    let bad: Vec<usize> = (0..want.len()).filter(|&i| want[i] != got[i]).collect();
    let &first = bad.first()?;
    Some(format!(
        "differs on {} of {} strings; first {}: es-regex {}, this engine {}",
        bad.len(),
        want.len(),
        show(&strings[first]),
        want[first],
        got[first]
    ))
}

/// V8's answers through `tools/node_oracle.mjs`: `Some(bool)` a verdict,
/// `None` an error (the message in the second vector).
fn v8(
    oracle: &str,
    queries: &[(&str, &str)],
    timeout: Duration,
) -> Result<Vec<Option<bool>>, String> {
    let mut child = Command::new("node")
        .arg(oracle)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("node: {e}"))?;
    let mut input = String::new();
    for (p, s) in queries {
        let _ = writeln!(
            input,
            "{{\"pattern\":{},\"flags\":\"\",\"subject\":{}}}",
            json::quote(p),
            json::quote(s)
        );
    }
    let mut stdin = child.stdin.take().ok_or("no stdin")?;
    let writer = thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let mut stdout = child.stdout.take().ok_or("no stdout")?;
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut out = String::new();
        let r = stdout.read_to_string(&mut out).map(|_| out);
        let _ = tx.send(r);
    });
    let out = match rx.recv_timeout(timeout) {
        Ok(r) => r.map_err(|e| e.to_string())?,
        Err(_) => {
            let _ = child.kill();
            return Err(format!(
                "node gave no answer within {} s",
                timeout.as_secs()
            ));
        }
    };
    let _ = writer.join();
    let _ = child.wait();
    let answers: Vec<Option<bool>> = out
        .lines()
        .map(|l| match l {
            "{\"match\":true}" => Some(true),
            "{\"match\":false}" => Some(false),
            _ => None,
        })
        .collect();
    if answers.len() != queries.len() {
        return Err(format!(
            "node answered {} of {} queries",
            answers.len(),
            queries.len()
        ));
    }
    Ok(answers)
}

/// The reference matcher's fuel per string, and the longest string it is
/// run on (code points): `src/schemastore.rs`'s, as it is exponential.
#[cfg(es_regex_reference)]
const FUEL: u64 = 2_000_000;
#[cfg(es_regex_reference)]
const REFERENCE_MAX: usize = 200;

/// The reference matcher's answer on a pattern's strings (below).
type RefVerdicts = Result<(Vec<(usize, bool)>, usize, usize), String>;

/// The reference matcher's verdicts where it decides: (index, verdict), and
/// how many it left undecided or did not run (too long).
#[cfg(es_regex_reference)]
fn reference(p: &str, strings: &[String]) -> RefVerdicts {
    let r = es_regex::Reference::new(p, &es_regex::Options::default())
        .map_err(|e| format!("the reference refuses it: {e}"))?;
    let (mut decided, mut undecided, mut long) = (Vec::new(), 0, 0);
    for (i, s) in strings.iter().enumerate() {
        if s.chars().count() > REFERENCE_MAX {
            long += 1;
            continue;
        }
        match r.is_match(s, FUEL) {
            Some(v) => decided.push((i, v)),
            None => undecided += 1,
        }
    }
    Ok((decided, undecided, long))
}

#[cfg(not(es_regex_reference))]
fn reference(_: &str, _: &[String]) -> RefVerdicts {
    die("--reference needs a build with `--cfg es_regex_reference` (tools/bench.sh check)")
}

#[derive(Default)]
struct Tally {
    patterns: usize,
    pairs: usize,
    /// reason class -> patterns
    excluded: BTreeMap<String, usize>,
}

fn class_of(reason: &str) -> String {
    let r = reason.trim_start_matches("does not compile: ");
    let head = if reason.starts_with("does not compile: ") {
        if r.starts_with("lookahead") || r.starts_with("lookbehind") {
            "does not compile: lookaround"
        } else if r.contains("Unicode property") {
            "does not compile: \\p{...}"
        } else {
            "does not compile: other"
        }
    } else if reason.starts_with("differs") {
        "differs from es-regex"
    } else if reason.starts_with("errs") {
        "errs on a string"
    } else if reason.starts_with("too slow") {
        "too slow to time"
    } else if reason.starts_with("no verdicts") {
        "no verdicts in time"
    } else if reason.starts_with("es-regex refuses") {
        "es-regex refuses it"
    } else if reason.starts_with("es-regex differs from V8") {
        "es-regex differs from V8"
    } else if reason.starts_with("es-regex differs from the reference") {
        "es-regex differs from the reference"
    } else {
        "other"
    };
    head.to_string()
}

fn cmd_check(w: &Workload, out_path: &str, o: &Opts) {
    let mut ex: Vec<(String, String, String, String)> = Vec::new();
    let mut tallies: BTreeMap<(String, String), Tally> = BTreeMap::new();
    let mut report = String::new();
    // es-regex's verdicts, for the V8 comparison after the loop.
    let mut es_verdicts: BTreeMap<(String, String), Vec<bool>> = BTreeMap::new();
    let (mut ref_agree, mut ref_differ, mut ref_undecided, mut ref_long) = (0, 0, 0, 0);
    let t0 = Instant::now();
    for set in w.sets.iter().filter(|s| o.sets.contains(&s.name)) {
        for p in set.patterns.iter().take(o.limit.unwrap_or(usize::MAX)) {
            let key = (set.name.clone(), p.id.clone());
            let mut es = match engines::compile("es", &p.text) {
                Ok(c) => c,
                Err(e) => {
                    ex.push((
                        key.0,
                        key.1,
                        "all".into(),
                        format!("es-regex refuses it: {e}"),
                    ));
                    continue;
                }
            };
            let want: Vec<bool> = p
                .strings
                .iter()
                .map(|s| es.test(s).unwrap_or(false))
                .collect();
            if o.reference {
                match reference(&p.text, &p.strings) {
                    Ok((decided, undecided, long)) => {
                        ref_undecided += undecided;
                        ref_long += long;
                        let bad: Vec<usize> = decided
                            .iter()
                            .filter(|&&(i, v)| want[i] != v)
                            .map(|&(i, _)| i)
                            .collect();
                        ref_agree += decided.len() - bad.len();
                        ref_differ += bad.len();
                        if let Some(&i) = bad.first() {
                            ex.push((
                                key.0.clone(),
                                key.1.clone(),
                                "all".into(),
                                format!(
                                    "es-regex differs from the reference matcher on {} strings; first {}: es-regex {}",
                                    bad.len(),
                                    show(&p.strings[i]),
                                    want[i]
                                ),
                            ));
                        }
                    }
                    Err(e) => {
                        let _ = writeln!(report, "reference: {} {}: {e}", set.name, p.id);
                    }
                }
            }
            let text: Arc<str> = Arc::from(p.text.as_str());
            let strings = Arc::new(p.strings.clone());
            for &e in o.engines.iter().filter(|&&e| e != "es") {
                let t = tallies
                    .entry((set.name.clone(), e.to_string()))
                    .or_default();
                t.patterns += 1;
                let reason = match verdicts(e, &text, &strings, o.timeout) {
                    Err(r) => Some(r),
                    Ok((got, ns)) => match differ(&p.strings, &want, &got) {
                        Some(d) => Some(d),
                        None if ns > o.slow_ns && !engines::LINEAR.contains(&e) => Some(format!(
                            "too slow to time: one pass over its {} strings took {:.1} ms (cap {} ms)",
                            p.strings.len(),
                            ns as f64 / 1e6,
                            o.slow_ns / 1_000_000
                        )),
                        None => None,
                    },
                };
                match reason {
                    Some(r) => {
                        *t.excluded.entry(class_of(&r)).or_default() += 1;
                        ex.push((key.0.clone(), key.1.clone(), e.to_string(), r));
                    }
                    None => t.pairs += p.strings.len(),
                }
            }
            es_verdicts.insert(key, want);
        }
    }
    let _ = writeln!(
        report,
        "engines checked in {:.1} s",
        t0.elapsed().as_secs_f64()
    );
    if o.reference {
        let _ = writeln!(
            report,
            "reference matcher (fuel {}, strings of at most {} code points): {} pairs agree with es-regex, {} differ, {} undecided, {} too long to run",
            fuel(),
            reference_max(),
            ref_agree,
            ref_differ,
            ref_undecided,
            ref_long
        );
    }
    if let Some(oracle) = &o.node {
        let mut keys = Vec::new();
        let mut queries: Vec<(&str, &str)> = Vec::new();
        for set in &w.sets {
            for p in &set.patterns {
                let key = (set.name.clone(), p.id.clone());
                if !es_verdicts.contains_key(&key) {
                    continue;
                }
                for (i, s) in p.strings.iter().enumerate() {
                    keys.push((key.clone(), i));
                    queries.push((&p.text, s));
                }
            }
        }
        let t = Instant::now();
        match v8(oracle, &queries, Duration::from_secs(1800)) {
            Ok(answers) => {
                let (mut agree, mut errors) = (0, 0);
                let mut bad: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
                for ((key, i), a) in keys.iter().zip(&answers) {
                    match a {
                        Some(v) if *v == es_verdicts[key][*i] => agree += 1,
                        Some(_) => bad.entry(key.clone()).or_default().push(*i),
                        None => errors += 1,
                    }
                }
                let differ: usize = bad.values().map(Vec::len).sum();
                let _ = writeln!(
                    report,
                    "V8 (node, {:.1} s): {} pairs, {agree} agree with es-regex, {differ} differ (in {} patterns), {errors} errors",
                    t.elapsed().as_secs_f64(),
                    queries.len(),
                    bad.len()
                );
                for ((set, id), idx) in bad {
                    let p = w
                        .sets
                        .iter()
                        .find(|s| s.name == set)
                        .and_then(|s| s.patterns.iter().find(|p| p.id == id));
                    let first = p.map_or(String::new(), |p| show(&p.strings[idx[0]]));
                    let es = es_verdicts[&(set.clone(), id.clone())][idx[0]];
                    ex.push((
                        set,
                        id,
                        "all".into(),
                        format!(
                            "es-regex differs from V8 on {} strings; first {first}: es-regex {es}",
                            idx.len()
                        ),
                    ));
                }
            }
            Err(e) => {
                let _ = writeln!(report, "V8: not compared: {e}");
            }
        }
    }
    // Every exclusion, and the counts.
    let mut text = format!(
        "# Written by `es-regex-bench check`: what `run` and `compile` leave out.\n# workload {}\n",
        w.hash
    );
    ex.sort();
    for (set, id, engine, why) in &ex {
        let _ = writeln!(
            text,
            "exclude {set} {id} {engine} {}",
            engines::one_line(why)
        );
    }
    fs::write(out_path, &text).unwrap_or_else(|e| die(&format!("{out_path}: {e}")));
    println!("# es-regex-bench check, workload {}\n", w.hash);
    let all: BTreeMap<(String, String), &String> = ex
        .iter()
        .filter(|x| x.2 == "all")
        .map(|x| ((x.0.clone(), x.1.clone()), &x.3))
        .collect();
    for set in w.sets.iter().filter(|s| o.sets.contains(&s.name)) {
        let ps: Vec<_> = set
            .patterns
            .iter()
            .take(o.limit.unwrap_or(usize::MAX))
            .collect();
        let pairs: usize = ps.iter().map(|p| p.strings.len()).sum();
        let gone = ps
            .iter()
            .filter(|p| all.contains_key(&(set.name.clone(), p.id.clone())))
            .count();
        println!(
            "## {}: {} patterns, {pairs} pairs; {gone} patterns left out of every column\n",
            set.name,
            ps.len()
        );
        println!("| engine | patterns timed | pairs agreeing | left out, by reason |");
        println!("|---|---:|---:|---|");
        for &e in o.engines.iter().filter(|&&e| e != "es") {
            let Some(t) = tallies.get(&(set.name.clone(), e.to_string())) else {
                continue;
            };
            let out: usize = t.excluded.values().sum();
            let why: Vec<String> = t.excluded.iter().map(|(k, v)| format!("{v} {k}")).collect();
            println!(
                "| {e} | {} | {} | {} |",
                t.patterns - out,
                t.pairs,
                if why.is_empty() {
                    "--".into()
                } else {
                    why.join("; ")
                }
            );
        }
        println!();
    }
    print!("{report}");
    println!("\nevery exclusion ({}), written to {out_path}:", ex.len());
    for (set, id, engine, why) in &ex {
        println!("  {set} {id} {engine}: {}", engines::one_line(why));
    }
}

#[cfg(es_regex_reference)]
fn fuel() -> u64 {
    FUEL
}
#[cfg(not(es_regex_reference))]
fn fuel() -> u64 {
    0
}
#[cfg(es_regex_reference)]
fn reference_max() -> usize {
    REFERENCE_MAX
}
#[cfg(not(es_regex_reference))]
fn reference_max() -> usize {
    0
}

// -------------------------------------------------------- run, compile --

fn cmd_time(w: &Workload, exclusions: &str, o: &Opts, compile: bool) {
    let (x, xhash) = read_exclusions(exclusions, w);
    let t0 = Instant::now();
    println!(
        "# es-regex-bench {} engines={} samples={} warmup={} target_us={} workload={} exclusions={}",
        if compile { "compile" } else { "run" },
        o.engines.join(","),
        o.knobs.samples,
        o.knobs.warmup,
        o.knobs.target_ns / 1000,
        w.hash,
        xhash
    );
    let none = BTreeMap::new();
    for set in w.sets.iter().filter(|s| o.sets.contains(&s.name)) {
        for p in set.patterns.iter().take(o.limit.unwrap_or(usize::MAX)) {
            let gone = x.get(&(set.name.clone(), p.id.clone())).unwrap_or(&none);
            if let Some(why) = gone.get("all") {
                println!("skip {} {} all {why}", set.name, p.id);
                continue;
            }
            let mut es = match engines::compile("es", &p.text) {
                Ok(c) => c,
                Err(e) => {
                    println!(
                        "skip {} {} all es-regex refuses it now: {e}",
                        set.name, p.id
                    );
                    continue;
                }
            };
            let want: Vec<bool> = p
                .strings
                .iter()
                .map(|s| es.test(s).unwrap_or(false))
                .collect();
            let mut es = Some(es);
            let mut names: Vec<&str> = Vec::new();
            let mut cells: Vec<Box<dyn engines::Cell>> = Vec::new();
            for &e in &o.engines {
                if let Some(why) = gone.get(e) {
                    println!("skip {} {} {e} {why}", set.name, p.id);
                    continue;
                }
                let compiled = match es.take() {
                    Some(c) if e == "es" => Ok(c),
                    other => {
                        es = other;
                        engines::compile(e, &p.text)
                    }
                };
                let mut c = match compiled {
                    Ok(c) => c,
                    Err(why) => {
                        println!("skip {} {} {e} does not compile now: {why}", set.name, p.id);
                        continue;
                    }
                };
                // The verdicts again (and a first pass over the strings).
                let got: Vec<Result<bool, String>> = p.strings.iter().map(|s| c.test(s)).collect();
                if let Some(i) = (0..got.len()).find(|&i| got[i].as_ref().ok() != Some(&want[i])) {
                    println!(
                        "skip {} {} {e} differs from es-regex now on string {i}: {:?}",
                        set.name, p.id, got[i]
                    );
                    continue;
                }
                names.push(e);
                cells.push(c);
            }
            let (rung, looks) = engines::es_plan(
                &es_regex::Regex::new(&p.text).unwrap_or_else(|_| die("es-regex compiled it")),
            );
            let bytes: usize = p.strings.iter().map(String::len).sum();
            println!(
                "info {} {} n={} bytes={bytes} rung={rung} looks={looks} sites={} matches={}",
                set.name,
                p.id,
                p.strings.len(),
                p.sites,
                want.iter().filter(|&&v| v).count()
            );
            let n = p.strings.len();
            let stats = if compile {
                timing::interleaved(
                    o.knobs,
                    names.len(),
                    |_| 1,
                    |e, reps| engines::compile_sample(names[e], &p.text, reps).0,
                )
            } else {
                timing::interleaved(
                    o.knobs,
                    cells.len(),
                    |_| n,
                    |e, reps| cells[e].sample(reps, &p.strings).0,
                )
            };
            for (e, st) in names.iter().zip(&stats) {
                let (line, dist) = st.summary();
                println!(
                    "row {} {} {e} {} {line} dist={dist}",
                    set.name,
                    p.id,
                    if compile { "compile" } else { "match" }
                );
            }
            let _ = std::io::stdout().flush();
        }
    }
    println!("# done in {:.1} s", t0.elapsed().as_secs_f64());
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // A large stack, as json-schema-check's harness runs: the JSON reader
    // and the reference matcher recurse.
    let child = thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || match args.first().map(String::as_str) {
            Some("workload") if args.len() == 3 => {
                match workload::generate(Path::new(&args[1]), Path::new(&args[2])) {
                    Ok(report) => print!("{report}"),
                    Err(e) => die(&e),
                }
            }
            Some("check") if args.len() >= 3 => {
                let w = load(&args[1]);
                cmd_check(&w, &args[2], &opts(&args[3..]));
            }
            Some(cmd @ ("run" | "compile")) if args.len() >= 3 => {
                let w = load(&args[1]);
                cmd_time(&w, &args[2], &opts(&args[3..]), cmd == "compile");
            }
            _ => usage(),
        })
        .unwrap_or_else(|e| die(&format!("no thread: {e}")));
    if child.join().is_err() {
        std::process::exit(1);
    }
    // Leaves any worker the check abandoned behind.
    std::process::exit(0);
}
