//! The workload (bench/README.md, "The workload"): pairs of a pattern and a
//! string, written once from data on disk to a local file (never committed:
//! other people's content), then read by every command.
//!
//! Three sets, each read as json-schema-check's census and harness read
//! them:
//! - `tuning`: json-schema-check's tuning set (its `bench/sets/tuning.txt`,
//!   which names the schema, resource and instance files under its
//!   `data/bench/`; the keyword and error cases come from `jsonschema`'s
//!   `keywords.json` and `errors.json`, the generated ones are rebuilt here
//!   as its `bench/src/cases.rs` builds them).
//! - `heldout`: its held-out set (`bench/sets/heldout.txt`), the same way.
//!   Measured beside the tuning set, never used to choose anything.
//! - `lookaround`: SchemaStore's lookaround patterns, from every schema of
//!   its `src/schemas/json/` (the census's 44), with the strings of the
//!   test instances of the schemas that use each (`src/test/<schema>/` and
//!   `src/negative_test/<schema>/`, the `.json` files).
//!
//! For each case, every distinct `pattern` of its schema and resources
//! meets every string value of its instances, and every `patternProperties`
//! pattern every object key (both, where a pattern stands in both places).
//! A pattern's strings are those of every case it appears in, every
//! occurrence counted, so a key common in the instances is common in its
//! sample too. A pattern with more than [`PER_PATTERN`] strings keeps a
//! uniform sample of that many, drawn without replacement by a generator
//! seeded from [`SEED`], the set and the pattern (so one pattern's sample
//! does not depend on the others); every sample is shuffled the same way.
//! A pattern with no string is dropped, and counted.
//!
//! Each pattern also records its source schemas (`schemas=`), for the
//! tables' per-schema weighting, and its longest string in bytes
//! (`maxlen=`), for their long-string report; neither changes a pair. A
//! source schema is a case's root schema, its resources counted with it:
//! the schema file's name for a file case (`utcm-monitor.json`), and
//! `keywords.json#<name>`, `errors.json#<name>` or `generated#<name>` for
//! `jsonschema`'s cases; in the lookaround set, the SchemaStore schema.

use crate::json::{self, Json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

/// The seed every sample is drawn from.
pub const SEED: &str = "es-regex benchmark workload, 2026-11-08";
/// The most strings a pattern keeps.
pub const PER_PATTERN: usize = 64;
/// The sets, in the order they are written and timed.
pub const SETS: [&str; 3] = ["tuning", "heldout", "lookaround"];

pub struct Pattern {
    /// The FNV-1a 64 hash of the pattern, in hex: stable across workloads.
    pub id: String,
    pub text: String,
    /// `pattern`, `patternProperties` or `both`.
    pub sites: String,
    /// The cases (schemas, for the lookaround set) it appears in.
    pub cases: usize,
    /// Its strings before sampling.
    pub found: usize,
    /// The source schemas it appears in (the module's comment), sorted.
    pub schemas: Vec<String>,
    pub strings: Vec<String>,
}

pub struct Set {
    pub name: String,
    pub patterns: Vec<Pattern>,
}

pub struct Workload {
    /// The FNV-1a 64 hash of the file, in hex.
    pub hash: String,
    pub sets: Vec<Set>,
}

pub fn fnv64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform in `0..n`, `n > 0`, by rejection.
    fn below(&mut self, n: u64) -> u64 {
        let zone = u64::MAX - u64::MAX % n;
        loop {
            let x = self.next();
            if x < zone {
                return x % n;
            }
        }
    }
}

// --------------------------------------------------------- schema walk --

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Site {
    /// `pattern`: matched against string values.
    Pattern,
    /// A `patternProperties` key: matched against object keys.
    Keys,
}

/// Every pattern of the schema `v`, from schema positions only:
/// `tools/pattern-census`'s walk.
pub fn walk(v: &Json, out: &mut Vec<(String, Site)>) {
    let Json::Obj(m) = v else { return };
    for (k, x) in m {
        match k.as_str() {
            "pattern" => {
                if let Json::Str(s) = x {
                    out.push((s.clone(), Site::Pattern));
                }
            }
            "patternProperties" => {
                if let Json::Obj(pp) = x {
                    for (key, s) in pp {
                        out.push((key.clone(), Site::Keys));
                        walk(s, out);
                    }
                }
            }
            "properties" | "$defs" | "definitions" | "dependentSchemas" | "dependencies" => {
                if let Json::Obj(mm) = x {
                    for (_, s) in mm {
                        walk(s, out);
                    }
                }
            }
            "allOf"
            | "anyOf"
            | "oneOf"
            | "prefixItems"
            | "items"
            | "additionalItems"
            | "not"
            | "if"
            | "then"
            | "else"
            | "additionalProperties"
            | "unevaluatedProperties"
            | "unevaluatedItems"
            | "contains"
            | "propertyNames"
            | "contentSchema" => match x {
                Json::Arr(a) => a.iter().for_each(|s| walk(s, out)),
                _ => walk(x, out),
            },
            _ => {}
        }
    }
}

/// Every string value and every object key of an instance, in document
/// order.
#[derive(Default)]
struct Strings {
    values: Vec<String>,
    keys: Vec<String>,
}

impl Strings {
    fn add(&mut self, v: &Json) {
        match v {
            Json::Str(s) => self.values.push(s.clone()),
            Json::Arr(a) => a.iter().for_each(|x| self.add(x)),
            Json::Obj(m) => {
                for (k, x) in m {
                    self.keys.push(k.clone());
                    self.add(x);
                }
            }
            Json::Other => {}
        }
    }

    fn of(&self, site: Site) -> &[String] {
        match site {
            Site::Pattern => &self.values,
            Site::Keys => &self.keys,
        }
    }
}

/// A set being gathered: its cases' strings, and where each pattern stands.
#[derive(Default)]
struct Gather {
    /// (case id, its source schema, its strings).
    cases: Vec<(String, String, Strings)>,
    /// pattern -> (case index, site), each pair once.
    uses: BTreeMap<String, BTreeSet<(usize, Site)>>,
    notes: Vec<String>,
    files: usize,
    failed: usize,
}

impl Gather {
    /// A case: its id, its source schema's name, its schema and resources,
    /// its instances.
    fn case(&mut self, id: &str, source: &str, schemas: &[&Json], instances: &[&Json]) {
        let mut found = Vec::new();
        for s in schemas {
            walk(s, &mut found);
        }
        let mut st = Strings::default();
        for i in instances {
            st.add(i);
        }
        let c = self.cases.len();
        self.cases.push((id.to_string(), source_name(source), st));
        for (p, site) in found {
            self.uses.entry(p).or_default().insert((c, site));
        }
    }

    fn read(&mut self, path: &Path) -> Option<Json> {
        self.files += 1;
        match json::read(path) {
            Ok(v) => Some(v),
            Err(e) => {
                self.failed += 1;
                self.notes
                    .push(format!("not read: {} ({e})", path.display()));
                None
            }
        }
    }

    /// The set: every pattern with at least one string, sampled.
    fn finish(self, name: &str, out: &mut String) -> Set {
        let mut patterns = Vec::new();
        let mut dropped = 0;
        let mut found_counts = Vec::new();
        let mut ids = BTreeSet::new();
        for (text, uses) in &self.uses {
            let pool: Vec<&String> = uses
                .iter()
                .flat_map(|&(c, site)| self.cases[c].2.of(site))
                .collect();
            if pool.is_empty() {
                dropped += 1;
                continue;
            }
            found_counts.push(pool.len() as u64);
            let mut rng = Rng(fnv64(format!("{SEED}\n{name}\n{text}").as_bytes()));
            // A partial Fisher-Yates shuffle of the indices: the first `k`
            // are a uniform sample without replacement, in random order.
            let mut idx: Vec<u32> = (0..pool.len() as u32).collect();
            let k = pool.len().min(PER_PATTERN);
            for i in 0..k {
                let j = i + rng.below((idx.len() - i) as u64) as usize;
                idx.swap(i, j);
            }
            let strings: Vec<String> = idx[..k].iter().map(|&i| pool[i as usize].clone()).collect();
            let sites: BTreeSet<Site> = uses.iter().map(|&(_, s)| s).collect();
            let sites = match (sites.contains(&Site::Pattern), sites.contains(&Site::Keys)) {
                (true, true) => "both",
                (true, false) => "pattern",
                _ => "patternProperties",
            };
            let cases: BTreeSet<usize> = uses.iter().map(|&(c, _)| c).collect();
            let schemas: BTreeSet<&String> = cases.iter().map(|&c| &self.cases[c].1).collect();
            let id = format!("{:016x}", fnv64(text.as_bytes()));
            assert!(ids.insert(id.clone()), "two patterns hash to {id}");
            patterns.push(Pattern {
                id,
                text: text.clone(),
                sites: sites.to_string(),
                cases: cases.len(),
                found: pool.len(),
                schemas: schemas.into_iter().cloned().collect(),
                strings,
            });
        }
        patterns.sort_by(|a, b| a.id.cmp(&b.id));
        // The report.
        let pairs: usize = patterns.iter().map(|p| p.strings.len()).sum();
        let mut per: Vec<u64> = patterns.iter().map(|p| p.strings.len() as u64).collect();
        let mut lens: Vec<u64> = patterns
            .iter()
            .flat_map(|p| p.strings.iter().map(|s| s.len() as u64))
            .collect();
        let ascii = patterns
            .iter()
            .flat_map(|p| &p.strings)
            .filter(|s| s.is_ascii())
            .count();
        let capped = patterns.iter().filter(|p| p.found > PER_PATTERN).count();
        let sites = |s: &str| patterns.iter().filter(|p| p.sites == s).count();
        let _ = writeln!(out, "## {name}\n");
        let _ = writeln!(
            out,
            "- cases: {}; files read: {}, not read: {}",
            self.cases.len(),
            self.files,
            self.failed
        );
        let _ = writeln!(
            out,
            "- distinct patterns: {} found, {} kept, {} dropped for want of a string",
            self.uses.len(),
            patterns.len(),
            dropped
        );
        let _ = writeln!(
            out,
            "- sites: {} `pattern`, {} `patternProperties`, {} both",
            sites("pattern"),
            sites("patternProperties"),
            sites("both")
        );
        let _ = writeln!(
            out,
            "- strings found per pattern: median {}, p90 {}, max {}; {} patterns over {PER_PATTERN}, sampled",
            pct(&mut found_counts, 50),
            pct(&mut found_counts, 90),
            pct(&mut found_counts, 100),
            capped
        );
        let _ = writeln!(
            out,
            "- pairs: {pairs}; strings per pattern: median {}, p10 {}, p90 {}, max {}",
            pct(&mut per, 50),
            pct(&mut per, 10),
            pct(&mut per, 90),
            pct(&mut per, 100)
        );
        let _ = writeln!(
            out,
            "- string bytes: median {}, p90 {}, p99 {}, max {}; over 256 bytes: {}; ASCII: {} of {}",
            pct(&mut lens, 50),
            pct(&mut lens, 90),
            pct(&mut lens, 99),
            pct(&mut lens, 100),
            lens.iter().filter(|&&l| l > 256).count(),
            ascii,
            lens.len()
        );
        let long = patterns
            .iter()
            .filter(|p| p.strings.iter().any(|s| s.len() > 256))
            .count();
        let _ = writeln!(
            out,
            "- patterns with a string over 256 bytes (the tables' long-string report): {long}"
        );
        let mut per_schema: BTreeMap<&str, u64> = BTreeMap::new();
        for p in &patterns {
            for s in &p.schemas {
                *per_schema.entry(s).or_default() += 1;
            }
        }
        let mut heavy: Vec<(&str, u64)> = per_schema.into_iter().collect();
        heavy.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        let mut counts: Vec<u64> = heavy.iter().map(|x| x.1).collect();
        let top: Vec<String> = heavy
            .iter()
            .take(3)
            .map(|(s, n)| format!("{s} {n}"))
            .collect();
        let _ = writeln!(
            out,
            "- source schemas: {}; patterns per schema: median {}, max {}; the most: {}; patterns in more than one schema: {}",
            heavy.len(),
            pct(&mut counts, 50),
            pct(&mut counts, 100),
            top.join(", "),
            patterns.iter().filter(|p| p.schemas.len() > 1).count()
        );
        for n in &self.notes {
            let _ = writeln!(out, "- {n}");
        }
        let _ = writeln!(out);
        Set {
            name: name.to_string(),
            patterns,
        }
    }
}

/// A source schema's name as the workload file holds it, inside one
/// whitespace-free, comma-separated field: whitespace, commas and quotes
/// become `_` (none of today's names has one).
fn source_name(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_whitespace() || c == ',' || c == '"' {
                '_'
            } else {
                c
            }
        })
        .collect()
}

pub fn pct(v: &mut [u64], p: usize) -> u64 {
    if v.is_empty() {
        return 0;
    }
    v.sort_unstable();
    v[((v.len() - 1) * p) / 100]
}

// ---------------------------------------------------------------- sets --

/// One case of a set list, as json-schema-check's `bench/src/cases.rs`
/// reads it.
struct CaseSpec {
    id: String,
    kind: String,
    args: Vec<String>,
    /// The root schema's path (its first `schema` line).
    root: Option<String>,
    schemas: Vec<String>,
    instances: Vec<String>,
}

fn set_cases(path: &Path) -> Result<Vec<CaseSpec>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out: Vec<CaseSpec> = Vec::new();
    for line in text.lines() {
        let f: Vec<&str> = line.split_whitespace().collect();
        if f.is_empty() || f[0].starts_with('#') {
            continue;
        }
        // A file's path is the rest of its line: a few SchemaStore test
        // instances have spaces in their names.
        let rest = || line.splitn(3, ' ').nth(2).unwrap_or("").to_string();
        match f[0] {
            "case" => out.push(CaseSpec {
                id: f.get(1).unwrap_or(&"?").to_string(),
                kind: f.get(2).unwrap_or(&"?").to_string(),
                args: f[3.min(f.len())..].iter().map(|s| s.to_string()).collect(),
                root: None,
                schemas: Vec::new(),
                instances: Vec::new(),
            }),
            "schema" | "resource" => {
                let c = out.last_mut().ok_or("a schema before its case")?;
                if f[0] == "schema" && c.root.is_none() {
                    c.root = Some(rest());
                }
                c.schemas.push(rest());
            }
            "instance" => out
                .last_mut()
                .ok_or("an instance before its case")?
                .instances
                .push(rest()),
            "draft" => {}
            other => return Err(format!("{}: unknown line {other:?}", path.display())),
        }
    }
    Ok(out)
}

fn named<'a>(docs: &'a Json, name: &str) -> Option<&'a Vec<(String, Json)>> {
    let Json::Arr(a) = docs else { return None };
    a.iter().find_map(|d| match d {
        Json::Obj(m)
            if m.iter()
                .any(|(k, v)| k == "name" && matches!(v, Json::Str(s) if s == name)) =>
        {
            Some(m)
        }
        _ => None,
    })
}

fn member<'a>(m: &'a [(String, Json)], key: &str) -> Option<&'a Json> {
    m.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

/// A json-schema-check set list's cases, gathered.
fn gather_set(setfile: &Path, data: &Path) -> Result<Gather, String> {
    let bench_data = data.join("jsonschema/crates/benchmark/data");
    let keywords =
        json::read(&bench_data.join("keywords.json")).map_err(|e| format!("keywords.json: {e}"))?;
    let errors =
        json::read(&bench_data.join("errors.json")).map_err(|e| format!("errors.json: {e}"))?;
    let mut g = Gather::default();
    // A root schema's file name -> its path, the first to take the name.
    let mut names: BTreeMap<String, String> = BTreeMap::new();
    for c in set_cases(setfile)? {
        match c.kind.as_str() {
            "keyword" => {
                let (name, label) = (&c.args[0], &c.args[1]);
                let kb = named(&keywords, name).ok_or(format!("no keyword case {name}"))?;
                let schema = member(kb, "schema").ok_or("a keyword case without a schema")?;
                let inst: Vec<&Json> = match member(kb, label) {
                    Some(Json::Arr(a)) => a.iter().collect(),
                    _ => Vec::new(),
                };
                g.case(&c.id, &format!("keywords.json#{name}"), &[schema], &inst);
            }
            "error" => {
                let name = &c.args[0];
                let eb = named(&errors, name).ok_or(format!("no error case {name}"))?;
                let schema = member(eb, "schema").ok_or("an error case without a schema")?;
                let inst: Vec<&Json> = member(eb, "instance").into_iter().collect();
                g.case(&c.id, &format!("errors.json#{name}"), &[schema], &inst);
            }
            "generated" => {
                // json-schema-check's bench/src/cases.rs, `generated`: of the
                // two, only `unevaluated_properties` has a pattern (the
                // `patternProperties` key `^meta_`); its instance's keys are
                // `prop0` to `prop49` and `unexpected`.
                let source = format!("generated#{}", c.args[0]);
                if c.args[0] == "unevaluated_properties" {
                    let schema =
                        json::parse(br#"{"patternProperties": {"^meta_": {"type": "string"}}}"#)?;
                    let mut obj: Vec<(String, Json)> = (0..50)
                        .map(|i| (format!("prop{i}"), Json::Str("value".into())))
                        .collect();
                    obj.push(("unexpected".into(), Json::Str("property".into())));
                    let inst = Json::Obj(obj);
                    g.case(&c.id, &source, &[&schema], &[&inst]);
                } else {
                    g.case(&c.id, &source, &[], &[]);
                }
            }
            "file" => {
                let schemas: Vec<Json> = c
                    .schemas
                    .iter()
                    .filter_map(|p| g.read(&data.join(p)))
                    .collect();
                let inst: Vec<Json> = c
                    .instances
                    .iter()
                    .filter_map(|p| g.read(&data.join(p)))
                    .collect();
                let s: Vec<&Json> = schemas.iter().collect();
                let i: Vec<&Json> = inst.iter().collect();
                // The root schema's file name, or its path where another
                // root file of the set has the same name.
                let source = match c.root.as_deref() {
                    None => c.id.clone(),
                    Some(p) => {
                        let name = Path::new(p)
                            .file_name()
                            .and_then(|n| n.to_str())
                            .unwrap_or(p);
                        let owner = names.entry(name.to_string()).or_insert_with(|| p.into());
                        if owner == p {
                            name.to_string()
                        } else {
                            p.to_string()
                        }
                    }
                };
                g.case(&c.id, &source, &s, &i);
            }
            other => return Err(format!("unknown case kind {other}")),
        }
    }
    Ok(g)
}

/// The JSON files under `dir`, sorted, recursively.
fn json_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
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

/// Whether `p` spells a lookaround (a candidate; es-regex decides).
fn spells_lookaround(p: &str) -> bool {
    ["(?=", "(?!", "(?<=", "(?<!"].iter().any(|o| p.contains(o))
}

/// SchemaStore's lookaround patterns, with their schemas' test instances.
fn gather_lookaround(store: &Path) -> Result<Gather, String> {
    let mut by_pattern: BTreeMap<String, BTreeSet<(String, Site)>> = BTreeMap::new();
    let mut schemas = 0;
    for f in json_files(&store.join("schemas/json")) {
        schemas += 1;
        let Ok(v) = json::read(&f) else { continue };
        let mut found = Vec::new();
        walk(&v, &mut found);
        let Some(stem) = f.file_stem().map(|s| s.to_string_lossy().into_owned()) else {
            continue;
        };
        for (p, site) in found.into_iter().filter(|(p, _)| spells_lookaround(p)) {
            by_pattern
                .entry(p)
                .or_default()
                .insert((stem.clone(), site));
        }
    }
    if schemas == 0 {
        return Err(format!(
            "no schemas under {}",
            store.join("schemas/json").display()
        ));
    }
    let mut g = Gather::default();
    let mut refused = 0;
    let mut stems: BTreeMap<String, usize> = BTreeMap::new();
    let mut uses: BTreeMap<String, BTreeSet<(usize, Site)>> = BTreeMap::new();
    for (p, places) in by_pattern {
        match es_regex::Regex::new(&p) {
            Ok(r) if crate::engines::es_plan(&r).1 > 0 => {}
            Ok(_) => continue,
            Err(e) => {
                refused += 1;
                g.notes
                    .push(format!("es-regex refuses {}: {e}", json::quote(&p)));
                continue;
            }
        }
        for (stem, site) in places {
            let c = match stems.get(&stem) {
                Some(&c) => c,
                None => {
                    let mut st = Strings::default();
                    for dir in ["test", "negative_test"] {
                        for f in json_files(&store.join(dir).join(&stem)) {
                            if let Some(v) = g.read(&f) {
                                st.add(&v);
                            }
                        }
                    }
                    g.cases
                        .push((stem.clone(), source_name(&format!("{stem}.json")), st));
                    stems.insert(stem.clone(), g.cases.len() - 1);
                    g.cases.len() - 1
                }
            };
            uses.entry(p.clone()).or_default().insert((c, site));
        }
    }
    g.uses = uses;
    g.notes.push(format!(
        "{} distinct patterns with a lookaround (the census counts 44); {refused} spelled one and were refused",
        g.uses.len()
    ));
    Ok(g)
}

/// `json-schema-check`'s commit, from its `.git` (HEAD and the ref it names),
/// read without running git.
fn jsc_commit(root: &Path) -> String {
    let git = root.join(".git");
    let Ok(head) = fs::read_to_string(git.join("HEAD")) else {
        return "unknown".into();
    };
    let head = head.trim();
    if let Some(r) = head.strip_prefix("ref: ") {
        if let Ok(c) = fs::read_to_string(git.join(r)) {
            return c.trim().to_string();
        }
        if let Ok(packed) = fs::read_to_string(git.join("packed-refs")) {
            for l in packed.lines() {
                if let Some((c, name)) = l.split_once(' ') {
                    if name == r {
                        return c.to_string();
                    }
                }
            }
        }
        return "unknown".into();
    }
    head.to_string()
}

/// Writes the workload from json-schema-check's checkout at `jsc` to `out`,
/// and returns the report.
pub fn generate(jsc: &Path, out: &Path) -> Result<String, String> {
    let data = jsc.join("data/bench");
    let mut report = String::new();
    let mut sets = Vec::new();
    for name in SETS {
        let g = match name {
            "lookaround" => gather_lookaround(&data.join("schemastore/src"))?,
            _ => gather_set(&jsc.join(format!("bench/sets/{name}.txt")), &data)?,
        };
        sets.push(g.finish(name, &mut report));
    }
    let mut text = String::new();
    let _ = writeln!(
        text,
        "# The es-regex benchmark workload (bench/README.md, \"The workload\"),\n\
         # written by `es-regex-bench workload`. Other people's content: never committed.\n\
         # source: json-schema-check {} (bench/sets/tuning.txt, bench/sets/heldout.txt, data/bench/)\n\
         # seed: {SEED}\n\
         # strings per pattern: at most {PER_PATTERN}\n\
         # per pattern: its sites, cases, strings found and kept, longest string (maxlen, bytes)\n\
         # and source schemas (bench/src/workload.rs)",
        jsc_commit(jsc)
    );
    for s in &sets {
        let _ = writeln!(text, "set {}", s.name);
        for p in &s.patterns {
            let _ = writeln!(
                text,
                "pattern {} sites={} cases={} found={} strings={} maxlen={} schemas={} {}",
                p.id,
                p.sites,
                p.cases,
                p.found,
                p.strings.len(),
                p.strings.iter().map(String::len).max().unwrap_or(0),
                p.schemas.join(","),
                json::quote(&p.text)
            );
            for st in &p.strings {
                let _ = writeln!(text, "s {}", json::quote(st));
            }
        }
    }
    fs::write(out, &text).map_err(|e| format!("{}: {e}", out.display()))?;
    let _ = writeln!(
        report,
        "written to {} ({} bytes, workload {:016x})",
        out.display(),
        text.len(),
        fnv64(text.as_bytes())
    );
    Ok(report)
}

/// Reads a workload file.
pub fn load(path: &Path) -> Result<Workload, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let text = String::from_utf8(bytes).map_err(|_| "the workload is not UTF-8".to_string())?;
    let mut sets: Vec<Set> = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let bad = |what: &str| format!("{}:{}: {what}", path.display(), n + 1);
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        if let Some(name) = line.strip_prefix("set ") {
            sets.push(Set {
                name: name.to_string(),
                patterns: Vec::new(),
            });
        } else if let Some(rest) = line.strip_prefix("pattern ") {
            let q = rest.find('"').ok_or_else(|| bad("no pattern text"))?;
            let text = json::unquote(&rest[q..]).map_err(|e| bad(&e))?;
            let f: Vec<&str> = rest[..q].split_whitespace().collect();
            let field = |k: &str| {
                f.iter()
                    .find_map(|x| x.strip_prefix(k)?.strip_prefix('='))
                    .unwrap_or("")
            };
            let set = sets
                .last_mut()
                .ok_or_else(|| bad("a pattern before its set"))?;
            set.patterns.push(Pattern {
                id: f.first().unwrap_or(&"").to_string(),
                text,
                sites: field("sites").to_string(),
                cases: field("cases").parse().unwrap_or(0),
                found: field("found").parse().unwrap_or(0),
                schemas: field("schemas")
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect(),
                strings: Vec::new(),
            });
        } else if let Some(rest) = line.strip_prefix("s ") {
            let s = json::unquote(rest).map_err(|e| bad(&e))?;
            sets.last_mut()
                .and_then(|x| x.patterns.last_mut())
                .ok_or_else(|| bad("a string before its pattern"))?
                .strings
                .push(s);
        } else {
            return Err(bad("unknown line"));
        }
    }
    Ok(Workload {
        hash: format!("{:016x}", fnv64(text.as_bytes())),
        sets,
    })
}
