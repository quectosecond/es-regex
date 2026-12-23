//! Not a fuzz target: writes the starting corpus (`tools/fuzz.sh seed`)
//! from the test suites' patterns, built without instrumentation.
//!
//! `seedgen <repository> <out>` writes `<out>/parse/`, each pattern's text
//! (the `parse` target's input), and `<out>/raw/`, each pattern in the raw
//! form of `src/lib.rs` (its flags `m` and `s`, the text, then a few
//! subjects over the pattern's own characters and the generator's
//! alphabet), the `differential` and `bound` targets' input. The patterns:
//! - `tests/common/gen.rs`'s, every feature (lookarounds and
//!   backreferences included) and L0's shapes, from fixed seeds;
//! - test262's `u`-mode patterns, as `tests/common/test262.rs` harvests
//!   them from `data/test262/` (`tools/fetch_test262.sh`), if present;
//! - the JSON-Schema-Test-Suite's `pattern` and `patternProperties`
//!   patterns, from `data/suite/` (`tools/fetch_suite.sh`), if present.
//!
//! The files are named by a hash of their bytes, so duplicates collapse;
//! `tools/fuzz.sh seed` then keeps those that add coverage (`-merge=1`).

#![allow(dead_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

#[path = "../../../tests/common/gen.rs"]
mod gen;
#[path = "../../../tests/common/json.rs"]
mod json;
#[path = "../../../tests/common/test262.rs"]
mod test262;

use gen::{Features, Rng};
use json::Json;

/// The generated patterns, of every feature and of L0's shapes.
const GENERATED: usize = 600;
const SHAPED: usize = 200;
/// Subjects per pattern.
const SUBJECTS: usize = 3;
/// The longest subject, in code points.
const SUBJECT_LEN: usize = 12;

/// FNV-1a, 64 bits: a file name for a seed.
fn name(bytes: &[u8]) -> String {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01B3);
    }
    format!("{h:016x}")
}

struct Out {
    parse: PathBuf,
    raw: PathBuf,
    rng: Rng,
    written: usize,
}

impl Out {
    /// Writes `pattern` for every target.
    fn seed(&mut self, pattern: &str, multiline: bool, dot_all: bool) {
        // A NUL in the pattern would end it early in the raw form.
        if pattern.contains('\0') {
            return;
        }
        fs::write(self.parse.join(name(pattern.as_bytes())), pattern).unwrap();
        let mut alphabet: Vec<char> = Vec::new();
        for c in pattern.chars() {
            if !"\\^$.*+?()[]{}|/-,=:!<>".contains(c) && c != '\0' && !alphabet.contains(&c) {
                alphabet.push(c);
            }
        }
        alphabet.truncate(8);
        alphabet.extend_from_slice(gen::ALPHABET);
        let mut raw = vec![1 | u8::from(multiline) << 1 | u8::from(dot_all) << 2];
        raw.extend_from_slice(pattern.as_bytes());
        for _ in 0..SUBJECTS {
            raw.push(0);
            let s = gen::subject_from(&mut self.rng, &alphabet, SUBJECT_LEN);
            raw.extend_from_slice(s.as_bytes());
        }
        fs::write(self.raw.join(name(&raw)), &raw).unwrap();
        self.written += 1;
    }
}

/// Every `pattern` string and `patternProperties` key in a schema (as
/// `tests/suite_patterns.rs` reads them).
fn patterns(schema: &Json, out: &mut Vec<String>) {
    let mut stack = vec![schema];
    while let Some(v) = stack.pop() {
        match v {
            Json::Obj(members) => {
                for (k, v) in members {
                    match (k.as_str(), v) {
                        ("pattern", Json::Str(p)) => out.push(p.clone()),
                        ("patternProperties", Json::Obj(m)) => {
                            out.extend(m.iter().map(|(k, _)| k.clone()));
                        }
                        _ => {}
                    }
                    stack.push(v);
                }
            }
            Json::Arr(items) => stack.extend(items),
            Json::Null | Json::Bool(_) | Json::Num | Json::Str(_) => {}
        }
    }
}

fn json_files(dir: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "json") {
                files.push(p);
            }
        }
    }
    files.sort();
    files
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, repo, out] = args.as_slice() else {
        eprintln!("usage: seedgen <repository> <out>");
        std::process::exit(2);
    };
    let repo = Path::new(repo);
    let out = Path::new(out);
    let mut o = Out {
        parse: out.join("parse"),
        raw: out.join("raw"),
        rng: Rng::new(0x5EED_F022_0001),
        written: 0,
    };
    fs::create_dir_all(&o.parse).unwrap();
    fs::create_dir_all(&o.raw).unwrap();

    let mut rng = Rng::new(0x5EED_F022_0002);
    let every = Features {
        lookaround: true,
        backreference: true,
    };
    for _ in 0..GENERATED {
        let p = gen::pattern(&mut rng, every);
        o.seed(&p.source, p.multiline, p.dot_all);
    }
    for _ in 0..SHAPED {
        let p = gen::shaped(&mut rng);
        o.seed(&p.source, p.multiline, p.dot_all);
    }
    eprintln!("generated: {} patterns", o.written);

    let base = repo.join("data/test262");
    if base.join("test").is_dir() {
        let before = o.written;
        let mut skips = BTreeMap::new();
        let mut seen = BTreeMap::new();
        for f in test262::files(&base) {
            let rel = f
                .strip_prefix(&base)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            let src = fs::read_to_string(&f).unwrap();
            for case in test262::extract(&rel, &src, &mut skips) {
                let (m, s) = (case.flags.contains('m'), case.flags.contains('s'));
                if seen.insert((case.pattern.clone(), m, s), ()).is_none() {
                    o.seed(&case.pattern, m, s);
                }
            }
        }
        eprintln!("test262: {} patterns", o.written - before);
    } else {
        eprintln!("no test262 at {}: skipped", base.display());
    }

    let suite = repo.join("data/suite/tests");
    if suite.is_dir() {
        let before = o.written;
        let mut all = Vec::new();
        for f in json_files(&suite) {
            patterns(&json::parse(&fs::read(&f).unwrap()), &mut all);
        }
        all.sort();
        all.dedup();
        for p in &all {
            o.seed(p, false, false);
        }
        eprintln!("JSON-Schema-Test-Suite: {} patterns", o.written - before);
    } else {
        eprintln!("no JSON-Schema-Test-Suite at {}: skipped", suite.display());
    }
}
