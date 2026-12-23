//! The JSON-Schema-Test-Suite's patterns compile, and its `format: "regex"`
//! verdicts hold (`suite_format_regex`).
//!
//! Reads `data/suite/` (fetched by `tools/fetch_suite.sh`; the test prints
//! a note and passes when it is absent) and, in every file under
//! `tests/draft2020-12/`, `tests/draft2019-09/` and `tests/draft7/`
//! (`optional/` included), takes each test group's schema and every
//! `pattern` string and `patternProperties` key in it. Each must compile
//! (those with `\p{...}` since stage E5, which are counted too).
//! The schemas are read with the small JSON reader of `tests/common/`.
//! `suite_pattern_verdicts` checks the engine's matches against the suite's
//! verdicts for the tests of the `pattern` keyword alone.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use common::json::{self, Json};
use es_regex::{Error, ErrorKind, Regex};

/// A draft's row of four counts, as a table prints it.
type Row4 = (usize, usize, usize, usize);

/// The refusals that come once the whole pattern has been parsed and
/// lowered, so that the pattern is valid: a backreference outside the
/// bounded class.
fn valid_refused(k: ErrorKind) -> bool {
    k.is_backreference()
}

/// Compiles `p` for a syntax verdict: valid (`Ok`) or the refusal.
fn syntax(p: &str) -> Result<(), Error> {
    match Regex::new(p) {
        Ok(_) => Ok(()),
        Err(e) if valid_refused(e.kind()) => Ok(()),
        Err(e) => Err(e),
    }
}

/// The suite's directory, or `None` (with a note) if it is not fetched.
fn suite() -> Option<PathBuf> {
    let base: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("data/suite");
    if base.join("tests").is_dir() {
        Some(base)
    } else {
        common::data_missing(&format!(
            "JSON-Schema-Test-Suite not found at {}: skipped (fetch it with tools/fetch_suite.sh)",
            base.display()
        ));
        None
    }
}

/// Every `.json` file under `dir`, sorted.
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

/// The suite's verdicts on the `pattern` keyword: in every file of the
/// three drafts, each test group whose schema is `{"pattern": P}`, with
/// nothing else but `$schema`, `description` and `$comment`, or with
/// `"type": "string"` too, gives data and a verdict for each. For string
/// data the verdict is P's: `is_match` must equal `valid`. For other data
/// the keyword does not apply, so a schema of the keyword alone must say
/// valid (a check that the groups are read right), and one with
/// `"type": "string"` is skipped (the type decides). A pattern refused as
/// as a backreference outside the bounded class is counted apart, every
/// refusal of another kind fails.
#[test]
fn suite_pattern_verdicts() {
    let Some(base) = suite() else { return };
    let mut failures = Vec::new();
    // (groups, string cases agreed, non-string cases, refused as a
    // backreference outside the class) by draft.
    let mut table: BTreeMap<&str, (usize, usize, usize, usize)> = BTreeMap::new();
    for draft in ["draft2020-12", "draft2019-09", "draft7"] {
        let row = table.entry(draft).or_default();
        for f in json_files(&base.join("tests").join(draft)) {
            let rel = f.strip_prefix(&base).unwrap().display().to_string();
            let Json::Arr(groups) = json::parse(&fs::read(&f).unwrap()) else {
                panic!("{rel}: not an array of test groups");
            };
            for g in &groups {
                let (Some(Json::Obj(schema)), Some(Json::Arr(tests))) =
                    (g.get("schema"), g.get("tests"))
                else {
                    continue;
                };
                let Some(Json::Str(p)) = g.get("schema").and_then(|s| s.get("pattern")) else {
                    continue;
                };
                let typed = schema
                    .iter()
                    .any(|(k, v)| k == "type" && matches!(v, Json::Str(t) if t == "string"));
                let only_pattern = schema.iter().all(|(k, _)| {
                    matches!(
                        k.as_str(),
                        "pattern" | "$schema" | "description" | "$comment"
                    ) || (k == "type" && typed)
                });
                if !only_pattern {
                    continue;
                }
                row.0 += 1;
                let r = match Regex::new(p) {
                    Ok(r) => r,
                    Err(e) if e.kind().is_backreference() => {
                        row.3 += tests.len();
                        continue;
                    }
                    Err(e) => {
                        failures.push(format!("{rel}: {p:?} refused: {e}"));
                        continue;
                    }
                };
                for t in tests {
                    let (Some(data), Some(&Json::Bool(valid))) = (t.get("data"), t.get("valid"))
                    else {
                        panic!("{rel}: a test without data or verdict");
                    };
                    match data {
                        Json::Str(s) => {
                            if r.is_match(s) == valid {
                                row.1 += 1;
                            } else {
                                failures.push(format!(
                                    "{rel}: {p:?} on {s:?}: is_match {}, the suite says valid {valid}",
                                    r.is_match(s)
                                ));
                            }
                        }
                        _ if typed => {}
                        _ => {
                            row.2 += 1;
                            if !valid {
                                failures.push(format!(
                                    "{rel}: {p:?}: non-string data {data:?} is invalid, but the \
                                     keyword ignores it"
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    println!(
        "{:<14} {:>7} {:>15} {:>12} {:>8}",
        "draft", "groups", "strings agreed", "non-strings", "backref"
    );
    for (d, (n, ok, other, ny)) in &table {
        println!("{d:<14} {n:>7} {ok:>15} {other:>12} {ny:>8}");
        assert!(*ok > 0, "{d}: no pattern verdict found");
    }
    // Pinned at the suite's commit: every case of the `pattern` keyword is
    // decided, the `\p{...}` ones since stage E5, so a reader or extractor
    // change that drops cases fails.
    let got: Vec<(&str, Row4)> = table.iter().map(|(d, r)| (*d, *r)).collect();
    assert_eq!(
        got,
        [
            ("draft2019-09", (18, 67, 6, 0)),
            ("draft2020-12", (19, 70, 6, 0)),
            ("draft7", (18, 67, 6, 0)),
        ],
        "the counts differ from the pinned ones"
    );
    assert!(
        failures.is_empty(),
        "{} pattern verdicts wrong:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// Every `pattern` string and `patternProperties` key in a schema.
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

#[test]
fn suite_patterns_compile() {
    let base: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("data/suite");
    if !base.join("tests").is_dir() {
        common::data_missing(&format!(
            "JSON-Schema-Test-Suite not found at {}: skipped (fetch it with tools/fetch_suite.sh)",
            base.display()
        ));
        return;
    }
    let mut failures = Vec::new();
    let mut table: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    for draft in ["draft2020-12", "draft2019-09", "draft7"] {
        let mut files = Vec::new();
        let mut stack = vec![base.join("tests").join(draft)];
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
        let row = table.entry(draft).or_default();
        for f in files {
            let text = fs::read(&f).unwrap();
            let Json::Arr(groups) = json::parse(&text) else {
                panic!("{}: not an array of test groups", f.display());
            };
            let mut found = Vec::new();
            for g in &groups {
                if let Json::Obj(m) = g {
                    if let Some((_, schema)) = m.iter().find(|(k, _)| k == "schema") {
                        patterns(schema, &mut found);
                    }
                }
            }
            let rel = f.strip_prefix(&base).unwrap().display().to_string();
            for p in found {
                row.0 += 1;
                match Regex::new(&p) {
                    Ok(_) => {
                        row.1 += 1;
                        row.2 += usize::from(p.contains("\\p{") || p.contains("\\P{"));
                    }
                    // Refused once found valid: matching waits for E6, E7.
                    Err(e) if valid_refused(e.kind()) => row.1 += 1,
                    Err(e) => failures.push(format!("{rel}: {p:?}: {e}")),
                }
            }
        }
    }
    println!(
        "JSON-Schema-Test-Suite {}",
        fs::read_to_string(base.join("COMMIT"))
            .unwrap_or_default()
            .trim()
    );
    println!(
        "{:<14} {:>8} {:>8} {:>16}",
        "draft", "patterns", "accepted", "with \\p{...}"
    );
    for (d, (n, ok, p)) in &table {
        println!("{d:<14} {n:>8} {ok:>8} {p:>16}");
    }
    // Pinned: every pattern compiles, those with `\p{...}` since stage E5.
    let got: Vec<(&str, (usize, usize, usize))> = table.iter().map(|(d, r)| (*d, *r)).collect();
    assert_eq!(
        got,
        [
            ("draft2019-09", (43, 43, 4)),
            ("draft2020-12", (43, 43, 6)),
            ("draft7", (36, 36, 4)),
        ],
        "the counts differ from the pinned ones"
    );
    assert!(
        failures.is_empty(),
        "{} patterns refused:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The `format: "regex"` cases: in each draft's
/// `optional/format/regex.json`, `optional/format/ecmascript-regex.json` and
/// `optional/ecmascript-regex.json`, every test group whose schema is
/// `{"format": "regex"}` (with `$schema` or not) gives strings and a verdict
/// for each: whether the string is a valid ECMA-262 regular expression. The
/// engine must accept the valid ones and refuse the invalid ones; a refusal
/// as a backreference outside the bounded class says the string is valid.
#[test]
fn suite_format_regex() {
    let base: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("data/suite");
    if !base.join("tests").is_dir() {
        common::data_missing(&format!(
            "JSON-Schema-Test-Suite not found at {}: skipped (fetch it with tools/fetch_suite.sh)",
            base.display()
        ));
        return;
    }
    let mut failures = Vec::new();
    // (cases, valid accepted, invalid refused, valid but refused as a
    // backreference outside the class) by draft.
    let mut table: BTreeMap<&str, (usize, usize, usize, usize)> = BTreeMap::new();
    for draft in ["draft2020-12", "draft2019-09", "draft7"] {
        let row = table.entry(draft).or_default();
        for file in [
            "optional/format/regex.json",
            "optional/format/ecmascript-regex.json",
            "optional/ecmascript-regex.json",
        ] {
            let path = base.join("tests").join(draft).join(file);
            let text = fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let Json::Arr(groups) = json::parse(&text) else {
                panic!("{}: not an array of test groups", path.display());
            };
            for g in &groups {
                let Json::Obj(m) = g else { continue };
                let field = |k: &str| m.iter().find(|(n, _)| n == k).map(|(_, v)| v);
                let Some(Json::Obj(schema)) = field("schema") else {
                    continue;
                };
                let is_format_regex = schema
                    .iter()
                    .any(|(k, v)| k == "format" && matches!(v, Json::Str(f) if f == "regex"))
                    && schema.iter().all(|(k, _)| k == "format" || k == "$schema");
                let (true, Some(Json::Arr(tests))) = (is_format_regex, field("tests")) else {
                    continue;
                };
                for t in tests {
                    let Json::Obj(t) = t else { continue };
                    let get = |k: &str| t.iter().find(|(n, _)| n == k).map(|(_, v)| v);
                    let (Some(Json::Str(s)), Some(&Json::Bool(valid))) =
                        (get("data"), get("valid"))
                    else {
                        continue; // not a string: the format ignores it
                    };
                    row.0 += 1;
                    match (syntax(s), valid) {
                        (Ok(_), true) => row.1 += 1,
                        (Err(e), false) if !e.kind().is_backreference() && !e.kind().is_limit() => {
                            row.2 += 1;
                        }
                        (Err(e), _) if e.kind().is_backreference() => row.3 += 1,
                        (Ok(_), false) => {
                            failures
                                .push(format!("{draft}/{file}: {s:?} accepted, but is invalid"));
                        }
                        (Err(e), _) => failures.push(format!(
                            "{draft}/{file}: {s:?} refused ({e}): {}",
                            if valid {
                                "the suite says it is valid"
                            } else {
                                "a limit, which decides nothing"
                            }
                        )),
                    }
                }
            }
        }
    }
    println!(
        "{:<14} {:>6} {:>15} {:>16} {:>8}",
        "draft", "cases", "valid accepted", "invalid refused", "backref"
    );
    for (d, (n, ok, refused, ny)) in &table {
        println!("{d:<14} {n:>6} {ok:>15} {refused:>16} {ny:>8}");
        assert!(*n > 0, "{d}: no format-regex case found");
    }
    // Pinned: every case decided.
    let got: Vec<(&str, Row4)> = table.iter().map(|(d, r)| (*d, *r)).collect();
    let want = (24, 12, 12, 0);
    assert_eq!(
        got,
        [
            ("draft2019-09", want),
            ("draft2020-12", want),
            ("draft7", want)
        ],
        "the counts differ from the pinned ones"
    );
    // The forms the suite names as invalid ECMA-262 are among the refused.
    for p in ["\\a", "(?P<n>x)", "(?i)abc"] {
        assert!(Regex::new(p).is_err(), "{p:?}");
    }
    assert!(
        failures.is_empty(),
        "{} format-regex cases wrong:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
