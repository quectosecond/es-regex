//! V8's verdicts through Node.js: `tools/node_oracle.mjs`, run once over
//! a batch of queries, and the exact list of known disagreements.
//!
//! The oracle runs with `--js-regexp-modifiers` and
//! `--js-regexp-duplicate-named-groups`, the V8 flags that turn on the two
//! ES2025 features the pinned Node.js 22.22.2 (V8 12.4) ships switched off.

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, thread};

use super::json::{self, Json};

/// One question for V8: is `pattern` valid with the `u` flag and `flags`
/// (`m`, `s`), and, with a subject, does it match somewhere in it?
#[derive(Clone, Debug)]
pub struct Query {
    pub pattern: String,
    pub flags: String,
    pub subject: Option<String>,
}

/// V8's answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// `new RegExp` threw: the error's name and message.
    Error(String),
    /// The pattern is valid (a query with no subject).
    Valid,
    /// Whether `test` matched the subject.
    Match(bool),
}

/// The V8 the engine is compared with, by the start of its version, and its
/// Unicode version: the pinned Node.js 22.22.2's. The lists of expected
/// disagreements in `tests/node/` are exact for it, and another V8 has
/// faults of its own: 13.6 (Node.js 24.24.0) finds that `^(?i:\u{178})$`
/// does not match "\u{ff}", and that `^\u{178}$` with the flag `i` does.
const V8: (&str, &str) = ("12.4.", "17.0");

/// Whether V8 can be asked here ([`absent`] says why not).
pub fn available() -> bool {
    absent().is_none()
}

/// Why V8 cannot be asked here, if it cannot: no `node` on `PATH`, or one
/// with another V8 or other Unicode data than [`V8`].
pub fn absent() -> Option<String> {
    let versions = Command::new("node")
        .args(["-p", "process.versions.v8 + ' ' + process.versions.unicode"])
        .stderr(Stdio::null())
        .output();
    let versions = match versions {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        _ => return Some("node is not on PATH".to_string()),
    };
    let (v8, unicode) = versions.split_once(' ').unwrap_or((&versions, ""));
    (!v8.starts_with(V8.0) || unicode != V8.1).then(|| {
        format!(
            "node on PATH has V8 {v8} with Unicode {unicode}, not the pinned Node.js 22.22.2's \
             {}x with Unicode {}",
            V8.0, V8.1
        )
    })
}

/// Asks V8 every query, in one run of the oracle; the answers are in the
/// queries' order.
pub fn ask(queries: &[Query]) -> Vec<Answer> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut child = Command::new("node")
        .args([
            "--js-regexp-modifiers",
            "--js-regexp-duplicate-named-groups",
            "tools/node_oracle.mjs",
        ])
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("run node");
    let mut input = String::new();
    for q in queries {
        let subject = q
            .subject
            .as_deref()
            .map_or("null".to_string(), json::string);
        input.push_str(&format!(
            "{{\"pattern\":{},\"flags\":{},\"subject\":{}}}\n",
            json::string(&q.pattern),
            json::string(&q.flags),
            subject
        ));
    }
    // `ES_REGEX_DUMP_QUERIES=<file>` keeps the oracle's input, so that a
    // disagreement can be replayed through `tools/node_oracle.mjs` with the
    // queries that came before it (V8's answer can depend on them).
    if let Some(path) = std::env::var_os("ES_REGEX_DUMP_QUERIES") {
        std::fs::write(path, &input).expect("write the dumped queries");
    }
    // Written from a thread while this one reads, so that neither pipe can
    // fill and stall the other.
    let mut stdin = child.stdin.take().expect("stdin");
    let writer = thread::spawn(move || stdin.write_all(input.as_bytes()));
    let stdout = child.stdout.take().expect("stdout");
    let mut answers = Vec::with_capacity(queries.len());
    for line in BufReader::new(stdout).lines() {
        let line = line.expect("read the oracle's output");
        let v = json::parse(line.as_bytes());
        answers.push(match (v.get("error"), v.get("match"), v.get("valid")) {
            (Some(Json::Str(e)), _, _) => Answer::Error(e.clone()),
            (_, Some(&Json::Bool(m)), _) => Answer::Match(m),
            (_, _, Some(Json::Bool(true))) => Answer::Valid,
            _ => panic!("unexpected oracle output: {line}"),
        });
    }
    writer.join().expect("writer").expect("write to node");
    assert!(child.wait().expect("node").success(), "node failed");
    assert_eq!(answers.len(), queries.len(), "one answer per query");
    answers
}

/// The disagreements with V8 that are expected, each with its reason: one
/// per line, `kind <TAB> pattern <TAB> flags <TAB> subject # reason`, the
/// pattern and the subject as JSON strings (`-` for no subject), so that
/// every entry is one line of ASCII.
pub struct Expected {
    entries: BTreeMap<String, (String, bool)>,
}

impl Expected {
    pub fn load(path: &Path) -> Self {
        let text = fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let mut entries = BTreeMap::new();
        for l in text.lines() {
            if l.trim().is_empty() || l.starts_with('#') {
                continue;
            }
            let (key, reason) = l
                .split_once(" # ")
                .unwrap_or_else(|| panic!("{}: `key # reason`: {l:?}", path.display()));
            let old = entries.insert(key.to_string(), (reason.to_string(), false));
            assert!(old.is_none(), "{}: listed twice: {l:?}", path.display());
        }
        Self { entries }
    }

    /// The key of a disagreement, as the list writes it.
    pub fn key(kind: &str, pattern: &str, flags: &str, subject: Option<&str>) -> String {
        format!(
            "{kind}\t{}\t{}\t{}",
            json::string(pattern),
            if flags.is_empty() { "-" } else { flags },
            subject.map_or("-".to_string(), json::string)
        )
    }

    /// Whether a disagreement is listed; marks the entry used.
    pub fn listed(&mut self, key: &str) -> bool {
        match self.entries.get_mut(key) {
            Some(e) => {
                e.1 = true;
                true
            }
            None => false,
        }
    }

    /// The entries that matched no disagreement.
    pub fn unused(&self) -> Vec<String> {
        self.entries
            .iter()
            .filter(|(_, (_, used))| !used)
            .map(|(k, (r, _))| format!("{k} # {r}"))
            .collect()
    }

    /// The number of entries.
    pub fn count(&self) -> usize {
        self.entries.len()
    }
}
