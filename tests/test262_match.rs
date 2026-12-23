//! test262's RegExp tests as the oracle for **matching**: the match
//! assertions of its tests, reduced to "matches or not" (`PLAN.md`,
//! "Testing").
//!
//! Reads `data/test262/` (fetched by `tools/fetch_test262.sh`; the test
//! prints a note and passes when it is absent) with the lexer of
//! `tests/common/test262.rs`, and finds in each test file the **calls** whose
//! verdict is "matches or not": `R.test(S)`, `R.exec(S)`, `S.match(R)` and
//! `S.search(R)`, for R a regular-expression literal or a name bound once
//! to one (`var re = /.../u;`, never assigned again), and S a string
//! literal. A call is a case when an assertion around it says the verdict:
//! - `assert(C)` or `assert(!C)`, C a `test` (or an `exec` or `match`,
//!   whose array is truthy and null falsy);
//! - `assert.sameValue(C, x)` or `(x, C)`: x `true` or `false` for `test`,
//!   `null` for `exec` and `match` (no match), `-1` or another number for
//!   `search`; and any call whose result is read further (`C[0]`,
//!   `C.groups.a`, `C.index`), which the test needs to be an array: a
//!   match;
//! - `assert.notSameValue(C, null)`: a match;
//! - `assert.compareArray(C, [...])` or `([...], C)`: a match.
//!
//! **Which cases are decided.** The flags must hold `u` and not `v`; `g` and
//! `y` make the verdict depend on `lastIndex`, a JavaScript host's state,
//! and are left out. `i`, `m` and `s` become [`Options`]. A test written
//! without `u` is decided with `u` added (its own rows, `[u added]`) when
//! its verdict cannot depend on `u`: the pattern's text is ASCII with no
//! `\p`, `\P` or `\u`, the pattern is valid under `u`, and the subject is
//! ASCII. Then the two modes parse the pattern to the same tree (Annex B,
//! B.1.2, only adds readings of text that is an error under `u`, and
//! without `\p`, `\P` and `\u` no escape reads otherwise; a GroupName
//! turns on NamedCaptureGroups in both), and match it the same way
//! (§22.2.2): the input is the same list of characters (an ASCII string's
//! code units are its code points); under `i`, an ASCII character is
//! Canonicalize-equal in both modes exactly to its ASCII case pair, since
//! non-`u` Canonicalize never maps a non-ASCII character to an ASCII one
//! and the subject holds no U+017F or U+212A, the only other code points
//! `u`'s simple case folding joins to an ASCII letter; WordCharacters
//! differ only by U+017F and U+212A under `i`, which an ASCII subject never
//! holds at a boundary or in a match. Everything else stays out, counted by
//! reason: not `u` mode (and not decidable with `u` added), `v` mode,
//! `lastIndex` (`g` or `y`), a subject that is not a string literal (or
//! holds a lone surrogate), a receiver that is no regular-expression
//! literal and no name bound once to one, a result used beyond "matches or
//! not" (stored, passed on, compared with something else), all of which
//! need a JavaScript host. Files with no such call at all (the
//! `RegExp.prototype` methods' tests, property descriptors, `lastIndex`
//! arithmetic, the syntax tests) are counted too. A call on the result of
//! a `RegExp(...)` call is not recognized (six at the pinned commit, three
//! of them with `u`).
//!
//! **The verdicts.** A compiled pattern's `is_match` must give the test's
//! verdict. A refusal as a backreference outside the bounded class
//! (`ErrorKind::Backreference`) or by a limit decides nothing and is
//! counted by kind; any other refusal of a `u` literal fails (test262's
//! literals are valid). `tests/test262/match_skips.txt` lists the decided
//! cases expected to fail, one `path [pattern] [subject] # reason` per
//! line; the test fails if a case not listed fails, if a listed case
//! passes, or if an entry matches no case, and if the counts differ from
//! those pinned in [`PINNED`] and [`PINNED_OUT`]. Run with
//! `cargo test --release --test test262_match -- --nocapture` for the
//! table.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use common::test262::{escape, files, lex, root, Tok};
use es_regex::{Options, Regex};

/// The test262 commit the counts are pinned at (`data/test262/COMMIT`).
const PINNED_COMMIT: &str = "e4fbf57745c6aae3d1f12f181ecef78b1665d812";

/// A match case: a call with the verdict its assertion states.
#[derive(Clone, Debug)]
struct Case {
    path: String,
    pattern: String,
    flags: String,
    subject: String,
    want: bool,
    u_added: bool,
}

/// What a call is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Test,
    Exec,
    Match,
    Search,
}

/// A call found in the tokens: its regular expression (`Err` with the
/// reason it is not known), its subject (`Err` likewise), and whether its
/// result is read further (`C[0]`, `C.groups`).
#[derive(Clone, Debug)]
struct Call {
    kind: Kind,
    regex: Result<(String, String), &'static str>,
    subject: Result<String, &'static str>,
    accessed: bool,
}

/// A value an assertion compares a call with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Bool(bool),
    Null,
    MinusOne,
    Number,
    Array,
    Other,
}

const HOST_RECEIVER: &str =
    "receiver not a regex literal or a name bound once to one (needs a JavaScript host)";
const HOST_SUBJECT: &str = "subject not a string literal (needs a JavaScript host)";
const HOST_USE: &str = "result used beyond matching or not (needs a JavaScript host)";
const HOST_LAST_INDEX: &str = "g or y flag: lastIndex decides (needs a JavaScript host)";
const LONE_SURROGATE: &str = "subject with a lone surrogate (no Rust string holds it)";
const NOT_U: &str = "not u mode (and not decidable with u added)";
const V_MODE: &str = "v mode";
const INVALID_FLAGS: &str = "invalid flags (an error of the literal, not the pattern)";
const NO_CALL: &str =
    "files with no call to decide (they test the RegExp object, its methods and flags, or syntax)";

/// The names bound once to a regular-expression literal, and never
/// assigned again.
fn bindings(toks: &[Tok]) -> BTreeMap<String, Option<(String, String)>> {
    let mut out: BTreeMap<String, Option<(String, String)>> = BTreeMap::new();
    for (i, t) in toks.iter().enumerate() {
        let Tok::Ident(name) = t else { continue };
        let eq = matches!(toks.get(i + 1), Some(Tok::Punct('=')))
            && !matches!(toks.get(i + 2), Some(Tok::Punct('=')))
            && !matches!(
                toks.get(i.wrapping_sub(1)),
                Some(Tok::Punct('.' | '=' | '!' | '<' | '>'))
            );
        if !eq {
            continue;
        }
        let declared = i > 0
            && matches!(&toks[i - 1], Tok::Ident(k) if k == "var" || k == "let" || k == "const");
        let value = match (toks.get(i + 2), toks.get(i + 3)) {
            (Some(Tok::Regex { body, flags }), Some(Tok::Punct(';' | ','))) if declared => {
                Some((body.clone(), flags.clone()))
            }
            _ => None,
        };
        match out.get(name) {
            None => {
                out.insert(name.clone(), value);
            }
            // Bound twice, or assigned after its binding: not one value.
            Some(_) => {
                out.insert(name.clone(), None);
            }
        }
    }
    out
}

/// The index after the bracket that closes the one at `toks[i]`.
fn skip_balanced(toks: &[Tok], i: usize) -> usize {
    let mut depth = 0i32;
    let mut j = i;
    while let Some(t) = toks.get(j) {
        match t {
            Tok::Punct('(' | '[' | '{') => depth += 1,
            Tok::Punct(')' | ']' | '}') => {
                depth -= 1;
                if depth == 0 {
                    return j + 1;
                }
            }
            _ => {}
        }
        j += 1;
    }
    j
}

/// The regular expression a token names: a literal, or a name bound once.
fn regex_of(
    t: Option<&Tok>,
    binds: &BTreeMap<String, Option<(String, String)>>,
) -> Option<Result<(String, String), &'static str>> {
    match t? {
        Tok::Regex { body, flags } => Some(Ok((body.clone(), flags.clone()))),
        Tok::Ident(n) => match binds.get(n) {
            Some(Some(r)) => Some(Ok(r.clone())),
            Some(None) => Some(Err(HOST_RECEIVER)),
            // An unknown name: perhaps no regular expression at all.
            None => Some(Err(HOST_RECEIVER)),
        },
        _ => None,
    }
}

/// A call at `toks[i]`, and the index after it (with any member reads).
fn call_at(
    toks: &[Tok],
    i: usize,
    binds: &BTreeMap<String, Option<(String, String)>>,
) -> Option<(Call, usize)> {
    let method = |k: usize| match toks.get(k) {
        Some(Tok::Ident(m)) => match m.as_str() {
            "test" => Some(Kind::Test),
            "exec" => Some(Kind::Exec),
            "match" => Some(Kind::Match),
            "search" => Some(Kind::Search),
            _ => None,
        },
        _ => None,
    };
    if !matches!(toks.get(i + 1), Some(Tok::Punct('.')))
        || !matches!(toks.get(i + 3), Some(Tok::Punct('(')))
    {
        return None;
    }
    let kind = method(i + 2)?;
    let close = skip_balanced(toks, i + 3);
    let one_arg = close == i + 6;
    let arg = toks.get(i + 4);
    let (regex, subject) = match kind {
        Kind::Test | Kind::Exec => {
            // A name that is not bound to a regular expression may be
            // anything: only a literal or a binding makes this a call.
            let regex = match &toks[i] {
                Tok::Regex { .. } => regex_of(toks.get(i), binds)?,
                Tok::Ident(n) if binds.contains_key(n) => regex_of(toks.get(i), binds)?,
                _ => return None,
            };
            let subject = match arg {
                Some(Tok::Str(Some(s))) if one_arg => Ok(s.clone()),
                Some(Tok::Str(None)) if one_arg => Err(LONE_SURROGATE),
                _ => Err(HOST_SUBJECT),
            };
            (regex, subject)
        }
        Kind::Match | Kind::Search => {
            let subject = match &toks[i] {
                Tok::Str(Some(s)) => Ok(s.clone()),
                Tok::Str(None) => Err(LONE_SURROGATE),
                _ => return None,
            };
            let regex = match arg {
                Some(Tok::Regex { .. }) if one_arg => regex_of(arg, binds)?,
                Some(Tok::Ident(n)) if one_arg && binds.contains_key(n) => regex_of(arg, binds)?,
                _ => return None,
            };
            (regex, subject)
        }
    };
    // Member reads after the call.
    let mut j = close;
    let mut accessed = false;
    loop {
        match toks.get(j) {
            Some(Tok::Punct('.')) if matches!(toks.get(j + 1), Some(Tok::Ident(_))) => {
                accessed = true;
                j += 2;
            }
            Some(Tok::Punct('[')) => {
                accessed = true;
                j = skip_balanced(toks, j);
            }
            _ => break,
        }
    }
    Some((
        Call {
            kind,
            regex,
            subject,
            accessed,
        },
        j,
    ))
}

/// One argument of an assertion at `toks[i]`: a call (possibly negated by
/// `!`) that is the whole argument, or a value; and the index after it.
fn argument(
    toks: &[Tok],
    i: usize,
    binds: &BTreeMap<String, Option<(String, String)>>,
) -> (Option<(Call, bool)>, Value, usize) {
    let negated = matches!(toks.get(i), Some(Tok::Punct('!')));
    let at = i + usize::from(negated);
    if let Some((c, j)) = call_at(toks, at, binds) {
        // The call must be the whole argument: `C === false` or `C + 1`
        // states nothing this harness reads.
        if !matches!(toks.get(j), Some(Tok::Punct(',' | ')'))) {
            return (None, Value::Other, j);
        }
        return (Some((c, negated)), Value::Other, j);
    }
    let v = match (toks.get(i), toks.get(i + 1)) {
        (Some(Tok::Ident(k)), _) if k == "true" => (Value::Bool(true), i + 1),
        (Some(Tok::Ident(k)), _) if k == "false" => (Value::Bool(false), i + 1),
        (Some(Tok::Ident(k)), _) if k == "null" => (Value::Null, i + 1),
        (Some(Tok::Punct('-')), Some(Tok::Num)) => (Value::MinusOne, i + 2),
        (Some(Tok::Num), _) => (Value::Number, i + 1),
        (Some(Tok::Punct('[')), _) => (Value::Array, skip_balanced(toks, i)),
        _ => (Value::Other, i + 1),
    };
    (None, v.0, v.1)
}

/// The verdict a call compared with `v` by `assertion` states, if any.
fn verdict(assertion: &str, c: &Call, negated: bool, v: Value) -> Option<bool> {
    if negated && assertion != "assert" {
        return None;
    }
    let found = |b: bool| Some(b != negated);
    match (assertion, c.kind, v) {
        ("assert", Kind::Test | Kind::Exec | Kind::Match, _) if !c.accessed => found(true),
        ("sameValue", _, _) if c.accessed => Some(true),
        ("sameValue", Kind::Test, Value::Bool(b)) => Some(b),
        ("sameValue", Kind::Exec | Kind::Match, Value::Null) => Some(false),
        ("sameValue", Kind::Search, Value::MinusOne) => Some(false),
        ("sameValue", Kind::Search, Value::Number) => Some(true),
        ("notSameValue", Kind::Exec | Kind::Match, Value::Null) => Some(true),
        ("notSameValue", Kind::Test, Value::Bool(b)) => Some(!b),
        ("compareArray", Kind::Exec | Kind::Match, Value::Array) => Some(true),
        _ => None,
    }
}

/// Whether a test without `u` decides the same with `u` added (the
/// module's header says why): ASCII pattern text without `\p`, `\P` or
/// `\u`, and an ASCII subject. The pattern must also be valid under `u`,
/// which the caller checks.
fn u_addable(pattern: &str, subject: &str) -> bool {
    pattern.is_ascii()
        && subject.is_ascii()
        && !pattern.contains("\\p")
        && !pattern.contains("\\P")
        && !pattern.contains("\\u")
}

/// The cases of one file, the calls left out counted by reason, and
/// whether the file holds any call at all.
fn extract(path: &str, src: &str, out: &mut BTreeMap<&'static str, usize>) -> Option<Vec<Case>> {
    let (toks, _) = lex(src).ok()?;
    let binds = bindings(&toks);
    let mut cases = Vec::new();
    // Each call's start, and whether an assertion consumed it.
    let mut calls: BTreeMap<usize, (Call, bool)> = BTreeMap::new();
    for i in 0..toks.len() {
        if let Some((c, _)) = call_at(&toks, i, &binds) {
            calls.insert(i, (c, false));
        }
    }
    if calls.is_empty() {
        return None;
    }
    for i in 0..toks.len() {
        let Tok::Ident(a) = &toks[i] else { continue };
        if a != "assert" {
            continue;
        }
        let (name, open) = match (toks.get(i + 1), toks.get(i + 2), toks.get(i + 3)) {
            (Some(Tok::Punct('(')), _, _) => ("assert", i + 1),
            (Some(Tok::Punct('.')), Some(Tok::Ident(m)), Some(Tok::Punct('(')))
                if matches!(m.as_str(), "sameValue" | "notSameValue" | "compareArray") =>
            {
                (m.as_str(), i + 3)
            }
            _ => continue,
        };
        let (first, v1, j) = argument(&toks, open + 1, &binds);
        let (second, v2) = if matches!(toks.get(j), Some(Tok::Punct(','))) {
            let (s, v, _) = argument(&toks, j + 1, &binds);
            (s, v)
        } else {
            (None, Value::Other)
        };
        let start = |neg: bool| open + 1 + usize::from(neg);
        let (call, negated, value, at) = match (first, second) {
            (Some((c, n)), _) => (c, n, v2, start(n)),
            (None, Some((c, n))) if name != "assert" => {
                let at = j + 1 + usize::from(n);
                (c, n, v1, at)
            }
            _ => continue,
        };
        let Some(want) = verdict(name, &call, negated, value) else {
            continue;
        };
        if let Some(entry) = calls.get_mut(&at) {
            entry.1 = true;
        }
        let (Ok((pattern, flags)), Ok(subject)) = (&call.regex, &call.subject) else {
            continue;
        };
        if flags.contains('g') || flags.contains('y') {
            continue;
        }
        let (flags, u_added) = if flags.contains('u') {
            (flags.clone(), false)
        } else if !flags.contains('v') && u_addable(pattern, subject) {
            (format!("{flags}u"), true)
        } else {
            continue;
        };
        cases.push(Case {
            path: path.to_string(),
            pattern: pattern.clone(),
            flags,
            subject: subject.clone(),
            want,
            u_added,
        });
    }
    // Every call, by why it is out, or decided.
    for (c, used) in calls.values() {
        let reason = match (&c.regex, &c.subject) {
            (Err(r), _) | (_, Err(r)) => r,
            (Ok((p, f)), Ok(s)) => {
                let mut seen = String::new();
                let bad = f.chars().any(|x| {
                    !"dgimsuvy".contains(x) || seen.contains(x) || {
                        seen.push(x);
                        false
                    }
                });
                if bad || (f.contains('u') && f.contains('v')) {
                    INVALID_FLAGS
                } else if f.contains('v') {
                    V_MODE
                } else if f.contains('g') || f.contains('y') {
                    HOST_LAST_INDEX
                } else if !used {
                    HOST_USE
                } else if !f.contains('u') && !u_addable(p, s) {
                    NOT_U
                } else {
                    continue;
                }
            }
        };
        *out.entry(reason).or_default() += 1;
    }
    Some(cases)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Counts {
    /// Cases with a verdict: compiled and matched.
    decided: usize,
    passed: usize,
    /// Failures listed in `match_skips.txt`.
    failed_listed: usize,
    /// Refused as a backreference outside the bounded class: no verdict.
    backref: usize,
    /// Refused by a limit: no verdict.
    limit: usize,
}

/// The counts at [`PINNED_COMMIT`], by whether `u` was added; the test
/// fails if any differs, so that it cannot pass by deciding fewer cases.
const PINNED: &[(bool, Counts)] = &[
    (
        false,
        Counts {
            decided: 212,
            passed: 212,
            failed_listed: 0,
            backref: 0,
            limit: 4,
        },
    ),
    (
        true,
        Counts {
            decided: 557,
            passed: 557,
            failed_listed: 0,
            backref: 40,
            limit: 4,
        },
    ),
];

/// The calls left out at [`PINNED_COMMIT`], by reason, and the files with
/// no call at all.
const PINNED_OUT: &[(&str, usize)] = &[
    (NO_CALL, 1803),
    (HOST_LAST_INDEX, 71),
    (NOT_U, 94),
    (HOST_RECEIVER, 212),
    (HOST_USE, 323),
    (HOST_SUBJECT, 101),
    (LONE_SURROGATE, 21),
];

struct Skip {
    path: String,
    pattern: String,
    subject: String,
    used: bool,
}

fn load_skips() -> Vec<Skip> {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/test262/match_skips.txt");
    let text = fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let (path, rest) = l.split_once(" [").unwrap_or_else(|| {
                panic!("match_skips.txt: `path [pattern] [subject] # reason`: {l:?}")
            });
            let (pattern, rest) = rest
                .split_once("] [")
                .unwrap_or_else(|| panic!("match_skips.txt: {l:?}"));
            let (subject, _) = rest
                .rsplit_once("] # ")
                .unwrap_or_else(|| panic!("match_skips.txt: {l:?}"));
            Skip {
                path: path.into(),
                pattern: pattern.into(),
                subject: subject.into(),
                used: false,
            }
        })
        .collect()
}

fn options(flags: &str) -> Options {
    let mut o = Options::new();
    o.ignore_case = flags.contains('i');
    o.multiline = flags.contains('m');
    o.dot_all = flags.contains('s');
    o
}

#[test]
fn test262_match() {
    let base = root();
    if !base.join("test").is_dir() {
        common::data_missing(&format!(
            "test262 not found at {}: skipped (fetch it with tools/fetch_test262.sh)",
            base.display()
        ));
        return;
    }
    let commit = fs::read_to_string(base.join("COMMIT")).unwrap_or_default();
    assert_eq!(
        commit.trim(),
        PINNED_COMMIT,
        "data/test262 is not the pinned commit"
    );
    let mut skips = load_skips();
    let mut out: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut counts: BTreeMap<bool, Counts> = BTreeMap::new();
    let mut refused: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_dir: BTreeMap<String, usize> = BTreeMap::new();
    let mut unexpected = Vec::new();
    let (mut files_n, mut without_calls) = (0usize, 0usize);
    let mut backref_cases = 0usize;
    for f in files(&base) {
        files_n += 1;
        let rel = f
            .strip_prefix(&base)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let src = fs::read_to_string(&f).unwrap_or_else(|e| panic!("{rel}: {e}"));
        let Some(cases) = extract(&rel, &src, &mut out) else {
            without_calls += 1;
            continue;
        };
        for case in cases {
            let c = counts.entry(case.u_added).or_default();
            let listed = skips.iter_mut().find(|s| {
                s.path == case.path
                    && s.pattern == escape(&case.pattern)
                    && s.subject == escape(&case.subject)
            });
            let r = match Regex::with_options(&case.pattern, &options(&case.flags)) {
                Ok(r) => r,
                Err(e) if e.kind().is_backreference() || e.kind().is_limit() => {
                    if e.kind().is_backreference() {
                        c.backref += 1;
                    } else {
                        c.limit += 1;
                    }
                    *refused.entry(format!("{:?}", e.kind())).or_default() += 1;
                    if let Some(s) = listed {
                        s.used = true;
                        unexpected.push(format!(
                            "{} [{}]: listed in match_skips.txt but refused ({e})",
                            case.path,
                            escape(&case.pattern)
                        ));
                    }
                    continue;
                }
                // Added `u` and found invalid under it: not decidable so.
                Err(_) if case.u_added => {
                    *out.entry(NOT_U).or_default() += 1;
                    continue;
                }
                Err(e) => {
                    unexpected.push(format!(
                        "{} [{}] /{}: refused, but test262 matches it: {e}",
                        case.path,
                        escape(&case.pattern),
                        case.flags
                    ));
                    continue;
                }
            };
            c.decided += 1;
            if case.pattern.contains("\\k<")
                || case
                    .pattern
                    .as_bytes()
                    .windows(2)
                    .any(|w| w[0] == b'\\' && (b'1'..=b'9').contains(&w[1]))
            {
                backref_cases += 1;
            }
            let dir = case
                .path
                .rsplit_once('/')
                .map_or("", |(d, _)| d)
                .to_string();
            *by_dir.entry(dir).or_default() += 1;
            let got = r.is_match(&case.subject);
            match (got == case.want, listed) {
                (true, None) => c.passed += 1,
                (true, Some(s)) => {
                    s.used = true;
                    c.passed += 1;
                    unexpected.push(format!(
                        "{} [{}] [{}]: listed in match_skips.txt but passes",
                        case.path, s.pattern, s.subject
                    ));
                }
                (false, Some(s)) => {
                    s.used = true;
                    c.failed_listed += 1;
                }
                (false, None) => unexpected.push(format!(
                    "{} [{}] /{} on [{}]: the engine says {got}, test262 {}",
                    case.path,
                    escape(&case.pattern),
                    case.flags,
                    escape(&case.subject),
                    case.want
                )),
            }
        }
    }
    *out.entry(NO_CALL).or_default() += without_calls;
    for s in skips.iter().filter(|s| !s.used) {
        unexpected.push(format!(
            "match_skips.txt entry matches no case: {} [{}] [{}]",
            s.path, s.pattern, s.subject
        ));
    }
    println!("test262 {}: {files_n} files under test/", commit.trim());
    println!(
        "{:<12} {:>7} {:>7} {:>7} {:>8} {:>6}",
        "", "decided", "passed", "listed", "backref", "limit"
    );
    for (&u_added, c) in &counts {
        println!(
            "{:<12} {:>7} {:>7} {:>7} {:>8} {:>6}",
            if u_added { "[u added]" } else { "u mode" },
            c.decided,
            c.passed,
            c.failed_listed,
            c.backref,
            c.limit
        );
    }
    println!("decided cases with a backreference: {backref_cases}");
    println!("refused without a verdict, by kind:");
    for (k, n) in &refused {
        println!("  {n:>6}  {k}");
    }
    println!("decided cases, by directory:");
    for (d, n) in &by_dir {
        println!("  {n:>6}  {d}");
    }
    println!("calls left out, by reason:");
    for (r, n) in &out {
        println!("  {n:>6}  {r}");
    }
    let got: Vec<(bool, Counts)> = counts.iter().map(|(&k, &c)| (k, c)).collect();
    let got_out: Vec<(&str, usize)> = out.iter().map(|(&r, &n)| (r, n)).collect();
    if got != PINNED || got_out != PINNED_OUT {
        println!("counts differ from the pinned ones; now:");
        for (u_added, c) in &got {
            println!(
                "    ({u_added}, Counts {{ decided: {}, passed: {}, failed_listed: {}, \
                 backref: {}, limit: {} }}),",
                c.decided, c.passed, c.failed_listed, c.backref, c.limit
            );
        }
        for (r, n) in &got_out {
            println!("    ({r:?}, {n}),");
        }
        unexpected.push(format!(
            "the counts differ from those pinned at {PINNED_COMMIT} (printed above)"
        ));
    }
    assert!(
        unexpected.is_empty(),
        "{} unexpected results:\n{}",
        unexpected.len(),
        unexpected.join("\n")
    );
}

/// The extractor on a file of every form.
#[test]
fn extractor() {
    let src = r#"
var re = /(a)\1/u;
var other = /x/u;
other = /y/u;
assert(re.test("aa"), "message");
assert(!re.test("ab"));
assert.sameValue(re.exec("ab"), null);
assert.sameValue(null, "ab".match(/(a)\1/u));
assert.compareArray(["aa", "a"], "aa".match(re));
assert.sameValue("a", re.exec("aa")[1]);
assert.sameValue("aa".search(/a\1/u), 0);
assert.sameValue("b".search(/a/u), -1);
assert.notSameValue(/a/iu.exec("A"), null);
assert(other.test("y"));
assert(/a/g.test("a"));
assert(/(a)\1/.test("aa"));
assert(/\u{61}/.test("a"));
var m = re.exec("aa");
assert(/a/u.test(s));
assert(/a/u.test("a") === false);
"#;
    let mut out = BTreeMap::new();
    let cases = extract("t.js", src, &mut out).unwrap();
    let got: Vec<(&str, &str, &str, bool, bool)> = cases
        .iter()
        .map(|c| {
            (
                c.pattern.as_str(),
                c.flags.as_str(),
                c.subject.as_str(),
                c.want,
                c.u_added,
            )
        })
        .collect();
    assert_eq!(
        got,
        [
            ("(a)\\1", "u", "aa", true, false),
            ("(a)\\1", "u", "ab", false, false),
            ("(a)\\1", "u", "ab", false, false),
            ("(a)\\1", "u", "ab", false, false),
            ("(a)\\1", "u", "aa", true, false),
            ("(a)\\1", "u", "aa", true, false),
            ("a\\1", "u", "aa", true, false),
            ("a", "u", "b", false, false),
            ("a", "iu", "A", true, false),
            ("(a)\\1", "u", "aa", true, true),
        ]
    );
    let want: BTreeMap<&str, usize> = [
        (HOST_RECEIVER, 1),
        (HOST_LAST_INDEX, 1),
        (NOT_U, 1),
        (HOST_USE, 2),
        (HOST_SUBJECT, 1),
    ]
    .into_iter()
    .collect();
    assert_eq!(out, want);
}
