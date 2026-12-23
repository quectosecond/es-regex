//! test262's RegExp tests as the oracle for **syntax** under the `u` flag:
//! which patterns ECMA-262 accepts and which it refuses.
//!
//! Reads `data/test262/` (fetched by `tools/fetch_test262.sh`; the test
//! prints a note and passes when it is absent) and walks its `test/`
//! directory. A small JavaScript lexer of this file's own (no
//! dependencies) finds, in each test file, the cases it can decide without
//! a JavaScript host:
//! - (a) a negative test (`negative: phase: parse, type: SyntaxError`)
//!   whose whole body is one regular-expression literal with the `u` flag
//!   (and not `v`): the engine must refuse its pattern;
//! - (b) in a positive test, every regular-expression literal with the `u`
//!   flag (the file would not parse if one were invalid), and every
//!   `RegExp(...)` or `new RegExp(...)` (and Annex B's `.compile(...)`) call
//!   whose two arguments are string literals, flags with `u`, outside any
//!   `assert.throws`: the engine must accept the pattern;
//! - (c) such a call alone inside `assert.throws(SyntaxError, ...)`: the
//!   engine must refuse it.
//!
//! The flags `m` and `s` become [`Options`]; `i`, `g`, `y` and `d` do not
//! bear on syntax (the grammar's only parameters are UnicodeMode,
//! UnicodeSetsMode and NamedCaptureGroups), and `i` is dropped (the V8
//! differential tests match with it). A pattern refused by a limit
//! ([`ErrorKind::is_limit`]) is counted apart: neither a pass nor a
//! failure, in every family. Everything else
//! the extractor cannot decide is skipped and counted by reason: not `u`
//! mode, a call whose arguments are not literals, a body it cannot read, a
//! `/` after `)` that the lexer reads as a division where a literal could
//! start.
//!
//! test262's ES2025 syntax tests (modifiers, duplicate named groups) are
//! mostly written without `u`. The files of [`U_INVARIANT`], each read at
//! the pinned commit, have a verdict that does not depend on `u`, so their
//! patterns are decided again with `u` added, and counted in rows of their
//! own.
//!
//! `tests/test262/skips.txt` lists the decided cases expected to fail, one
//! `path [pattern] # reason` per line. The test fails if a case not listed
//! fails, if a listed case does not fail, or if an entry matches no case;
//! and if the counts, by family and by skip reason, differ from those
//! pinned in [`PINNED`] and [`PINNED_SKIPS`] for the commit in
//! [`PINNED_COMMIT`], so that it cannot pass by deciding fewer cases. Run
//! with `cargo test --release --test test262_syntax -- --nocapture` to see
//! the table of counts.
//!
//! [`ErrorKind::is_limit`]: es_regex::ErrorKind::is_limit
//!
//! The lexer and the extractor are in `tests/common/test262.rs`, shared
//! with the differential tests against V8, which match the same patterns,
//! and with `tests/test262_match.rs`, which runs the match assertions. A
//! pattern refused as a backreference outside the bounded class
//! ([`ErrorKind::Backreference`]) counts as accepted here: that refusal
//! comes only after the whole pattern has been parsed and lowered, so it
//! says the pattern is valid; such refusals are counted by condition.
//!
//! [`ErrorKind::Backreference`]: es_regex::ErrorKind::Backreference

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use common::test262::{
    escape, extract, files, lex, options_of, root, u_invariant, Family, Tok, U_INVARIANT,
};
use es_regex::Regex;

struct Skip {
    path: String,
    pattern: String,
    reason: String,
    used: bool,
}

fn load_skips() -> Vec<Skip> {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/test262/skips.txt");
    let text = fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let (path, rest) = l
                .split_once(" [")
                .unwrap_or_else(|| panic!("skips.txt: `path [pattern] # reason`: {l:?}"));
            let (pattern, reason) = rest
                .rsplit_once("] # ")
                .unwrap_or_else(|| panic!("skips.txt: `path [pattern] # reason`: {l:?}"));
            Skip {
                path: path.into(),
                pattern: pattern.into(),
                reason: reason.into(),
                used: false,
            }
        })
        .collect()
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Counts {
    /// Cases with a verdict: accepted or refused, other than by a
    /// limit.
    decided: usize,
    passed: usize,
    /// Failures listed in `skips.txt`.
    failed_listed: usize,
    /// Refused by a limit of `Options`: no verdict either, never a pass.
    limit: usize,
}

/// The test262 commit the counts below were taken at (`data/test262/COMMIT`).
const PINNED_COMMIT: &str = "e4fbf57745c6aae3d1f12f181ecef78b1665d812";

/// The counts at [`PINNED_COMMIT`], by family and by whether `u` was added
/// ([`U_INVARIANT`]). The test fails if any differs, so that it cannot pass
/// by deciding fewer cases (a lexer or extractor change that drops cases, a
/// directory not walked): a change that moves them on purpose (a feature
/// that turns refusals into verdicts, a new limit, a new extractor rule)
/// updates them here, in the same change. Since stage E7, six positive
/// cases are refused by a limit: groups of `.` or `\w`-like sets read by a
/// backreference, whose strings pass `Options::max_backref_values`
/// (`(?<b>.).\k<b>`).
const PINNED: &[((Family, bool), Counts)] = &[
    (
        (Family::Negative, false),
        Counts {
            decided: 199,
            passed: 199,
            failed_listed: 0,
            limit: 0,
        },
    ),
    (
        (Family::Negative, true),
        Counts {
            decided: 80,
            passed: 80,
            failed_listed: 0,
            limit: 0,
        },
    ),
    (
        (Family::Positive, false),
        Counts {
            decided: 3778,
            passed: 3778,
            failed_listed: 0,
            limit: 6,
        },
    ),
    (
        (Family::Positive, true),
        Counts {
            decided: 238,
            passed: 238,
            failed_listed: 0,
            limit: 0,
        },
    ),
    (
        (Family::Throws, false),
        Counts {
            decided: 146,
            passed: 146,
            failed_listed: 0,
            limit: 0,
        },
    ),
    (
        (Family::Throws, true),
        Counts {
            decided: 73,
            passed: 73,
            failed_listed: 0,
            limit: 0,
        },
    ),
];

/// The skips at [`PINNED_COMMIT`], by reason, pinned for the same reason.
const PINNED_SKIPS: &[(&str, usize)] = &[
    (
        "RegExp call whose arguments are not two string literals",
        151,
    ),
    (
        "invalid flags (an error of the literal or call, not the pattern)",
        16,
    ),
    (
        "negative test the lexer cannot read (an error of the JavaScript source)",
        16,
    ),
    ("negative test whose body is not one regex literal", 3),
    ("not u mode", 1299),
    (
        "string literal with a lone surrogate or a legacy octal escape",
        1,
    ),
    ("v mode", 197),
];

#[test]
fn test262_syntax() {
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
        "data/test262 is not the pinned commit; the counts are pinned to it"
    );
    let files = files(&base);
    // The refusals that follow parsing and lowering, a backreference
    // outside the bounded class: the pattern is valid. By condition.
    let mut accepted_refused: BTreeMap<String, usize> = BTreeMap::new();

    let mut skips = load_skips();
    let mut skipped: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut counts: BTreeMap<(Family, bool), Counts> = BTreeMap::new();
    let mut limits: BTreeMap<String, usize> = BTreeMap::new();
    let mut u_files = vec![0usize; U_INVARIANT.len()];
    let mut with_i = 0;
    let mut unexpected = Vec::new();
    for f in &files {
        let rel = f
            .strip_prefix(&base)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        for (n, (prefix, _, _)) in u_files.iter_mut().zip(U_INVARIANT) {
            if rel.starts_with(prefix) {
                *n += 1;
            }
        }
        let src = fs::read_to_string(f).unwrap_or_else(|e| panic!("{rel}: {e}"));
        for case in extract(&rel, &src, &mut skipped) {
            let opts = options_of(&case.flags).unwrap();
            let c = counts.entry((case.family, case.u_added)).or_default();
            let result = match Regex::with_options(&case.pattern, &opts) {
                Err(e) if e.kind().is_backreference() => {
                    *accepted_refused
                        .entry(format!("{:?}", e.kind()))
                        .or_default() += 1;
                    Ok(())
                }
                r => r.map(drop),
            };
            let listed = skips
                .iter_mut()
                .find(|s| s.path == case.path && s.pattern == escape(&case.pattern));
            if let Err(e) = &result {
                let k = e.kind();
                if k.is_limit() {
                    c.limit += 1;
                    *limits.entry(format!("{k:?}")).or_default() += 1;
                    if let Some(s) = listed {
                        s.used = true;
                        unexpected.push(format!(
                            "{} [{}]: listed in skips.txt but refused without a verdict ({e})",
                            case.path,
                            escape(&case.pattern)
                        ));
                    }
                    continue;
                }
            }
            c.decided += 1;
            if case.flags.contains('i') {
                with_i += 1;
            }
            let want_accept = case.family == Family::Positive;
            let pass = result.is_ok() == want_accept;
            match (pass, listed) {
                (true, None) => c.passed += 1,
                (true, Some(s)) => {
                    s.used = true;
                    c.passed += 1;
                    unexpected.push(format!(
                        "{} [{}]: listed in skips.txt ({}) but passes",
                        case.path, s.pattern, s.reason
                    ));
                }
                (false, Some(s)) => {
                    s.used = true;
                    c.failed_listed += 1;
                }
                (false, None) => unexpected.push(match &result {
                    Ok(_) => format!(
                        "{} [{}] /{}: accepted, but test262 refuses it",
                        case.path,
                        escape(&case.pattern),
                        case.flags
                    ),
                    Err(e) => format!(
                        "{} [{}] /{}: refused, but test262 accepts it: {e}",
                        case.path,
                        escape(&case.pattern),
                        case.flags
                    ),
                }),
            }
        }
    }
    for s in skips.iter().filter(|s| !s.used) {
        unexpected.push(format!(
            "skips.txt entry matches no case: {} [{}] # {}",
            s.path, s.pattern, s.reason
        ));
    }
    for (n, (prefix, want, _)) in u_files.iter().zip(U_INVARIANT) {
        if n != want {
            unexpected.push(format!(
                "U_INVARIANT prefix {prefix} matches {n} files, not {want}: read the new ones"
            ));
        }
    }

    println!(
        "test262 {}: {} files under test/",
        commit.trim(),
        files.len()
    );
    println!(
        "{:<62} {:>7} {:>7} {:>7} {:>7}",
        "family", "decided", "passed", "listed", "limit"
    );
    let mut total = Counts::default();
    for (&(fam, u_added), c) in &counts {
        let name = if u_added {
            format!("{} [u added]", fam.name())
        } else {
            fam.name().to_string()
        };
        println!(
            "{:<62} {:>7} {:>7} {:>7} {:>7}",
            name, c.decided, c.passed, c.failed_listed, c.limit
        );
        total.decided += c.decided;
        total.passed += c.passed;
        total.failed_listed += c.failed_listed;
        total.limit += c.limit;
    }
    println!(
        "{:<62} {:>7} {:>7} {:>7} {:>7}",
        "total", total.decided, total.passed, total.failed_listed, total.limit
    );
    println!("decided with the i flag dropped (it does not bear on syntax): {with_i}");
    println!("accepted, refused as a backreference outside the bounded class:");
    for (k, n) in &accepted_refused {
        println!("  {n:>6}  {k}");
    }
    println!("refused by a limit:");
    for (k, n) in &limits {
        println!("  {n:>6}  {k}");
    }
    println!("skipped, by reason:");
    for (r, n) in &skipped {
        println!("  {n:>6}  {r}");
    }
    // The pinned counts, printed as they would be written above.
    let got: Vec<((Family, bool), Counts)> = counts.iter().map(|(&k, &c)| (k, c)).collect();
    let got_skips: Vec<(&str, usize)> = skipped.iter().map(|(&r, &n)| (r, n)).collect();
    if got != PINNED || got_skips != PINNED_SKIPS {
        println!("counts differ from the pinned ones; now:");
        for ((fam, u_added), c) in &got {
            println!(
                "    ((Family::{fam:?}, {u_added}), Counts {{ decided: {}, passed: {}, \
                 failed_listed: {}, limit: {} }}),",
                c.decided, c.passed, c.failed_listed, c.limit
            );
        }
        for (r, n) in &got_skips {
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

#[test]
fn lexer() {
    // A string holding a surrogate pair as two escapes, built from pieces so
    // that this source keeps the escape text.
    let pair = ["'", "\\", "uD83D", "\\", "uDE00", "'"].concat();
    let src = [
        r#"var x = /a\/[/]b/gu; y = 4 / 2 / 1; "\u{1F600}\x41\n"; "#,
        &pair,
    ]
    .concat();
    let (t, ambiguous) = lex(&src).unwrap();
    assert_eq!(ambiguous, 0);
    assert!(t.contains(&Tok::Regex {
        body: r"a\/[/]b".into(),
        flags: "gu".into()
    }));
    assert_eq!(
        t.iter().filter(|t| matches!(t, Tok::Regex { .. })).count(),
        1
    );
    assert!(t.contains(&Tok::Str(Some("\u{1F600}A\n".into()))));
    assert_eq!(t.last(), Some(&Tok::Str(Some("\u{1F600}".into()))));
    let lone = ["\"", "\\", "uD800", "\""].concat();
    assert!(lex(&lone).unwrap().0.contains(&Tok::Str(None)));
    assert!(lex("/a\n/").is_err());
    // A `/` after `)` is a division, and counted when a literal could start
    // there; a plain division is not.
    let (t, ambiguous) = lex("if (x) /a/u.test(s); z = (a) / b;").unwrap();
    assert_eq!(ambiguous, 1);
    assert!(!t.iter().any(|t| matches!(t, Tok::Regex { .. })));
    assert_eq!(lex("z = (a) / b / c;").unwrap().1, 1);
    assert_eq!(lex("z = (a) / b;\nw = c / d;").unwrap().1, 0);
    assert_eq!(escape("a\nb\u{2028}"), "a\\u{A}b\\u{2028}");
    // `i` does not bear on syntax and is never an option; `m` and `s` are.
    assert_eq!(options_of("giu").map(|o| o.ignore_case), Ok(false));
    assert_eq!(options_of("mu").map(|o| o.multiline), Ok(true));
    assert_eq!(options_of("su").map(|o| o.dot_all), Ok(true));
    assert!(options_of("uu").is_err() && options_of("uv").is_err() && options_of("g").is_err());
    assert!(u_invariant(
        "test/built-ins/RegExp/early-err-modifiers-other-code-point-d.js"
    ));
    assert!(!u_invariant(
        "test/built-ins/RegExp/unicode_restricted_brackets.js"
    ));
}
