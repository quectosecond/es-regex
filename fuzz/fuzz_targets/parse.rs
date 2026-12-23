//! `parse`: any input, as a pattern where it is UTF-8. `Regex::new` never
//! panics; a refusal's span lies inside the pattern on character
//! boundaries; the syntax verdict does not depend on the flags `m` and `s`
//! (a refusal by a limit may: they change what `.`, `^` and `$` compile to);
//! tighter limits refuse only by a limit, or for the reason the default
//! limits give, and never change a verdict; and on an accepted pattern
//! every rung that applies agrees with L3 within its step bound on a few
//! strings derived from the pattern.
#![no_main]

use es_regex::{Options, Regex};
use es_regex_fuzz::{check_rungs, check_span, Case};
use libfuzzer_sys::fuzz_target;

/// The longest derived string, in code points.
const DERIVED: usize = 64;

/// Limits well under the defaults (every one no larger), and a DFA budget
/// that sends most patterns to L3.
fn tight() -> Options {
    let mut o = Options::new();
    o.max_pattern_len = 4096;
    o.max_nesting_depth = 16;
    o.max_groups = 8;
    o.max_expanded_size = 2_000;
    o.max_lookarounds = 2;
    o.max_set_ranges = 64;
    o.max_dfa_states = 6;
    o.max_dfa_bytes = 512;
    o.max_backref_values = 16;
    o.max_backref_work = 4_096;
    o.max_backref_product = 1_000;
    o
}

/// Strings made from the pattern: the empty one, the pattern itself, its
/// characters that are not syntax, those twice, and a fixed one.
fn derived(p: &str) -> Vec<String> {
    let cut = |s: &str| s.chars().take(DERIVED).collect::<String>();
    let plain: String = p
        .chars()
        .filter(|c| !"\\^$.*+?()[]{}|".contains(*c))
        .collect();
    vec![
        String::new(),
        cut(p),
        cut(&plain),
        cut(&[plain.as_str(), plain.as_str()].concat()),
        "a1 _-\nb\u{E9}\u{10400}".to_string(),
    ]
}

fuzz_target!(|data: &[u8]| {
    let Ok(p) = std::str::from_utf8(data) else {
        return;
    };
    let default = Options::new();
    let a = Regex::with_options(p, &default);
    let mut ms = Options::new();
    ms.multiline = true;
    ms.dot_all = true;
    let b = Regex::with_options(p, &ms);
    let tight = tight();
    let c = Regex::with_options(p, &tight);
    for r in [&a, &b, &c] {
        match r {
            Ok(regex) => {
                let _ = format!("{regex:?}");
            }
            Err(e) => check_span(p, e),
        }
    }
    // The flags `m` and `s` change no syntax verdict. They do change what
    // `.`, `^` and `$` compile to, and so the work charged against the
    // limits: where either side is refused by a limit, the two may differ
    // (another limit, another span, or a refusal against an acceptance).
    match (&a, &b) {
        (Ok(_), Ok(_)) => {}
        (Err(x), _) if x.kind().is_limit() => {}
        (_, Err(y)) if y.kind().is_limit() => {}
        (Err(x), Err(y)) => assert_eq!(x, y, "{p:?}: `ms` changed the refusal"),
        _ => panic!(
            "{p:?}: `ms` changed the verdict: {:?} against {:?}",
            a.as_ref().err(),
            b.as_ref().err()
        ),
    }
    // Tighter limits: a refusal by a limit, or the default's own refusal.
    match (&a, &c) {
        (_, Err(y)) if y.kind().is_limit() => {}
        (Err(x), Err(y)) => assert_eq!(
            x.kind(),
            y.kind(),
            "{p:?}: tighter limits changed the refusal"
        ),
        (Ok(_), Ok(_)) => {}
        (Ok(_), Err(y)) => panic!("{p:?}: tighter limits refuse it, not by a limit: {y:?}"),
        (Err(x), Ok(_)) => panic!("{p:?}: tighter limits accept what the defaults refuse: {x:?}"),
    }
    let subjects = derived(p);
    let case = |multiline| Case {
        pattern: p.to_string(),
        multiline,
        dot_all: multiline,
        knobs: 0,
        class: false,
        subjects: Vec::new(),
    };
    if let Ok(regex) = &a {
        check_rungs(&case(false), regex, &default, &subjects, None);
        if let Ok(tight_regex) = &c {
            for s in &subjects {
                assert_eq!(
                    regex.is_match(s),
                    tight_regex.is_match(s),
                    "{p:?} on {s:?}: the default limits and tighter ones disagree"
                );
            }
        }
    }
    if let Ok(regex) = &b {
        check_rungs(&case(true), regex, &ms, &subjects, None);
    }
});
