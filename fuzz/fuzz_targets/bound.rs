//! `bound`: the worst-case guarantee as an oracle (`ARCHITECTURE.md`, "The
//! worst-case guarantee"). Patterns with counted repetition up to 24 and
//! nested quantifiers, and lookarounds and backreferences of the bounded
//! class (`ARCHITECTURE.md`, "Backreferences") when bit 3 of the knobs is set
//! (lookarounds nested, in counted repetitions; a backreference's product
//! bounded with E its expanded size), generated from the input's bytes or
//! written in it (`src/lib.rs`), against subjects of up to 256 code points
//! made of a chunk repeated. L3 takes at most 4·(k + 1)·(E + 1)·(n + 1)
//! steps on n code points with k lookarounds (their passes counted), L1 at
//! most n + 1 table steps, and a lookaround plan entirely on L1 at most
//! (k + 1)·(n + 1); the NFA has at most 2·E instructions; every DFA that is
//! built passes its validator and keeps within the budget, which the
//! input's knobs pick from the default down to two states (a pattern's
//! lookaround DFAs share its bytes); and every rung gives L3's verdict.
#![no_main]

use es_regex::Regex;
use es_regex_fuzz::{check_rungs, check_span, decode, Spec};
use libfuzzer_sys::fuzz_target;

const SPEC: Spec = Spec {
    lookaround: 0b1000,
    backreference: 0b1000,
    class_only: true,
    max_count: 24,
    terms: 16,
    subject_len: 256,
    subjects: 3,
    repeated: true,
};

/// The DFA budgets the knobs pick from: (states, bytes).
const BUDGETS: [(u32, u32); 8] = [
    (2_048, 256 * 1024),
    (2_048, 256 * 1024),
    (2_048, 256 * 1024),
    (256, 16 * 1024),
    (64, 4096),
    (16, 1024),
    (4, 2048),
    (2, 256 * 1024),
];

/// Past this expanded size, times the lookarounds plus one, the subjects
/// are cut to 64 code points, so that a run stays under a second.
const LARGE: u64 = 20_000;

fuzz_target!(|data: &[u8]| {
    let Some(case) = decode(data, SPEC) else {
        return;
    };
    let mut o = case.options();
    let (states, bytes) = BUDGETS[usize::from(case.knobs & 7)];
    o.max_dfa_states = states;
    o.max_dfa_bytes = bytes;
    let regex = match Regex::with_options(&case.pattern, &o) {
        Ok(r) => r,
        Err(e) => {
            check_span(&case.pattern, &e);
            return;
        }
    };
    let rungs = es_regex::Rungs::new(&regex, &o);
    let large = rungs.expanded_size() * (rungs.lookarounds() + 1) > LARGE;
    let subjects: Vec<String> = if large {
        case.subjects
            .iter()
            .map(|s| s.chars().take(64).collect())
            .collect()
    } else {
        case.subjects.clone()
    };
    check_rungs(&case, &regex, &o, &subjects, None);
});
