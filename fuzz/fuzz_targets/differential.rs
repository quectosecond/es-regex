//! `differential`: a small pattern, generated from the input's bytes or
//! written in it (`src/lib.rs` says how an input is read), with a few
//! subjects of at most 24 code points. Every rung the pattern gets (L0 if a
//! shape applies, L1 if its DFA is built, L3 always, and the plan's choice;
//! for a pattern with lookarounds, each pass and the main pass on L1 where
//! built, against L3 row by row) agrees with every other and with the
//! reference matcher (ECMA-262 §22.2.2 transcribed, `src/reference.rs`)
//! wherever the reference decides within its fuel; for a pattern with
//! backreferences in the bounded class, every rung of its product (one
//! input in two that enables backreferences writes the class: groups in no
//! quantifier and no lookaround, of finite small languages). A pattern
//! the engine refuses as a backreference outside the class (never one the
//! generator wrote in the class, which only a limit may refuse) runs on the
//! reference alone, checked for no panic; one both refuse is refused for
//! the same reason.
//! Everything runs on one long-lived thread with a large stack, as the
//! reference's recursion needs, fed each input over a channel.
#![no_main]

use es_regex_fuzz::{decode, differential, on_big_stack, Spec};
use libfuzzer_sys::fuzz_target;

const SPEC: Spec = Spec {
    lookaround: 0b0011,
    backreference: 0b1100,
    class_only: false,
    max_count: 4,
    terms: 12,
    subject_len: 24,
    subjects: 4,
    repeated: false,
};

fuzz_target!(|data: &[u8]| {
    let Some(case) = decode(data, SPEC) else {
        return;
    };
    on_big_stack(move || differential(&case));
});
