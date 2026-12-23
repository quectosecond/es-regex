//! The test harness shared by the integration tests in `tests/` (`mod
//! common;`) and by the crate's own differential tests
//! (`src/differential.rs`, `src/node_differential.rs`), which include this
//! module by path: they need the reference matcher, which is compiled for
//! the crate's own tests only. Each user takes what it needs.
//!
//! The code names the crate `es_regex` and imports `std`'s prelude, so that
//! it compiles in both places (the crate is `no_std` outside its tests).

#![allow(dead_code)]

pub mod gen;
pub mod json;
pub mod node;
pub mod test262;

/// Runs `f` on a thread with a 256 MiB stack, as every caller of the
/// reference matcher must (its recursion is the specification's), and
/// returns its result, re-raising its panic.
pub fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    match std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("spawn a thread")
        .join()
    {
        Ok(v) => v,
        Err(e) => std::panic::resume_unwind(e),
    }
}

/// Whether the environment requires the downloaded data
/// (`ES_REGEX_REQUIRE_DATA=1`): test262, the JSON-Schema-Test-Suite and
/// the Unicode Character Database under `data/`.
pub fn data_required() -> bool {
    std::env::var_os("ES_REGEX_REQUIRE_DATA").is_some_and(|v| v == "1")
}

/// Reports data that is not there: a failure if
/// `ES_REGEX_REQUIRE_DATA=1` is set, so that a run meant to check against
/// the data cannot pass without it; otherwise a note, and the caller skips.
pub fn data_missing(note: &str) {
    assert!(
        !data_required(),
        "{note}; ES_REGEX_REQUIRE_DATA=1 requires the data"
    );
    std::println!("{note} (set ES_REGEX_REQUIRE_DATA=1 to make this a failure)");
}
