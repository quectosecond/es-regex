//! `ucd-gen`: generates es-regex's Unicode tables, `src/unicode/tables.rs`,
//! from the pinned Unicode Character Database files under
//! `data/ucd/17.0.0/` (`tools/fetch_ucd.sh`), checking at every code point
//! that every table decodes to what it parsed (`gen.rs`).
//!
//! ```text
//! cargo run --release --manifest-path tools/ucd-gen/Cargo.toml            # write the file
//! cargo run --release --manifest-path tools/ucd-gen/Cargo.toml -- --check # compare only
//! ```
//!
//! Run in the build container, from anywhere: the paths are the checkout's.
//! `--check` exits with status 1 if the committed file differs from what
//! the files give. The output is reproducible byte for byte: the same files
//! give the same source.

extern crate alloc;

// The engine's own encoding and its `\s` set, so that the checks decode
// with the engine's code and compare with the engine's set.
#[allow(dead_code)]
#[path = "../../../src/unicode/codec.rs"]
mod codec;
#[path = "../../../src/set.rs"]
mod set;

mod gen;

use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

fn main() -> ExitCode {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let data = root.join("data/ucd").join(gen::UNICODE_VERSION);
    let out = root.join("src/unicode/tables.rs");
    let check = match env::args().nth(1).as_deref() {
        None => false,
        Some("--check") => true,
        Some(a) => {
            eprintln!("ucd-gen: unknown argument {a:?}; the only one is --check");
            return ExitCode::from(2);
        }
    };
    let g = match gen::generate(&data, set::SPACE) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("ucd-gen: {e}");
            return ExitCode::FAILURE;
        }
    };
    print!("{}", g.report);
    println!("source: {} bytes", g.source.len());
    if check {
        let old = fs::read_to_string(&out).unwrap_or_default();
        if old != g.source {
            eprintln!("ucd-gen: {} is stale: regenerate it", out.display());
            return ExitCode::FAILURE;
        }
        println!("{} is up to date", out.display());
    } else {
        if let Err(e) = fs::write(&out, &g.source) {
            eprintln!("ucd-gen: {}: {e}", out.display());
            return ExitCode::FAILURE;
        }
        println!("wrote {}", out.display());
    }
    ExitCode::SUCCESS
}
