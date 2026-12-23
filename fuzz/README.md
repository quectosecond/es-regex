# Fuzzing es-regex

Coverage-guided fuzzing with LLVM's libFuzzer, through `libfuzzer-sys`
(`PLAN.md`, "Testing"; C1). This is a separate package with its own empty
`[workspace]` and lock file: es-regex's own build still has no dependencies,
and nothing here is built by `cargo test` at the repository root.

There is no `cargo-fuzz`, as in smalti-json: it is a convenience wrapper
that would add a large crate tree to set a handful of rustc flags, and
`tools/fuzz.sh` sets those flags itself (its header says where each comes
from).

## Dependencies

`tools/fetch_fuzz_deps.sh` downloads seven crates, pinned by version and
sha256, on the host, and unpacks them into `../vendor/fuzz/`, which
`.cargo/config.toml` makes the only source; `Cargo.lock` pins the same
versions. Nothing is fetched at build time, and none of it is committed.

| crate | why | runs code at build time | licence |
|---|---|---|---|
| libfuzzer-sys 0.4.13 | libFuzzer itself | build script: compiles libFuzzer's C++ with cc | (MIT OR Apache-2.0) AND NCSA |
| arbitrary 1.5.0 | libfuzzer-sys's API; its `Unstructured` reads the generator's choices (`derive` off) | no | MIT OR Apache-2.0 |
| cc 1.8.0 | libfuzzer-sys's build | no (a build-time library) | MIT OR Apache-2.0 |
| find-msvc-tools 0.1.14 | cc; MSVC only | no | MIT OR Apache-2.0 |
| jobserver 0.1.32 | cc's `parallel` feature | no | MIT OR Apache-2.0 |
| libc 0.2.190 | jobserver, cc | build script: cfg probing | MIT OR Apache-2.0 |
| shlex 2.0.1 | cc | no | MIT OR Apache-2.0 |

The licences are those the crates' `Cargo.toml` files state; NCSA is LLVM's
licence for the libFuzzer sources libfuzzer-sys bundles. The harness has no
`unsafe` code, and es-regex none.

## Running

```bash
tools/fetch_fuzz_deps.sh       # once, on the host, not in a container
tools/fuzz.sh build            # every target
tools/fuzz.sh seed             # the starting corpus, from the test suites' patterns
tools/fuzz.sh run parse        # 60 seconds, one job, one worker
tools/fuzz.sh run differential -max_total_time=600 -seed=1
tools/fuzz.sh replay bound fuzz/corpus/bound
tools/fuzz.sh tmin parse fuzz/artifacts/parse/crash-...
tools/fuzz.sh cmin differential
```

Everything runs through `tools/runner.sh` (in the container
`ES_REGEX_CONTAINER` names, or on the machine; `AGENTS.md`) under
`nice -n 19`, each command inside the machine lock (`LOCK`;
`tools/fuzz.sh`'s header says which), in one target directory,
`fuzz/target/`. The build is a release build with
debug assertions and overflow checks, for es-regex too, with cargo-fuzz
0.13.2's instrumentation flags and no sanitizer, and with two cfgs of
es-regex's own that no default build sets:

- `es_regex_reference` compiles the reference matcher (`src/reference.rs`,
  ECMA-262 2026 §22.2.2 transcribed) into the library, re-exported
  doc-hidden as `es_regex::Reference`;
- `es_regex_fuzzing` compiles `src/fuzzing.rs`, re-exported doc-hidden as
  `es_regex::Rungs`: every rung of a compiled pattern one by one (L0 if a
  shape applies, L1 if its DFA fits the budget, L3 always), with L3's and
  L1's step counters, the pattern's expanded size E, the NFA's length and
  the DFA's size.

`run`'s defaults are `-jobs=1 -workers=1 -max_total_time=60` (`FUZZ_SECONDS`
changes the time), `-timeout=10`, `-max_len` 4096 for `parse` and 1024 for
the others, and `-dict=regex.dict` (the syntax's tokens); options given
after the target come later and win.

## Targets

| target | input | property |
|---|---|---|
| `parse` | any bytes; a pattern where UTF-8 | `Regex::new` never panics; a refusal's span lies inside the pattern on character boundaries, and the error displays; `m` and `s` change no syntax verdict (a refusal by a limit may differ: they change what `.`, `^` and `$` compile to); limits well under the defaults (and a DFA budget of 6 states) refuse only by a limit or for the defaults' reason, never accept what the defaults refuse, and never change a match verdict; on an accepted pattern (with and without `ms`) every rung that applies agrees with L3 within the step bounds on five strings derived from the pattern |
| `differential` | a pattern generated from the bytes, or written in them (`src/lib.rs`), with up to 4 subjects of at most 24 code points | every rung (L0 if a shape applies, L1 if built, L3, and the plan's choice; for a pattern with lookarounds, each pass and the main pass on L1 where built, and the boundary-0 shortcut, against L3 row by row) agrees with every other and with the reference matcher wherever the reference decides within 50,000 Matcher calls, for a pattern with backreferences in the bounded class every rung of its product (one input in two that enables backreferences writes the class); a pattern the engine refuses as a backreference outside the class or by a limit runs on the reference alone, for no panic; a pattern both refuse is refused for the same parser error. Runs on one long-lived thread with a 256 MiB stack (reserved, not touched), as the reference's recursion needs, fed each input over a channel (a thread spawned per input held a worker to about 60 executions a second) |
| `bound` | patterns with counts up to 24 and nested quantifiers, and lookarounds and backreferences of the bounded class when a knob says so, generated or written, with up to 3 subjects of at most 256 code points, a chunk repeated | the worst-case guarantee (`ARCHITECTURE.md`): L3 within 4·(k+1)·(E+1)·(n+1) steps with k lookarounds (their passes counted; E the product's for a pattern with backreferences) and L1 within n+1 table steps on n code points, a lookaround plan entirely on L1 within (k+1)·(n+1), the NFA within 2·E instructions, every built DFA passing its validator and within the budget, which the input picks from the default down to 2 states (a pattern's lookaround DFAs share its bytes); every rung gives L3's verdict |

**Inputs.** `differential` and `bound` read the first byte as a mode (bit 0:
raw or generated), the flags `m` and `s` (bits 1 and 2), and knobs (bits 3
to 7: lookarounds and backreferences for `differential`, the DFA budget and
lookarounds with backreferences of the class for `bound`). A raw input is the pattern's text up to the first
NUL byte, then subjects separated by NUL bytes; a generated one drives the
generator in `src/lib.rs`, an ECMAScript `u`-mode pattern generator of the
project's own
whose every choice is read from the bytes, so that libFuzzer's mutations
change a pattern's structure. Since stage E5 it also writes `\p{...}` and
`\P{...}`, `(?i:...)` and `(?-i:...)`, and knob bit 4 sets the `i` flag.

## Corpus and findings

- `tools/fuzz.sh seed` builds `seedgen` (`src/bin/seedgen.rs`, without
  instrumentation, in `fuzz/target-tools/`), which writes the patterns of
  `tests/common/gen.rs` (fixed seeds), test262's `u`-mode patterns as
  `tests/common/test262.rs` harvests them, and the JSON-Schema-Test-Suite's
  `pattern` and `patternProperties` patterns, each as text (`parse`) and in
  the raw form with subjects over its own characters (`differential`,
  `bound`); each target keeps those that add coverage (`-merge=1`).
- `corpus/<target>/` (not committed, since it grows from third-party
  patterns): the working corpus. `tools/fuzz.sh cmin <target>` minimises it.
- A crash lands in `artifacts/<target>/`. Minimise it with
  `tools/fuzz.sh tmin <target> <file>`, replay inputs once with
  `tools/fuzz.sh replay <target> <file-or-dir>...`, and turn it into a
  regression test in `src/`.
- Logs: `logs/<target>-<time>.log`, libFuzzer's whole output.
