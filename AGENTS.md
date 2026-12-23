# Working on es-regex

An ECMA-262 regular-expression engine in safe Rust, written for JSON
Schema's `pattern` and `patternProperties`: matching ECMA-262's pattern
syntax and semantics directly (lookaround, backreferences, Unicode property
escapes, the `u` flag), with no translation into another dialect, and at
automaton speed. Its first user is the JSON Schema validator it was written
for, json-schema-check, where it replaced regex-lite behind `ecma::Pattern`,
the one type through which that validator matches patterns. It is a project
of its own, with its own plan and rules (Decisions 2026-11-07 and
2026-12-04, `PLAN.md`); its goals and its way of judging a change are
adopted from smalti-json's, and credited where they are used.

`PLAN.md` says where things stand and what comes next; `ARCHITECTURE.md`
sets out the design and why the alternatives were set aside;
`docs/PRIOR-ART.md` is the literature review both rest on.

## Building and testing

The crate has no dependencies, and `rust-toolchain.toml` pins the compiler,
so these run as they are on any machine with `rustup`:

```bash
cargo test --release
cargo clippy --release --all-targets                       # zero warnings
cargo build --lib --release --target thumbv7em-none-eabi   # the no_std check
cargo fmt --check
```

These are a merge's checks, with `cargo fmt --check` in `fuzz/` and
`tools/ucd-gen/` too, and the generator's `--check` (the committed Unicode
tables equal what the pinned files give). The tests read the downloaded
data when it is present (test262, the JSON-Schema-Test-Suite, the UCD;
`tools/fetch_*.sh`) and print a note when it is not, and
`ES_REGEX_REQUIRE_DATA=1` makes its absence a failure; the differential
suite against V8 runs when a `node` with the pinned Node.js's V8 is on
PATH, and `ES_REGEX_REQUIRE_NODE=1` makes its absence a failure. A merge's run sets
both where the data and Node.js are installed.

**Fuzzing** is coverage-guided, with libFuzzer through `libfuzzer-sys` only
(no cargo-fuzz), in the crate `fuzz/` of its own, driven by
`tools/fuzz.sh` (`fuzz/README.md`). A change to a matcher or the parser
is fuzzed before it merges, once the machine is free for it.

**The proof** (goal 3; `docs/VERIFICATION.md`): Verus, pinned like a
compiler, run by `tools/verus.sh`. A change to the code the proof covers
(the matching loops, `Regex::is_match`, `Dfa::check`, `Nfa::check`, the
parser, construction, P3b, and the agreement of the DFA and of L3 with
their NFA, P4)
merges only if `tools/verus.sh proof` verifies it and catches every
control; a change to the NFA's specification (`src/lang.rs`) states its
reason in `docs/VERIFICATION.md` (`PLAN.md`, Decisions, 2026-11-14,
2026-11-30, 2026-12-02 and 2026-12-03).

**The toolchain** is pinned to **1.98.1**, so that every build and every
measurement names its compiler. A move is a scheduled round of its own
(re-measure, re-tune), never by `rustup update` (`PLAN.md`, Decisions,
2026-12-04).

**Containers and the lock (optional).** The maintainer runs every build,
test and script in a rootless container rather than on the host, because
build scripts, proc-macros and vendored sources execute code at build time.
`tools/bench.sh`, `tools/fuzz.sh`, `tools/verus.sh` and
`tools/fetch_node.sh` run their builds and processes through
`tools/runner.sh`: in the podman container `ES_REGEX_CONTAINER` names, which
mounts the directory `ES_REGEX_MOUNT` gives, or, with neither set, directly
on the machine; every build and timed run holds the machine lock, the file
`LOCK` names (by default `bench/out/machine.lock` in the main checkout,
which its worktrees share); the three may be set in the environment or in
an untracked `tools/runner.local`. The fetch scripts run on the host, never in a
container, and drop their files where a container reads them. A machine's
own rules live in an untracked `CLAUDE.local.md`. Without a container the
cargo commands above work as they are; the proof needs Verus set up as
`tools/verus.sh` and `docs/VERIFICATION.md` describe.

`tools/` holds tools that are not part of the engine, each a crate of its own
with no dependencies (`tools/pattern-census`, which counts the pattern
features JSON schemas use).

## Goals: fast, safe, proven, portable, correct, honest

**In plain words.** An ECMA-262 regex engine that is as fast as possible for
JSON Schema's use within these goals, safe, and proven so. They are
smalti-json's goals, in smalti-json's order, applied to a regex engine.

1. **Fast:** as fast as possible without giving up safety: speed is never
   bought with `unsafe` that goal 2 does not allow. The workload is JSON
   Schema's: does a pattern match anywhere in a short string, a pattern
   compiled once and matched many times. The yardsticks are regex-lite, the
   engine it replaces, and the `regex` crate, the engine `jsonschema` uses
   for every pattern it can (`PLAN.md`, "Measurement"). There is no target
   ratio; every gain counts.
2. **Safe:**
   - `#![forbid(unsafe_code)]` in the default build and no dependencies.
     `unsafe` only for a large measured gain with a machine-checked proof;
     it is proposed first, never slipped in.
   - **A bounded worst case.** Every pattern the engine accepts has a stated
     worst-case matching time (`ARCHITECTURE.md`, "The worst-case
     guarantee"), enforced by construction rather than by a timeout. No
     catastrophic backtracking: a pattern the guarantee cannot cover is
     refused at compile time with the reason, never matched slowly. Memory
     is bounded too: every automaton, cache and table has a size limit.
   - Patterns and strings are untrusted input: no input may make the engine
     panic, overflow, recurse without bound or allocate without bound.
3. **Proven:** required by 2. No `unsafe` exists, so nothing needs a proof
   yet. Long term, machine-checked proofs where feasible, in the order
   `PLAN.md` gives: panic-freedom and termination, then the worst-case
   bound, then agreement with a mechanised semantics of ECMA-262. A proof
   that exists gates every later change to the code it covers, as
   smalti-json's Verus proof gates its reader.
4. **Portable:** stable Rust on any target by default, `no_std` with
   `alloc`. Faster paths that need nightly or a particular target are
   opt-ins, switched by `--cfg` (set only by whoever builds the final
   binary), never by a Cargo feature, which any dependency could turn on for
   everyone. Never lean on today's hardware limits.
5. **Correct:** ECMA-262's semantics at a pinned edition (`PLAN.md`,
   "Semantics"), checked by test262's RegExp tests, the
   JSON-Schema-Test-Suite's pattern tests, differential testing against a
   reference engine, and coverage-guided fuzzing (`libfuzzer-sys` only, no
   cargo-fuzz). A wrong verdict is a bug; so is a pattern refused that the
   scope says is accepted.
6. **Honest:** measured claims only, pinned compilers and versions, negative
   results recorded, prior art respected and credited. Ideas are taken from
   other engines, never code. A public performance statement is relative to
   the benchmark set, machines, compilers and versions named in the same
   paragraph. Nothing goes public unless the maintainer decides.

**Decide by these goals** (as in smalti-json). Sessions and agents decide
questions the goals settle (rule edge cases, housekeeping) and record the
decision and its reason in `PLAN.md` or `METRICS.md`. They bring the
maintainer only what this file reserves to the maintainer: new `unsafe`,
dependencies, downloads, pin moves, floor breaks, API changes, changes to the
semantic scope, and anything outward-facing (the name, the licence,
publication). They bring as well real trade-offs between goals, and
questions about the goals themselves.

## Dependencies

**None.** Any crate, dev-dependencies included, needs the maintainer's
approval, stated first: the crates, the transitive tree, and anything that
runs at build time (build scripts, proc-macros). A zero-`unsafe` guarantee
means something only if it holds transitively, and the concern is supply
chain, not disk.

- **Crates that only test or measure against others** (reference engines for
  differential tests and benchmarks, `libfuzzer-sys` for fuzzing) live in
  crates of their own (`bench/`, `fuzz/`), as smalti-json's `fuzz/` does,
  never in the engine's `[dependencies]` or `[dev-dependencies]`. Each tree
  is approved before it is fetched, vendored by a fetch script, and built
  offline.

## Downloaded data and the network

- **Downloaded data is never committed** (`data/`, `vendor/`): test262,
  the Unicode Character Database, reference corpora.
- **The fetch scripts** (`tools/fetch_*.sh`, once they exist) pin every file
  by sha256, delete a file whose checksum differs and stop, and refuse to
  run inside a container.
- **Generated Unicode tables are committed**, as Rust source, generated by a
  Rust tool in `tools/` from the pinned UCD files, carrying the Unicode
  licence's notice. The generator's output is reproducible: regenerating
  from the same files gives the same bytes, which a test checks.
- **No network, ever,** at build, test or run time.

## Scope (approved by the maintainer, 2026-11-07)

`PLAN.md` ("Semantics", Decisions) holds it in full. In short:
ECMA-262's pattern grammar and semantics in `u` mode at the 2026 edition,
unanchored is-match; Annex B syntax refused with an error that says so;
modifiers bring `i`, `m` and `s`; backreferences only in the narrow class
that keeps the worst-case bound (`ARCHITECTURE.md`, "Backreferences"), the
rest refused with the reason; Unicode 17.0.0, pinned with test262; the `v`
flag later, as an opt-in.

## Licence

MIT OR Apache-2.0, as smalti-json (`LICENSE-MIT`, `LICENSE-APACHE`), and
Unicode-3.0 for the Unicode data in the generated tables
(`src/unicode/tables.rs`, which carries the licence's notice;
`LICENSE-UNICODE`): the manifest says `(MIT OR Apache-2.0) AND
Unicode-3.0`. The tables are regenerated only by `tools/ucd-gen` from the
pinned files, never edited by hand; a test fails if they are stale.

## How a change is judged

smalti-json's model (its AGENTS.md, "How a change is judged"), adopted
with the cells this engine's benchmark defines (`PLAN.md`, "Measurement"):
- **Correctness first:** a change that breaks a test, a conformance count
  or the differential agreement is not timed.
- **Medians, not bests:** three interleaved runs at least, read with their
  distribution; a single pair of runs cannot resolve a small claim.
- **Code layouts:** a change to a matching loop is A/B'd under at least two
  layouts (three for a claimed win), smalti-json's d16, f64 and l64, and
  under the next compiler (nightly, LLVM 23), unscored; a change that loses
  there beyond noise is winning on register-allocation luck and is rejected
  or reworked unless the maintainer decides otherwise.
- **Score, noise, floor:** the sum of `log(r)` over every cell before minus
  after, positive keeps the change; a change within a cell's A/A spread
  counts as zero; no cell may get more than 5% worse beyond noise without
  the maintainer's approval.
- **A held-out set**, chosen once by a recorded seed, is measured, never
  tuned on, never profiled for leads and never used to pick between
  variants.
- **An application decides its own integration:** the validator the engine
  was written for adopted it under that project's own rules (its score,
  floor and held-out guard), not under these.
- **Counters before explanations;** hypotheses are labelled as such.
  Removing instructions did nothing four separate times in smalti-json's
  record, while memory and layout behaviour gained most.
- **One machine, one run at a time:** timed runs and builds on a shared
  machine take that machine's lock (`LOCK`; a machine's local rules name
  the file when it is shared beyond this checkout).

## Effort levels

The "Effort" column of `PLAN.md`'s Sequence table is an instruction, not a
suggestion, as in smalti-json. **High** is the floor for all plan work.
- **Session below an item's level:** a session running at a lower reasoning
  effort than an item names does not work that item itself. It delegates the
  item to a fresh subagent started at that level; where the tool cannot set
  a subagent's effort, it asks the maintainer to raise its own instead.
- **Item needs the session's own context:** if the item cannot be handed off,
  for example because it depends on context only this conversation holds,
  the session stops and asks the maintainer to raise its effort first.
- **Session at or above an item's level:** works it directly.
- **Subagents:** they inherit these rules; tell them so in the brief.

How a given tool does this (which subagents take an effort setting, how a
session's own effort is raised) lives in that tool's local configuration,
not in the repository.

## Where the reasoning lives

- `AGENTS.md`: the rules.
- `PLAN.md`: the current state: where things stand, the semantics and scope,
  the stages and their sequence, measurement, the decisions in force and the
  open questions.
- `ARCHITECTURE.md`: the design, the worst-case guarantee, and the
  alternatives set aside, with the evidence.
- `docs/PRIOR-ART.md`: the literature review (2026-11-07), its claims tables
  and its closed leads. **Read the claims tables before writing any public
  statement, and the closed leads before proposing a "new" idea.** Sourced
  notes in `docs/prior-art/`, dated working notes, not maintained.
- `METRICS.md`: one round per measured change, negative results included
  (from the first measurement on).
- `docs/VERIFICATION.md`: what the proof proves, what it trusts, its
  controls, and how it is run.
- `git log`: the *why* of each change; commit messages carry the reasoning,
  including what did not work.

**How the record is written.** The record (`PLAN.md`, `ARCHITECTURE.md`,
`METRICS.md`, `docs/`) is written as an engineering record, because it is
meant to be publishable. The rule is smalti-json's:
- A decision is stated as "Decision (date): the rule, with its exact scope,
  because the reason".
- No verbatim quotes of the maintainer: a decision is restated, with every
  reason it carried.
- No sections or sentences addressed to the maintainer.
- No personal details.
- No agent process chatter beyond the method: where, how and on which build
  something was measured, and how a review was run, stay.
- Other private projects are not named; an application built on the engine
  is described by what it does.
