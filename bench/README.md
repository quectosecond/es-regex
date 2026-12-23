# The benchmark harness

es-regex against the `regex` crate (the yardstick), regex-lite (the
baseline it replaces), and, as columns, the matcher json-schema-check had
before es-regex, fancy-regex, regress and perex, on JSON Schema's workload: a
pattern compiled once and asked whether it matches somewhere in many short
strings (`PLAN.md`, "Measurement" and stage E3; `AGENTS.md`, "How a change
is judged"). A package of its own: the empty `[workspace]` in `Cargo.toml`
keeps it out of the engine's dependency graph, so none of these crates is
ever a dependency of es-regex, its tests or its tools.

**Results** go to `METRICS.md`, one round per measured change. Round 1
(2026-11-08, Zen 3) holds the preparation on the committed tree, the
noise, the protocol it led to (many short processes; below, "The
protocol") and the first table.

## Running it

From the host; `tools/bench.sh` runs every build and process through
`tools/runner.sh` (in the container `ES_REGEX_CONTAINER` names, or on the
machine; `AGENTS.md`), inside the machine lock (`LOCK`; `AGENTS.md`, "One
machine, one run at a time"):

```bash
tools/bench.sh tools          # the check binary (reference matcher in) and `tables`
tools/bench.sh workload       # data/bench/workload.txt, from the validator's data (below)
tools/bench.sh check          # the verdicts: data/bench/exclusions.txt, data/bench/check.txt
tools/bench.sh build esb d16  # bench/out/zen3/esb-d16-a and its copy esb-d16-b
tools/bench.sh smoke          # a few seconds of the loop: printed, not a measurement
tools/bench.sh session main 12 esb-d16-a         # a table: every engine, 12 runs
MODE=compile tools/bench.sh session compile 6 esb-d16-a   # compile time, unscored
# The noise, and an A/B, with the same knobs as each other: here the scored
# engine and the two yardsticks only, which keeps an A/A short (round 1's
# A/A timed every engine; METRICS.md). At least 12 runs (the protocol).
export ENGINES=es,regex,fancy
tools/bench.sh session aa 12 esb-d16-a esb-d16-b  # A/A: the binary and its copy
tools/bench.sh tables aa aa es:esb-d16-a es:esb-d16-b   # aa/aa-cells.txt, aa/aa-ratios.txt
# The table, faster and slower counted beyond the A/A's spreads, per schema
# (scored) with per pattern beside it, compile times from their own session:
tools/bench.sh tables table main --noise aa --compile compile
# An A/B: the baseline built as `esb` on its commit, then the change as `new`
# (each binary is a copy in bench/out/, so the second build leaves the first).
tools/bench.sh build new d16
tools/bench.sh session ab 12 esb-d16-a new-d16-a
tools/bench.sh tables cells ab esb-d16-a > bench/out/zen3/ab/before.txt
tools/bench.sh tables cells ab new-d16-a > bench/out/zen3/ab/after.txt
tools/bench.sh tables score ab/before.txt ab/after.txt aa/aa-cells.txt
tools/bench.sh tables guard ab/before.txt ab/after.txt aa/aa-cells.txt
```

`tables` runs in `bench/out/<machine>/`, so its paths are relative to it.
A process times about 1,016 patterns on up to seven engines, 6 samples of
about 1 ms each after calibration: on Zen 3 it takes about 47 s with every
engine and 20 s with three, so a session of 12 runs of two binaries takes
about 19 and 8 minutes (`METRICS.md`, round 1).

The data comes from a checkout of json-schema-check, the validator the
engine was written for, beside this one (its `tools/fetch_bench_data.sh`
fetched it; `JSC=` names another), read where it lies: only `workload`
needs that checkout, and the benchmark cannot run without the workload it
writes; the workload and the check's files are written under `data/bench/`
and never committed. Nothing downloads anything; the crates are vendored
(`tools/fetch_bench_deps.sh`, `.cargo/config.toml`) and `Cargo.lock` pins
them.

## The engines

| column | crate | role | how it gets the pattern |
|---|---|---|---|
| `es` | es-regex, this repository (path dependency) | measured | as written, `Regex::new` |
| `es2` | the same, a second type | the in-process A/A pair | as written |
| `regex` | regex 1.13.1, default features | the yardstick (`jsonschema`'s engine for every pattern that needs no backtracking) | translated (`src/translate.rs`) |
| `lite` | regex-lite 0.1.9 | the baseline es-regex replaces | translated by json-schema-check's own `translate` (`src/ecma.rs`) |
| `jsc` | json-schema-check's `ecma::Pattern` | the validator's matcher before es-regex: its simple shapes by string operations, the rest on regex-lite | as written (`src/ecma.rs`) |
| `fancy` | fancy-regex 0.19.2 | `jsonschema`'s default engine; the yardstick of the lookaround set | translated (`src/translate.rs`), lookarounds kept |
| `regress` | regress 0.12.0, default features | an ECMAScript engine (backtracking) | as written, flags `u`; `find(s).is_some()` |
| `perex` | perex 0.1.18 | an ECMAScript engine with caller-owned buffers | as written, flags `u` |

Each engine is one implementation of `Engine` (`src/engines.rs`), and its
timing loop is its own monomorphised function, so no engine pays a dynamic
call per `is_match`; the driver makes one per sample.

**`src/ecma.rs` is a copy** of json-schema-check's `src/ecma.rs` at
`54a20e2` (by the same author, under the same licence), its tests left out
and nothing else changed. `lite` is regex-lite on its `translate`; `jsc` is its `Pattern`,
which decides a literal anchored at either end, a fixed run of literal
characters and ASCII classes, an alternation of literals, one class
repeated and `a.*b` by string operations, and translates the rest for
regex-lite. The copy stays as it was: the validator now matches through
es-regex (`PLAN.md`, E4), and these two columns are what it replaced.

**The translation for `regex` and fancy-regex** (`src/translate.rs`)
follows `ecma.rs`'s parser, changed where those two engines' semantics
differ from regex-lite's, both being Unicode-aware by default where
ECMA-262's `u` mode keeps four escapes ASCII:
- `\d`, `\D`, `\w`, `\W` are spelled as ASCII classes, and inside a class as
  their ranges (the negated ones as the complement's ranges, as `ecma.rs`
  spells `\S`); `ecma.rs` passes them through, right for regex-lite only.
- `\b` and `\B` become `(?-u:\b)` and `(?-u:\B)` for `regex`. fancy-regex
  cannot change Unicode mode inside a pattern, so there they stay Unicode
  word boundaries, which differ from ECMA-262's only beside a non-ASCII
  letter or digit; the verdict check leaves out any pattern where it shows.
- Lookarounds pass through to fancy-regex, which runs them itself; `regex`
  refuses them as `ecma.rs` does.
- `\p{...}` and `\P{...}` pass through to both (regex-lite has none, and
  `ecma.rs` refuses them).
- A named group becomes a plain capturing group (names do not change a
  verdict, and ECMA-262's names are not all valid there).

Everything else is `ecma.rs`'s, Annex B forms included; es-regex refuses
those under `u`, and a pattern es-regex refuses is timed on no engine.
The workload is almost all ASCII, so the check below cannot exercise these
choices; `cargo test --release` in `bench/` does: 22 patterns of the
escapes concerned on 20 strings (Arabic-Indic digits, `é`, U+FEFF, U+0085,
U+2028, an emoji, ...), every `regex` and fancy-regex verdict against
es-regex's, but fancy-regex's `\b` and `\B`.

**perex** is driven as its README and `docs/dfa.md` describe a host doing
it: the program compiled into caller-owned buffers (`prepare`, then
`emit` into exactly the words it asks for, the parse buffers grown and the
compile retried when it says they are too small), validated once and bound
(`BoundProgram`, whose per-call view checks the header only); each search
on its lazy automaton, in a cache the harness keeps per program, when the
program is eligible (the cache grown when perex asks for storage), and on
its backtracking evaluator (`executor::is_match`, no captures) otherwise
or when the automaton declines. A budget of 2^40 work units per call: an
exhausted one is an error, and the check leaves that pattern out of the
column. Its UTF-16 length count of each `&str` (`Input::utf8`) is part of
every call, as for any host holding Rust strings.

## The workload

`es-regex-bench workload` (`src/workload.rs`) writes
`data/bench/workload.txt`: pairs of a pattern and a string, in three sets,
each read as json-schema-check's census and harness read them.

- **`tuning`:** json-schema-check's tuning set (its `bench/sets/tuning.txt`,
  which names the schema, resource and instance files under its
  `data/bench/`; the keyword and error cases' schemas and instances are in
  `jsonschema`'s `keywords.json` and `errors.json`; the one generated case
  with a pattern is rebuilt as its `bench/src/cases.rs` builds it).
- **`heldout`:** its held-out set (`bench/sets/heldout.txt`), the same way:
  measured beside the tuning set, never tuned on, never profiled, never
  used to choose anything; the guard below reads it.
- **`lookaround`:** SchemaStore's lookaround patterns, found in every schema
  of its `src/schemas/json/` (the census's 44; none is in either of
  json-schema-check's sets, which exclude patterns it refuses), with the
  strings of the test instances of the schemas that use each
  (`src/test/<schema>/` and `src/negative_test/<schema>/`, the `.json`
  files). `src/schemastore.rs`, the stage E6 test, reads the same patterns
  and the valid instances; this set takes the invalid ones too, as
  json-schema-check's sets do, and keeps the sites apart (below).

**The pairs.** For each case, every distinct `pattern` of its schema and
the documents it refers to meets every string value of its instances, and
every `patternProperties` pattern every object key (both, where a pattern
stands in both places). A pattern's strings are those of every case it
appears in, every occurrence counted, so a key common in the instances is
common in its sample too. This is the plan's proxy: which strings a pattern
really meets depends on where it stands in the schema.

**The sample.** A pattern with more than 64 strings keeps a uniform sample
of 64, drawn without replacement and shuffled by SplitMix64 seeded with the
FNV-1a hash of the seed `es-regex benchmark workload, 2026-11-08`, the set
and the pattern (one pattern's sample does not depend on the others'); a
pattern with fewer keeps all, shuffled the same way; a pattern with none
is dropped. A pattern's cell id is the FNV-1a hash of its text, so cells
keep their names across workloads.

The workload of 2026-11-08 (from json-schema-check at `54a20e2`; workload
`55c9d02f5eb9f8ff`, 1.1 MB, and with the source schemas below
`b26f557b0689ede0`, 1.2 MB, the same pairs):

| set | cases | patterns found | kept | sites: `pattern` / `patternProperties` / both | pairs | strings per pattern, median / p90 | patterns sampled down to 64 | string bytes, median / p90 / p99 / max | strings over 256 bytes | ASCII strings |
|---|---:|---:|---:|---|---:|---|---:|---|---:|---:|
| tuning | 406 | 742 | 742 | 673 / 55 / 14 | 25,591 | 26 / 64 | 161 | 12 / 37 / 89 / 15,361 | 32 | 25,565 |
| heldout | 299 | 236 | 235 | 178 / 48 / 9 | 9,959 | 55 / 64 | 111 | 9 / 32 / 121 / 4,346 | 17 | 9,923 |
| lookaround | 32 schemas | 44 | 39 | 25 / 14 / 0 | 2,154 | 64 / 64 | 26 | 9 / 28 / 65 / 168 | 0 | 2,154 |

One held-out pattern and five lookaround patterns meet no string and are
dropped. **One schema weighs heavily on the tuning set:**
SchemaStore's `utcm-monitor.json` holds 457 of its 742 distinct patterns
(case-insensitive literal alternations spelled `[Nn][Oo]...`), every one
meeting the same 26 strings of its one instance, so 62% of the tuning
cells are one pattern family on one string set (an earlier count of 458
took in a 26-string pattern of `expo-40.0.0.json`). So the cells are
weighted per source schema (`PLAN.md`, Decisions, 2026-11-08): each
schema's cells averaged first, then every schema once, with the
per-pattern figure beside it, unscored (below, "Pooling").

**Source schemas and long strings.** Each `pattern` line of the workload
file also records `maxlen=`, the pattern's longest string in bytes, and
`schemas=`, its source schemas: a case's root schema, its resources counted
with it, named by the schema file's name (`utcm-monitor.json`; the full path
where two root files of a set share a name, which none does), by
`keywords.json#<name>`, `errors.json#<name>` or `generated#<name>` for
`jsonschema`'s cases, and by the SchemaStore schema in the lookaround set.
A pattern in several schemas lists each. Neither field changes a pair: the
workload with them (`b26f557b0689ede0`) holds the same pairs, byte for
byte, as the one without (`55c9d02f5eb9f8ff`), and the check's exclusions
are the same. Per set:

| set | source schemas | patterns per schema, median / max | the most patterns | patterns in more than one schema | patterns with a string over 256 bytes |
|---|---:|---|---|---:|---:|
| tuning | 141 | 2 / 457 | `utcm-monitor.json` 457, `appsettings.json` 24, `jsconfig.json` 21 | 84 | 15 |
| heldout | 121 | 2 / 28 | `package.json` 28, `expo-46.0.0.json` 13, `thunderbird-extension.json` 10 | 47 | 9 |
| lookaround | 27 | 1 / 11 | `zeropress-preview-data-0.7.json` 11, `zeropress-build-pages-config-1.0.json` 6, `web-types.json` 4 | 5 | 0 |

## Verdicts before timing

`es-regex-bench check` compiles every pattern on every engine and compares
every engine's verdict on every pair with es-regex's, and es-regex's with
V8's (Node.js 22.19.0 through `tools/node_oracle.mjs`, every pair) and with
its reference matcher's (ECMA-262's §22.2.2 transcribed, compiled in by
`--cfg es_regex_reference` in the check binary only; fuel 2,000,000 per
string, strings of at most 200 code points, as `src/schemastore.rs` runs
it). It writes `data/bench/exclusions.txt`; `run` and `compile` read it and
time nothing it excludes:
- a pattern es-regex refuses, or on which it differs from V8 or the
  reference matcher, is timed on no engine (a correctness finding);
- a pattern another engine cannot compile, errs on (fancy-regex's
  backtracking limit, perex's budget), or answers differently is left out
  of that engine's column, with the reason;
- a pattern on which a backtracking column (`fancy`, `regress`, `perex`)
  takes more than 50 ms for one pass over its strings, or gives no verdicts
  within 20 s, is left out of that column, to keep a session within its
  hour; the scored engines (`es`, `regex`, `lite`, `jsc`) are never left
  out for time.

`run` re-checks every remaining verdict in-process before timing (a guard
against a stale exclusions file), which also warms every engine up.

The check of 2026-11-08 (Zen 3; first on the working tree with stage E6
in it, uncommitted, then repeated on the committed tree, `8356aea`, with the
same counts, and on the workload with source schemas, the same again):
- **es-regex** compiles all 1,016 patterns; it agrees with V8 on all 37,704
  pairs and with the reference matcher on all 37,645 it ran (59 strings
  over 200 code points not run; none undecided). No pattern is left out of
  every column.
- **Tuning (742 patterns) and held-out (235):** `regex`, `lite`, `jsc`,
  `fancy` and `perex` compile every pattern and agree on every pair;
  `regress` agrees on every pair too, but one held-out pattern is left out
  of its column as too slow (58.6, 51.3 and 58.3 ms for one pass over its
  64 strings in the three checks: close to the 50 ms cap, so a later check
  may time it).
- **Lookaround (39):** `regex`, `lite` and `jsc` refuse all 39
  (lookaround); `fancy`, `regress` and `perex` compile all 39 and agree on
  every pair.

So 118 exclusions: 117 for lookaround and one for time.

## The protocol

- **Build** (`tools/bench.sh build NAME LAYOUT`): rustc 1.98.1 (the
  repository's `rust-toolchain.toml`), the profile json-schema-check's
  harness times with (`opt-level = 3`, `lto = "fat"`, `codegen-units = 1`,
  `panic = "abort"`), no `-C target-cpu=native`, every engine in one binary
  with one set of flags. Layouts (smalti-json's), each into its own target
  directory: d16 the compiler's alignment, f64 every function aligned to 64
  bytes (`-C llvm-args=-align-all-functions=6`), l64 loops too
  (`-C llvm-args=-align-loops=64`), and n23 and n23f, d16 and f64 under the
  nightly (the next compiler, unscored); npi, a diagnostic never scored,
  is d16 linked as a non-PIE executable (`-C relocation-model=static`), its
  code at one fixed address in every process (round 1's diagnostic). Every
  scored layout is the default position-independent executable, run with
  the machine's address randomisation. The binary is copied to
  `bench/out/<machine>/NAME-LAYOUT-a` with a byte-identical copy `-b` and a
  record of the compiler, flags, commit (`+dirty` for uncommitted changes)
  and checksum.
- **A cell** is one distinct pattern of a set on one engine. Its unit is
  one pass of `is_match` over the pattern's strings (`run`), or one
  compilation, translation included, dropped inside the clock (`compile`).
- **Timing** (`src/timing.rs`): a sample runs the unit `reps` times between
  two `Instant` reads (each string through `black_box`, the matches summed
  and kept), `reps` calibrated per cell so that a sample lasts about 1 ms;
  1 warm-up round, then 5 kept (`tools/bench.sh`'s defaults since round 1;
  the binary's own defaults, 2 and 15, are what round 1's first A/A ran
  with). **The engines are interleaved within a
  pattern:** each round takes one sample of every engine, the first engine
  moving one place each round, so drift, and whatever the previous engine
  left in the caches, falls on every engine alike. A row reports the median
  time per call, p10, p90, best, mean and smalti-json's `dist` histogram.
  The knobs are arguments (`--samples`, `--warmup`, `--target-us`), the same
  for every process of a session, and recorded in each file.
- **Processes** (`tools/bench.sh session`): one per binary per run, the
  binaries in turn, the order reversed on even runs; each waits for a quiet
  machine (one-minute load under 1.5), runs under `env -i` with one fixed
  environment, through a name and arguments of fixed length, pinned to one
  core (`taskset`, core 4 on Zen 3) at the default priority, and writes
  `bench/out/<machine>/<session>/<match|compile>.<binary>.<run>.txt`. The
  session holds the machine lock throughout and starts no process that the
  longest one so far says would end past an hour. **At least 12 runs**
  (Decision 2026-11-08, `METRICS.md` round 1): es-regex's rows take levels
  drawn afresh in each process, about 12% apart across processes while a
  process's own samples lie within about 1%, so it is the processes, not
  the samples, that a session multiplies; an A/A is taken with the same
  engines, knobs and runs as the sessions it serves.
- **Pooling** (`tables`, `src/bin/tables.rs`): a row's time is the median
  of its runs' medians. A cell's ratio r is es-regex's time over the
  yardstick's, both from the same binary: `regex` on the tuning and
  held-out sets, fancy-regex on the lookaround set (`regex` has no
  lookaround). `tables table` gives, per set and binary, the geometric mean
  of r, the cells where es-regex is faster and slower, by es-regex's plan
  (L0, L1, L3, LA for lookarounds), es-regex against every other column
  (regex-lite and `jsc` among them) with each side's geometric mean time,
  the worst cells, the source schemas with the most cells, the long-string
  report, compile time beside it (unscored), a stability check (rows whose
  runs' medians spread over 10%, rows with a bimodal run by their `dist`
  lines) and a summary of every set and binary.
- **The weighting is per source schema** (Decision 2026-11-08, `PLAN.md`,
  Decisions): each source schema's cells' `log r` averaged first, then
  every schema counted once (as json-schema-check pools its keyword micro
  cases), a pattern in several schemas counting in each; the per-pattern
  figure, every distinct pattern one cell of equal weight, is printed
  beside it, unscored. `table` leads every comparison with the per-schema
  figure. `table`, `score` and `guard` read the source schemas from the
  workload file (`--workload`, by default
  `../../../data/bench/workload.txt`); `table` checks it is the one the
  session timed, and `score` and `guard` stop on a cell it gives no source
  schema.
- **Faster and slower** are counted beyond noise when `table --noise
  <aa-dir>` names an A/A session: a cell counts only where its ratio is
  further from 1 than its A/A spread for that ratio (1% where it has
  none), otherwise r < 1 and r > 1. `--compile <dir>` takes the compile
  rows from a `MODE=compile` session.
- **The long-string report:** the cells whose strings include one of more
  than 256 bytes (`maxlen=`), counted, their r listed against the
  yardstick, regex-lite and `jsc`, and their geometric mean beside the
  other cells'. Reported apart only: they stay in every figure and in the
  score.
- **A/A** (`tables aa`): the counted binary against its byte-identical copy,
  interleaved in one session, gives each cell's spread, `|r_b / r_a - 1|`,
  written as the noise file `score` and `guard` read (`aa-cells.txt`), and
  the spread of es-regex's ratio to every other engine timed
  (`aa-ratios.txt`, what `table --noise` reads); and `es2`, es-regex again
  under a second type in the same process, gives an in-process A/A
  (`tables aa <dir> es:<bin> es2:<bin>`).
- **The score** (`tables score`; `AGENTS.md`): over the tuning set, each
  cell's `log r` before minus after, zero for a cell that moved within its
  A/A spread, averaged per source schema and summed over the schemas;
  positive keeps a change. The per-pattern sum is printed beside it,
  unscored. A cell more than 5% worse beyond its spread breaks the floor,
  whatever its schema. **The held-out guard** (`tables guard`): the same
  contributions over the held-out set, averaged per source schema; a
  schema whose mean loses more than 3% is a loss (for a schema of one cell,
  a cell losing more than 3% and its spread). The held-out cells that lose
  so on their own are listed beside it, unscored. The before and after
  cells come from one session, the two binaries interleaved as the A/A
  pair is (json-schema-check's round 1: between sessions every cell
  drifts together).

## The crate tree

`Cargo.lock` pins 11 crates besides es-regex, all from `vendor/bench/`
(`tools/fetch_bench_deps.sh`, each `.crate` checked against its sha256;
`PLAN.md`, "Fetched"). None has a build script (all are `build = false`)
or is a proc-macro, none links a native library, none has network code.
`unsafe` lines: json-schema-check's count (its `bench/README.md`) for the
regex crates, and the count recorded when perex and regress were audited
(`PLAN.md`). This is the measurement's tree, never the engine's.

| crate | version | licence | `unsafe` lines |
|---|---|---|---:|
| regex | 1.13.1 | MIT OR Apache-2.0 | 1 |
| regex-automata | 0.4.18 | MIT OR Apache-2.0 | 55 |
| regex-syntax | 0.8.11 | MIT OR Apache-2.0 | 0 (forbid) |
| aho-corasick | 1.1.5 | Unlicense OR MIT | 227 |
| memchr | 2.8.3 | Unlicense OR MIT | 333 |
| regex-lite | 0.1.9 | MIT OR Apache-2.0 | 0 (forbid) |
| fancy-regex | 0.19.2 | MIT | 0 |
| bit-set | 0.8.0 | Apache-2.0 OR MIT | 2 |
| bit-vec | 0.8.0 | Apache-2.0 OR MIT | 4 |
| regress | 0.12.0 | MIT OR Apache-2.0 | 59, in 7 files (default features) |
| perex | 0.1.18 | MIT AND Unicode-3.0 | 0 (forbid) |

`src/ecma.rs` is json-schema-check's code, by the same author and under the
same licence as es-regex, MIT OR Apache-2.0 (`THIRD-PARTY-NOTICES.md`);
`src/translate.rs` follows it closely.

## Results

`METRICS.md`, from the first measurement on.
