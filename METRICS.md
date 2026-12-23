# Metrics

One round per measured change, with its numbers, negative results included
(`AGENTS.md`, "Where the reasoning lives"). Each round names what it
measured: the commit, every engine's version, the workload and its
sources, the compiler, the flags and layouts, and the session settings.

## Round 1 (2026-11-08): the first table on Zen 3, and the protocol it needed (stage E3)

`PLAN.md` stage E3's first measurement: the harness's preparation repeated
on the committed tree, the tables tool extended, the A/A noise, and the
first table of es-regex against the yardstick and the baselines, on Zen 3
only. The first A/A showed es-regex's rows moving between discrete levels
from one process to the next; a diagnostic session located most of it in
the code's randomised address, and the protocol was changed to many short
processes (Decision below) before the first table was taken. A baseline:
nothing has been tuned and no change is scored; the weighting of the
cells was decided after this round (per source schema; the note after
it), so both are given below.

**Builds.**
- es-regex at `8356aea` (clean tree): the engine through stage E6, and
  the harness (`bench/`, `tools/bench.sh`) as committed there. The timed
  binaries were built from that tree before this round's tool changes
  (below), which do not enter them.
- rustc 1.98.1 (`48a229cea`, 2026-09-01), the harness's profile:
  `opt-level = 3`, `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`,
  `debug = 1`; no `-C target-cpu=native`; every engine in one binary, a
  position-independent executable (the default).
- Layouts: d16 (`esb-d16-a`, md5 `3d9c4957b331`, and its byte-identical
  copy `esb-d16-b`) and f64 (`esb-f64-a`, md5 `2768063f25ea`), both from
  the clean tree. A diagnostic, never scored: npi, d16 linked as a
  non-PIE executable (`-C relocation-model=static`, md5 `6d013f0f6b26`,
  built from the tree with this round's harness changes, `+dirty`), its
  code at one fixed address in every process.
- Engines: es-regex (as written); `regex` 1.13.1, default features
  (regex-automata 0.4.18, regex-syntax 0.8.11, aho-corasick 1.1.5, memchr
  2.8.3), the yardstick; regex-lite 0.1.9 on json-schema-check's
  `translate`; `jsc`, json-schema-check's `ecma::Pattern` (`src/ecma.rs`
  at `54a20e2`, copied); fancy-regex 0.19.2, the lookaround set's
  yardstick; regress 0.12.0; perex 0.1.18 (`bench/README.md`, "The
  engines").

**Workload.** `b26f557b0689ede0` (1.2 MB): json-schema-check at `54a20e2`
(its `bench/sets/tuning.txt` and `heldout.txt`), `jsonschema` at
`0b657fa991c9`, SchemaStore at `5decc3eb24dc`; seed `es-regex benchmark
workload, 2026-11-08`, at most 64 strings a pattern. It holds the same
pairs, byte for byte, as `55c9d02f5eb9f8ff`, the workload the harness's
README described, with two fields added to each pattern (`schemas=`, its
source schemas; `maxlen=`, its longest string):

| set | patterns | pairs | source schemas | patterns per schema, median / max | patterns with a string over 256 bytes |
|---|---:|---:|---:|---|---:|
| tuning | 742 | 25,591 | 141 | 2 / 457 (`utcm-monitor.json`) | 15 |
| heldout | 235 | 9,959 | 121 | 2 / 28 (`package.json`) | 9 |
| lookaround | 39 | 2,154 | 27 | 1 / 11 | 0 |

`utcm-monitor.json` holds 457 of the tuning set's 742 patterns (61.6%);
the README's earlier 458 took in a 26-string pattern of
`expo-40.0.0.json`.

**The preparation on the committed tree** (`tools/bench.sh tools`,
`workload`, `check`): the workload file is byte-identical to the one the
README described, and the check's counts are unchanged. es-regex compiles
all 1,016 patterns and agrees with V8 (Node.js 22.19.0) on all 37,704
pairs and with its reference matcher on all 37,645 it ran (59 strings over
200 code points not run, none undecided). 118 exclusions: `regex`, `lite`
and `jsc` refuse the 39 lookaround patterns, and regress leaves one
held-out pattern out of its column for time, at 51.3 ms for one pass over
its 64 strings against the 50 ms cap (58.6 ms in the check on the
uncommitted tree, 58.3 ms in the check on the new workload). On the
workload with source schemas the check gives the same 118.

**The tools, extended** (`bench/src/bin/tables.rs`, `bench/src/workload.rs`,
`tools/bench.sh`, `bench/README.md`): `tables table` prints a per-schema
weighting beside the per-pattern one for every set, rung and engine
(each source schema's cells' `log r` averaged first,
then every schema once, a pattern in several schemas counting in each, as
json-schema-check pools its keyword micro cases); counts faster and slower
beyond each cell's A/A spread for that ratio (`--noise`, `aa-ratios.txt`,
which `tables aa` now writes for every engine's ratio); reports the worst
cells, the heaviest schemas, the long-string cells apart (strings over 256
bytes, kept in every figure), compile times from another session
(`--compile`) and a stability check (rows whose runs' medians spread over
10%, rows with a bimodal run); `tables score` gives the per-schema score
beside the per-pattern one. `tools/bench.sh` gained the npi layout and the
protocol's defaults (5 samples, 1 warm-up round).

**Machine and sessions.** Ryzen 9 5950X (Zen 3), core 4 (`taskset`),
performance governor, boost on, kernel 7.2.15, full address-space
randomisation (`randomize_va_space` 2); a rootless build container
(Fedora 43), glibc 2.42, its stock allocator. Every session held the machine lock
throughout, ran each process under `env -i` through names of one length,
the binaries in turn and the order reversed on even runs, the engines
interleaved within a pattern, samples of about 1 ms, after a
quiet-machine wait (load under 1.5; one process waited 15 s in `d2`, one
30 s in `c1`). Pooling: a row's time is the median of its runs' medians.

| session | binaries | engines | samples / warm-up | runs | processes | time (UTC) | length |
|---|---|---|---|---:|---:|---|---:|
| `aa1` | `esb-d16-a`, `esb-d16-b` | all seven | 15 / 2 | 5 | 10 of 123-124 s | 06:01:09-06:21:47 | 1,238 s |
| `d2` | `esb-d16-a`, `-b`, `esb-npi-a`, `-b` | es, regex, fancy | 5 / 1 | 12 | 48 of 19-20 s | 06:32:02-06:48:14 | 971 s |
| `aa2` | `esb-d16-a`, `esb-d16-b` | all seven | 5 / 1 | 12 | 24 of 46-47 s | 06:50:17-07:08:55 | 1,118 s |
| `t1` | `esb-d16-a`, `esb-f64-a` | all seven | 5 / 1 | 12 | 24 of 46-47 s | 07:09:28-07:28:08 | 1,120 s |
| `c1` (compile) | `esb-d16-a`, `esb-f64-a` | all seven | 5 / 1 | 6 | 12 of 47 s | 07:28:20-07:38:14 | 594 s |

### The first A/A, and what it showed (`aa1`)

Each row's change from `esb-d16-a` to its byte-identical copy (median /
p90 / max, % of the first's pooled median), and the change of a cell's
ratio, es-regex over the yardstick:

| | tuning | held-out | lookaround |
|---|---|---|---|
| es rows | 0.24 / 10.54 / 17.61 | 0.30 / 8.64 / 16.10 | 0.18 / 0.68 / 1.13 |
| regex rows | 0.16 / 0.57 / 5.23 | 0.20 / 0.84 / 6.07 | -- |
| fancy rows | 0.17 / 0.72 / 5.10 | 0.20 / 0.78 / 3.94 | 0.39 / 1.09 / 2.22 |
| ratio over the yardstick | 0.40 / 10.62 / 17.61 | 0.54 / 8.72 / 16.10 | 0.50 / 1.27 / 2.26 |
| cells within 3% | 545 of 742 | 172 of 235 | 39 of 39 |

The width was es-regex's own: regex-lite's and perex's rows had a p90
near 1%, and only regress's (9.39%) were as wide. Within a process an
es-regex row's samples were tight, its p90 0.9% above its p10 on
average; across the ten processes of the binary and its copy its median
took a few distinct values, 12.5% apart on average (`regex`'s 3.9%):

| cell (tuning) | rung | es-regex, the ten processes' medians (ns per call; `-a` runs 1-5, then `-b`) | `regex`, the same |
|---|---|---|---|
| `57510c09f71b4db5` | L0 | 4.78 4.78 4.77 4.65 4.65 / 3.85 3.92 4.79 4.44 3.93 | 6.01 to 6.10 |
| `721d773fa0b5fc8c` | L0 | 5.38 4.77 3.89 4.10 4.73 / 3.90 4.10 4.73 3.89 3.89 | 15.14 to 16.55 |
| `07da1607b4a03861` | L0 | 5.16 4.30 4.30 4.30 4.30 / 3.66 4.09 4.29 3.66 3.46 | 19.82 to 19.96 |

Over 10% apart across the ten processes: es-regex 409 of the tuning set's
616 L1 rows (4.7 ns a call at the geometric mean) and 49 of its 125 L0
rows, against `regex`'s 48 and 9; 352 of `utcm-monitor.json`'s 457 rows
and 106 of the other 285. The levels were per cell and per process, not
one shift of a whole process: averaged over a process's tuning cells,
es-regex's times lay within 0.943 to 1.011 of the rows' medians. Between
the two byte-identical copies the tuning set's geometric mean r moved by
2.5% (0.603 against 0.588). The table was stopped there.

### The diagnostic (`d2`)

- **Address randomisation could not be switched off:** `setarch -R` in
  the container fails ("failed to set personality: Function not
  implemented", the container's system-call filter refusing the flag),
  and was not worked around. The diagnostic used a non-PIE build (npi),
  which fixes the code's address while the heap and stacks stay
  randomised, interleaved in one session with the PIE binary and their
  copies.
- **Counters were not read:** `perf` was not available in the container,
  and the harness cannot time a single cell without a change.
- **The A/A of each pair, by the number of processes** (the first k runs
  of the session's 12), es-regex's ratio to `regex`, p90 and worst cell,
  with the cells within 3%:

| runs per binary | d16 tuning: p90 / worst / within 3% | d16 held-out p90 | npi tuning: p90 / worst / within 3% | npi held-out p90 |
|---:|---|---:|---|---:|
| 3 | 10.09% / 20.48% / 591 | 5.84% | 3.31% / 17.99% / 659 | 3.90% |
| 6 | 6.10% / 13.64% / 560 | 4.27% | 1.85% / 13.39% / 697 | 1.99% |
| 9 | 3.09% / 15.29% / 666 | 3.94% | 1.14% / 18.77% / 697 | 1.16% |
| 12 | 3.47% / 13.31% / 661 | 2.48% | 1.08% / 18.38% / 703 | 1.07% |

- **Where the levels go with the code fixed:** es-regex's rows over 10%
  apart across the 24 processes of a pair fall from 492 to 66 of the
  tuning set's 616 L1 rows, and from 67 to 15 of the held-out set's 139,
  but stay on L0 (74 and 58 of 125 tuning rows; 48 and 46 of 95
  held-out). `regex`'s tuning L1 rows: 154 and 104.
- **The pooling rule:** over 12 processes the median of the runs'
  medians and their geometric mean give the same p90 (3.47% and 3.50%;
  dropping each row's highest and lowest run, 3.27%); over 6 the
  geometric mean is tighter (3.85% against 6.10%).
- **A fixed placement against the average over placements:** per tuning
  cell, es-regex's time on npi (median of its 24 processes) over its
  time on d16 (geometric mean of its 24): p10 -2.3%, median +0.2%, p90
  +2.7%, from -26.6% to +7.5%; geometric mean 0.998.
- **Hypotheses, not tested.** (H1) L1's levels follow the code's
  randomised address through something indexed by it, such as the
  branch predictors (the npi build removes most of them). (H2) L0's
  levels follow data placement, the strings' or es-regex's tables
  relative to cache lines or to the stack (npi leaves them).

**Decision (2026-11-08, by the measurement): a timed session runs each
binary in at least 12 processes of 5 samples after 1 warm-up round (in
place of 5 processes of 15 after 2), the binaries interleaved as before,
every A/A taken with the same engines, knobs and runs as the sessions it
serves; the timed build stays the default position-independent
executable, run with the machine's address randomisation; a row's time
stays the median of its runs' medians,** because es-regex's rows take
levels drawn afresh in each process (within a process a row spreads by
about 0.9%, across processes by about 12%), so that the processes, not
the samples, must be multiplied: on one binary pair the tuning cells' A/A
p90 falls from 10.1% at 3 processes to 3.5% at 12, for less time per
binary than the first A/A took; because a fixed placement, though its
A/A is tighter (npi, 1.1% at 12 processes), is a single draw of the
placement, with cells up to 27% from the average over placements, while
the validator runs as a position-independent executable; and because the
median absorbs the single-run outliers every engine shows, at the same
p90 as the geometric mean over 12 processes.

### The A/A under the protocol (`aa2`)

| es-regex's ratio over | tuning: median / p90 / worst | within 1% / 3% | held-out | within 1% / 3% |
|---|---|---|---|---|
| `regex` | 0.24 / 6.28 / 13.98 | 539 / 592 of 742 | 0.33 / 4.38 / 18.72 | 180 / 202 of 235 |
| regex-lite | 0.35 / 6.48 / 14.05 | 536 / 593 | 0.31 / 4.11 / 18.86 | 183 / 203 |
| `jsc` | 0.32 / 6.62 / 15.18 | 534 / 585 | 0.33 / 4.67 / 19.81 | 182 / 203 |

On the lookaround set, over fancy-regex: 0.22 / 0.70 / 0.95, all 39
within 1%. The rows: es-regex's tuning p90 6.24%, `regex`'s 0.34%. This
A/A, with all seven engines, is wider than the diagnostic's three-engine
pair at 12 processes (p90 6.3% against 3.5%); whether the engine set or
the A/A's own variance accounts for it is not established. es-regex's
rows over 10% apart across its 24 processes: 439 of 616 tuning L1 rows,
65 of 125 L0. These spreads are the noise file of the table below and of
the A/Bs that use all seven engines.

### The first table (`t1`, compile times from `c1`)

es-regex's time per call over each engine's, the geometric mean over the
cells both time, in both weightings: per pattern (every
distinct pattern one cell) and, in brackets, per schema (each source
schema's cells averaged first, then every schema once). Cells faster,
within noise and slower count a cell only beyond its `aa2` spread for that
ratio. d16, with f64 beside it:

| set | over | d16: per pattern (per schema) | faster / within / slower | f64: per pattern (per schema) | faster / within / slower |
|---|---|---|---|---|---|
| tuning | `regex` | **0.599** (0.514) | 652 / 14 / 76 | **0.600** (0.518) | 653 / 14 / 75 |
| tuning | regex-lite | 0.059 (0.054) | 741 / 0 / 1 | 0.059 (0.054) | 741 / 0 / 1 |
| tuning | `jsc` | 0.083 (0.127) | 658 / 3 / 81 | 0.083 (0.128) | 658 / 4 / 80 |
| tuning | fancy-regex | 0.504 (0.471) | 703 / 1 / 38 | 0.504 (0.474) | 704 / 1 / 37 |
| tuning | regress | 0.064 (0.119) | 735 / 1 / 6 | 0.065 (0.120) | 736 / 0 / 6 |
| tuning | perex | 0.232 (0.324) | 734 / 0 / 8 | 0.226 (0.321) | 734 / 0 / 8 |
| heldout | `regex` | **0.593** (0.584) | 197 / 1 / 37 | **0.589** (0.580) | 198 / 0 / 37 |
| heldout | regex-lite | 0.058 (0.054) | 234 / 0 / 1 | 0.057 (0.053) | 234 / 0 / 1 |
| heldout | `jsc` | 0.140 (0.128) | 168 / 2 / 65 | 0.138 (0.126) | 170 / 3 / 62 |
| heldout | fancy-regex | 0.533 (0.536) | 207 / 0 / 28 | 0.524 (0.527) | 207 / 0 / 28 |
| heldout | regress | 0.144 (0.145) | 226 / 0 / 8 | 0.143 (0.144) | 226 / 0 / 8 |
| heldout | perex | 0.323 (0.357) | 226 / 0 / 9 | 0.315 (0.349) | 226 / 0 / 9 |
| lookaround | fancy-regex | **0.873** (0.370) | 24 / 0 / 15 | **0.872** (0.372) | 24 / 0 / 15 |
| lookaround | regress | 0.766 (0.351) | 23 / 0 / 16 | 0.756 (0.341) | 23 / 0 / 16 |
| lookaround | perex | 0.778 (0.247) | 18 / 0 / 21 | 0.778 (0.247) | 18 / 0 / 21 |

Geometric mean time per call, d16, in the order es-regex, `regex`,
fancy-regex, perex, `jsc`, regress, regex-lite: tuning 5.16, 8.60, 10.23,
22.21, 62.26, 80.10, 87.18 ns; held-out 8.01, 13.50, 15.01, 24.77, 57.28,
54.87, 138.33 ns; lookaround es-regex 105.30 ns, fancy-regex 120.66,
perex 135.30, regress 137.49.

**By es-regex's rung**, against the yardstick, per pattern (per schema),
d16 / f64:

| set | rung | cells | d16 | f64 | faster / within / slower (d16) |
|---|---|---:|---|---|---|
| tuning | L0 | 125 | 0.702 (0.520) | 0.697 (0.528) | 74 / 1 / 50 |
| tuning | L1 | 616 | 0.573 (0.549) | 0.575 (0.551) | 578 / 13 / 25 |
| tuning | L3 | 1 | 749.5 | 794.4 | 0 / 0 / 1 |
| heldout | L0 | 95 | 0.630 (0.529) | 0.619 (0.519) | 72 / 1 / 22 |
| heldout | L1 | 139 | 0.552 (0.600) | 0.552 (0.602) | 125 / 0 / 14 |
| heldout | L3 | 1 | 41.18 | 41.07 | 0 / 0 / 1 |
| lookaround | LA | 39 | 0.873 (0.370) | 0.872 (0.372) | 24 / 0 / 15 |

**The weighting's effect.** The tuning set's heaviest schema,
`utcm-monitor.json` (457 cells), has a geometric mean r of 0.621 against
`regex`; counted once among 141 schemas, the set's figure moves from
0.599 to 0.514. Against `jsc` the move is the other way (0.083 to 0.127):
es-regex's time over `jsc`'s is 0.065 on that family and 0.123 on the
other 285 cells. On the lookaround set the two zeropress schemas
(`zeropress-preview-data-0.7.json`, 11 cells, geometric mean r 3.13, and
`zeropress-build-pages-config-1.0.json`, 6 cells, 2.32; 14 distinct
patterns between them) hold most of es-regex's slow cells there; they
weigh 14 of 39 cells per pattern and 2 of 27 schemas per schema, so the
set's figure is 0.873 per pattern and 0.370 per schema.

**The worst tuning cells against `regex`** (d16): the one L3 pattern,
`utcm-monitor.json`'s 46,277-character case-insensitive alternation, over
the DFA's budget (`PLAN.md`, E2b): r 749 (12.35 us a call against 16.48
ns); then L0 shapes, `1.2` (unanchored, `1`, any character, `2`; r 3.62,
62.11 ns against 17.15 ns, strings of up to 217 bytes), `^(pwa|PWA|Pwa)$`
(3.37; 13.32 ns against 3.95 ns, and against `jsc`'s 3.18 ns, r 4.19),
`^(CRLF|LF|crlf|lf)$` (3.11), `^(ElmahIo|Elmahio|elmahIo|elmahio)$`
(2.80), `http://schema.org` (2.69); and two L1 patterns over long strings,
`[^/]+/.+` (2.89; strings of up to 796 bytes) and `[0-9]+(\.[0-9]+){3}`
(2.68; up to 2,212 bytes). On the lookaround set the worst are the
zeropress patterns, 5.5 to 6.0 times fancy-regex's time.

**Long strings** (reported apart, kept in every figure), against
`regex`, d16: the tuning set's 15 cells with a string over 256 bytes have
a geometric mean r of 0.770 per pattern (1.013 per schema), its other 727
cells 0.596 (0.477); the held-out set's 9 cells 0.960 (0.999), its other
226 0.582 (0.564). The lookaround set has none.

**Compile time** (unscored; one compilation, translation included,
dropped inside the clock), geometric mean per pattern, d16 (f64 within
0.5%):

| set | es-regex | `regex` | regex-lite | `jsc` | fancy-regex | regress | perex | es-regex's median / p90 / max |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| tuning | 23.08 us | 34.43 us | 6.34 us | 4.98 us | 36.28 us | 4.70 us | 3.65 us | 35.25 us / 110.37 us / 3.24 ms |
| heldout | 5.78 us | 14.76 us | 1.76 us | 908 ns | 14.80 us | 1.53 us | 1.48 us | 5.18 us / 29.18 us / 2.34 ms |
| lookaround | 54.13 us | -- | -- | -- | 68.21 us | 6.38 us | 3.04 us | 52.73 us / 383.75 us / 551.60 us |

es-regex's compile over `regex`'s: 0.670 per pattern (0.270 per schema)
on the tuning set, 0.391 (0.298) on the held-out set; its slowest is the
L3 pattern, 3.24 ms against `regex`'s 13.09 ms.

**Stability.** Under the protocol es-regex's rows keep their
process-to-process levels (in `t1`, 445 of `esb-d16-a`'s 742 tuning rows
have runs' medians over 10% apart); the median over 12 runs is what is
reported. Rows more than twice their median in one process are rare: in
`t1`, 18 es-regex rows, all in one process (`esb-d16-a`'s run 6, at 13.4
ns against 3.9 ns, while the six other engines timed interleaved on the
same patterns were normal), 12 regex-lite rows (11 in that same process),
and at most 5 for any other engine and binary. No row had a bimodal run by
its `dist` line, in either binary.

### Leads (from the tuning and lookaround sets; nothing acted on)

- **L1's budget and the L3 fallback:** the one tuning pattern over the
  DFA's budget runs on L3 at 749 times `regex`'s time and 1.4 times
  regex-lite's, the worst cell of the set by two orders of magnitude.
- **L0's literal alternations:** anchored alternations of short literals
  (`^(pwa|PWA|Pwa)$` and its kind) run at 2.3 to 3.4 times `regex`'s time
  and up to 4.2 times `jsc`'s string operations; unanchored short shapes
  (`1.2`, `http://schema.org`) at 2.7 to 3.6 times `regex`'s.
- **Unanchored L1 patterns over long strings** (`[^/]+/.+`,
  `[0-9]+(\.[0-9]+){3}`): about 2.7 to 2.9 times `regex`'s time.
- **Lookaround:** the zeropress patterns, 5.5 to 6.0 times fancy-regex's
  time.

### What the numbers do not show

One machine, Zen 3; the N2 not measured. Two layouts (d16, f64), no
next-compiler column (a first table, not an A/B). The weighting was open
when this round was taken (it is per schema since the note below). The
workload is a proxy: the
strings of the same instances, not exactly the strings the validator
would match with each pattern. The cause of es-regex's process-to-process
levels is not established, and with them a cell's A/A spread under the
protocol is still beyond 3% on 150 of the 742 tuning cells (up to 14%;
on the held-out set up to 19%), so a change will be judged against wide
noise on those cells. The held-out set is
measured beside the tuning set and used for nothing else.

**Raw outputs** (`bench/out/zen3/`, not committed): `prep-uncommitted/`
and `prep-8356aea/` (the preparation before and on the commit), `aa1/`,
`d2/` (with `d2-d16-k3` to `d2-npi-k12`, its first k runs per pair, each
with its `aa-report.txt`), `aa2/`, `t1/` (`table-t1.txt`, the table with
`--noise aa2 --compile c1`) and `c1/`; each A/A directory holds
`aa-report.txt`, `aa-cells.txt`, `aa-ratios.txt` and its own
`table-*.txt`; the build records `build-esb-d16.txt`, `build-esb-f64.txt`
and `build-esb-npi.txt`.

## Note (2026-11-08): the cells weighted per source schema

**Decision (2026-11-08, the maintainer): the benchmark's cells are
weighted per source schema, in the score, the held-out guard and the
tables: each source schema's cells are averaged first, then every schema
counts once (a pattern in several schemas counting in each); the
per-pattern figure, every distinct pattern once, is reported beside it,
unscored; the held-out guard is judged per source schema, a schema whose
mean loses more than 3% being a loss, the cells that lose on their own
listed beside it, unscored,** because one schema, `utcm-monitor.json`, holds 457 of the
tuning set's 742 patterns (61.6%), one pattern family on one string set,
so that counting every pattern once would let that family decide most of
the score. It replaces the equal weight per pattern of the measurement
design (`PLAN.md`, Decisions, 2026-11-07, open question 7) and settles
the weighting that round 1 left open.

**In the tools** (`bench/src/bin/tables.rs`, `bench/README.md`):
- `tables score`: each tuning cell's contribution as before (`log r`
  before minus after, zero within its A/A spread), averaged per source
  schema and summed over the schemas; keep or reject is decided on that
  sum, the per-pattern sum printed beside it, unscored, with the schemas
  that moved. The floor stays per cell: any cell more than 5% worse beyond
  its spread breaks it, whatever its schema.
- `tables guard`: the same contributions over the held-out set, averaged
  per source schema; a schema whose mean loses more than 3% is a loss (for
  a schema of one cell, the earlier per-cell rule: more than 3% and more
  than its spread). The held-out cells that lose so on their own are
  listed beside it, unscored.
- `tables table` leads every row with the per-schema geometric mean, the
  per-pattern one beside it, unscored; so do its summary, long-string and
  compile reports.
- `score` and `guard` read the source schemas from the workload file
  (`--workload`, by default the one `table` reads) and stop on a cell it
  gives no schema, since the scored figure needs every one.

**Checked** on round 1's sessions: `table t1 --noise aa2 --compile c1`
gives round 1's figures in both weightings (tuning against `regex`, d16,
0.514 per schema and 0.599 per pattern); `score` and `guard` were run on
`t1`'s d16 and f64 cells as a test of the tools only (two layouts, not an
A/B). Round 1 scored no change, so nothing is re-judged. Its scored
figures, per schema, d16 and f64: tuning 0.514 and 0.518 against `regex`,
held-out 0.584 and 0.580, lookaround 0.370 and 0.372 against fancy-regex.

## Note (2026-11-11): stage E4, the engine behind json-schema-check's `ecma::Pattern`

`PLAN.md` stage E4. The integration was built and judged in
json-schema-check, under its rules (its `METRICS.md`, round 16, which
holds the method and every figure); this note keeps what bears on this
engine. es-regex itself is unchanged: the validator builds against
`a41f8e0` and sets the limits it wants through `Options`. No cell of
this project's benchmark was timed, so nothing here is scored.

**What the validator does with the engine.** Its `ecma::Pattern`
compiles every pattern with `Regex::with_options`, which decides what is
accepted, and matches with `Regex::is_match`, but for the patterns of
its own simple shapes, which it still matches by its own string
operations (its Decision 2026-11-11). The translation into regex-lite's
syntax and the regex-lite dependency are gone.

**Verdicts** (a differential of the validator's old matcher against the
new on the JSON-Schema-Test-Suite, both of its sets, every pattern of
SchemaStore and 200,000 generated patterns, each difference put to V8
12.4 through Node.js 22.19.0):
- No verdict differs on a pattern both accept (414,579 pattern-string
  pairs), and no pattern of the suite, the sets or SchemaStore is newly
  refused, for Annex B or for a limit: the census's claim (`PLAN.md`,
  "Integration") holds on all 1,271 SchemaStore patterns.
- The suite's 20, 14 and 14 `\p{...}` cases pass in the validator.
- Of the generated patterns the translation accepted, this engine
  refuses 252 valid ones, all for `max_expanded_size` (such as
  `1{100001}`), and 20,191 that V8 refuses too (17,247 Annex B forms,
  2,944 other syntax errors).
- **Two faults of V8 12.4 that the record did not have**, met on 10
  generated pairs, the reference matcher giving the engine's verdict on
  each: after a modifier group with `i` has closed, `\w` and `\W` still
  use the case-insensitive word set (`/(?i:x)\W/u` on "xK": true by
  §22.2.2, false in V8; `/(?i:x)\w/u` on "xK" and "xſ": false,
  true in V8); and a literal after a `+`-iterated group that holds an
  `i` modifier is matched case-insensitively (`/(?:(?i:x))+k/u` on "xK":
  false, true in V8). This project's own generator does not reach them,
  so `tests/node/disagreements.txt` is unchanged; they are candidates for
  it if a later generator does.

**Leads for E3, from the validator's tuning cells** (its sets'
tuning patterns; measurements of the validator, not of this benchmark):
- **L0 against the validator's shapes.** With the engine alone, the
  validator's `pattern` keyword case (`A[0-9]{2}Z`, unanchored: L0's
  fixed run) is 2.8 ns a validation slower on an invalid instance than
  with the validator's own shape (29.2 against 26.4 ns, Zen 3, d16 and
  f64 alike), which compares a literal character before it tests a
  class; that cell is why the validator's shapes stay. It is round 1's
  lead on L0 seen from the validator's side (round 1: anchored
  alternations of literals 2.5 to 4.2 times the validator's time, 8 to
  24 ns against 3 to 8).
- **The DFA budget.** The tuning set's one pattern over the default
  budget (round 1's worst cell, the 46,277-byte alternation of
  case-insensitive spellings) is refused a DFA for its states at 2,048
  and, with more states, for its bytes at 256 KiB; with 8,192 states and
  1 MiB it builds one of 2,431 states and 35 classes, 172,734 bytes,
  compiled in 12 ms (5 ms for the NFA simulation alone). The validator
  therefore passes a budget that follows the pattern's length: the
  default for a pattern of up to 2,048 bytes, and a state and 128 bytes
  of tables for each byte of a longer one. With it that validator case's
  validation takes 66 us where it took 260 with regex-lite and 219 with
  the NFA simulation. Whether the engine's own default should follow the
  pattern is E3's to decide by measurement.
- **Compile time.** Over the tuning set's 742 patterns the validator's
  pattern compilation goes from 6.8 ms in all (regex-lite, or a shape)
  to 54 ms, nearly all of it DFA construction for the 532 patterns that
  went to regex-lite (6.7 to 52.1 ms; 98 us a pattern on average,
  against round 1's 23 us at the geometric mean).
- **Compile time is to be reduced where that costs no match speed**
  (the maintainer, 2026-11-11, with the decision that accepts the cost:
  a schema's patterns are prepared once, and no validated document pays
  for it): DFA construction for long patterns above all. The worst
  schema of the validator's tuning set compiles in 132 ms against 42
  (1,354 pattern occurrences, 457 distinct, each occurrence compiled:
  the validator's side of it is to compile each distinct pattern once).

**The outcome there:** merged into json-schema-check's master on
2026-11-11, by the maintainer's decision. On its full sets the form
scores +164.9 to +177.8 on Zen 3, +160.9 and +169.9 on the A73 and
+181.0 and +178.8 on the A53 (its score: the sum of `log r` against
`jsonschema` over its cells, before minus after), and it is positive
under the next compiler on each core; the validator's own validate time
is 0.87 to 0.88 of what it was on the verdict and 0.89 to 0.90 with
every error.

## P1 (2026-11-14): the matching loops proved panic-free, overflow-free and terminating (Verus)

The proof track's first rung (`PLAN.md`, "Proof track"), in place in
`src/` behind `cfg(verus_keep_ghost)`, as smalti-json's reader proof is.
Not a measured change: nothing was timed. What the proof covers, what it
trusts and how it is run are in `docs/VERIFICATION.md`; this entry
records how it was reached and what it changed in the code.

**Tool.** Verus 0.2026.10.04.426d8b0 (prebuilt, x86-linux) with its Z3
4.16.0, the release smalti-json pins, on rustc 1.98.1, run offline through
the new `tools/verus.sh`. On the tree as committed, `tools/verus.sh p1`
verifies 89 items with 0 errors in about 3 seconds, then rejects each of
16 broken copies of `src/` (`docs/VERIFICATION.md`, "Controls"): every
control caught, each by the error it names.

**What is proven.** `Regex::is_match` cannot panic, overflow or run
forever on any haystack, for every pattern whose DFAs passed `Dfa::check`:
L0's shapes, L1's search, search with rows and pass, L3's search,
anchored search and pass, the lookaround driver and its rows. `Dfa::check`
is proven to return true only for a DFA that has `Dfa::wf` (at most six
lookaround bits, one lookaround each, rows of at most 255 · 64 symbols),
the L1 loops' precondition. The L0 shapes and the NFA need no
precondition. Construction is not proven; the validator is the link.

**Findings.**
- No reachable panic or overflow was found in the matching loops: they
  already read every table through `get`, and their arithmetic was
  bounded by the types (a `u16` state, a `u8` class) or saturating.
- The DFA validator itself could overflow, in a debug build, on a DFA it
  must refuse: its `row` closure computed `s · stride + stride` for the
  accept state before checking the stride, so a stride past
  `usize::MAX / 2` overflowed. Construction never makes one (a stride is
  at most 255 · 64), so no build reached it; `row` and `ends` now
  saturate (below).
- `set_range` cannot overflow whatever its upper bound: `at + 63` is
  computed only at a multiple of 64, at most `usize::MAX - 63`. A
  precondition first written for it was found unnecessary when the control
  that removed it still verified, and was dropped with the bounds on `n`
  it implied.

**Lines.** The verified functions hold 808 lines of code (not counting
blank lines and comments). The proof adds 469 lines in place
(specifications, invariants, proof blocks, the lemmas and the
`verus_verify` attributes on types) and 118 in `src/trusted.rs`: 0.58 lines
of proof per line of code in place, 0.73 with the trusted specifications
(smalti-json's pieces took about 1.7, `docs/PRIOR-ART.md`, "Proofs").

**Code changes the verifier needed.** Each is the form, among those
Verus accepts, whose compiled code is closest to the code before
(below), and none changes a verdict:
1. *A pass's reading direction.* vstd specifies `Rev<I>` only for an
   iterator with a double-ended specification, which `Chars` lacks, so
   `pikevm::pass_over` and `Dfa::pass_over` read the `Chars` that `pass`
   makes through `pikevm::read::<REV>` (`next`, or `next_back`, which is
   what `Rev`'s `next` calls), the direction a constant parameter where it
   was the iterator's type; the haystack is a ghost parameter. The DFA's
   pass reads by `while let` where it read by `for`.
2. *`enumerate`*, which vstd does not specify: in `Dfa::bits_at` and
   `Looks::fill_with`, the index counted by hand beside a `for` over the
   slice.
3. *A closure that captures a mutable reference*, which this Verus does
   not support: `with_rows` hands the step counter to its closure as an
   argument (its tests changed with it), and L0's runs anchored at one
   end, `(0..min).all(|_| it.next()...)`, are `for` loops over `0..min`
   (with `next_back` for the end, where it was `chars().rev()`).
4. *`str::split`*, which this Verus cannot specify (the `Pattern`
   trait's searcher is a generic associated type, on which it crashes):
   the gap shape's `split(..).any(..)` is out of line, in `any_line`,
   trusted. The gap's inner closure has its parameter and return types
   written out, for its precondition.
5. `SparseSet::new` is a free function, `sparse_set` (this Verus reports
   `cannot find function` for a postcondition on an associated function
   without a receiver, as smalti-json found); `NoRows::holds` names its
   parameters.
6. *The DFA validator* (compile time only): `windows(2).all(..)` is a
   loop, `increasing`, and `row` and `ends` saturate (Findings).

**What the changes compile to.** Each build compared function by function
(the bytes of every function of the library's objects, or of the linked
program with addresses masked), both trees built at one path so that the
package's metadata, and with it codegen partitioning, depend on the
source only:
- *The annotations alone:* the branch against itself with every
  `verus_keep_ghost` item stripped: all 798 functions of the release
  library byte-identical. The ghost code changes nothing.
- *json-schema-check's timed profile* (fat LTO, one codegen unit,
  `panic = "abort"`), a driver linking `Regex::new` and `is_match`,
  against master: identical are the program's `main`, which holds
  `Regex::is_match` with L0 and L1's search inlined, L3's search and
  closures, and `Boundary::holds`. Different are `Dfa::run_rows` (274
  instructions each, two zeroing instructions in another order and two
  registers swapped), the lookaround run's closure, into which the passes
  are inlined (1,450 instructions to 1,448: one spill and its reload
  gone, four zeroing instructions moved), and `Dfa::with_mode`, whose
  validator changed.
- *The default release profile* (16 codegen units, no LTO), the library
  against master: L3 (`search`, `is_match`, the three closures, `pass`),
  `set_contains`, `fixed_at` and `sparse_set` (`SparseSet::new`'s bytes)
  are identical; `Dfa::run_rows` has the same 1,002 bytes, two
  instructions in another order and a register renamed; `Dfa::pass`
  grows from 2,447 bytes to 2,490, the same mix of instructions to within
  three of each kind, scheduled and allocated otherwise; and L0, out of
  line before, is inlined into `Regex::is_match` (569 bytes and 4,073 out
  of line, to 4,171).
- *Forms tried and set aside:* `#[inline(never)]` on `Literal::is_match`
  gave back the default profile's layout but changed the timed one's
  (where master inlines L0), so it was dropped. `bits_at` by
  `while let` over `get(j)` changed `run_rows` (984 bytes); named locals
  for a symbol's class and bits changed it more (1,054), so the symbol
  stays one expression and a quantified lemma bounds it. In master's own
  `Dfa::pass_over`, `while let` in place of `for` alone moves it from
  2,447 bytes to 2,538.

Whether the lookaround pass's and `run_rows`' differences matter is for a
measurement to show (`PLAN.md`, Decisions, 2026-11-14); on the evidence
above both are scheduling and register allocation within one function,
with no instruction added on the matching path.

**Checks.** `cargo test --release` with Node.js and the data required:
every test passes, and the whole output, the conformance and differential
counts included, is master's line for line but for one resident-memory
reading. `cargo clippy --release --all-targets` with zero warnings,
`cargo fmt --check` (with `fuzz/` and `tools/ucd-gen/`), the `no_std`
build for `thumbv7em-none-eabi`, the generator's `--check`, and the
fuzzing configuration (`--cfg es_regex_fuzzing --cfg es_regex_reference`)
compiling.

## P2 (2026-11-14): the step bound, by a ghost counter (Verus)

The proof track's second rung (`PLAN.md`, "Proof track"), on P1's proof,
in place in `src/` behind `cfg(verus_keep_ghost)`. Not a measured change:
nothing was timed. `docs/VERIFICATION.md` ("What is proven (P2)") states
the bounds; this entry records how they were reached.

**Tool.** As P1 (Verus 0.2026.10.04.426d8b0, Z3 4.16.0, rustc 1.98.1).
`tools/verus.sh proof` verifies 106 items with 0 errors, then rejects all
25 broken copies (P1's 16 and P2's 9): every control caught. It takes
about two minutes, nearly all of it the copies.

**What is proven.** Counted where the fuzz target `bound` counts (every
`count.step()`), on n code points:
- L3's search takes at most L·(2n + 1) steps for an NFA of L
  instructions, a lookaround's pass on L3 at most L·(2n + 1) + n + 1, and
  each at most 4·(E + 1)·(n + 1) for every E with L <= 2·E: the fuzz
  target's bound for one rung;
- L1's search, search with rows and pass at most n + 1 table steps;
- `Nfa::check(e)` returns true only for an NFA of at most 2·e
  instructions, the L <= 2·E the L3 bound needs;
- each lookaround's row, as the plan computes it, within a pass's bound
  for its body's NFA.
The bound of a whole call, (k + 1) rungs, is the sum of these by reading,
not proven (below).

**The counter.** A tracked ghost counter (`Tracked<&mut nat>`) is passed
down the matching functions as a ghost argument, incremented beside each
`count.step()`, and each function ensures how far it moved. Ghost
*outputs* were tried first and set aside: this Verus cannot return one
from an early `return`, and the loops return early. The closure's count is
bounded by its set's growth (an instruction is popped only after it was
pushed, and pushed only when it entered the set), so the search's is at
most 2·L a boundary and a pass's 2·L + 1, kept as a ghost budget
(`bud = s0 + 2·L·i`) so that the loop invariants stay linear; a lemma
each turns budget and boundary count into the bound.

**Limits met.**
- *Ghost arguments from a closure.* This Verus renames a function called
  with a ghost argument twice when the call sits in a verified closure
  inside a verified function (`_VERUS_VERIFIED__VERUS_VERIFIED_...`, for
  free functions and methods alike), so no counter can be handed through
  the lookaround driver's closures (`with_rows`, `fill_with`). The
  functions they call start a counter of their own: `Pass::by_plan`
  asserts a pass's bound of its counter at its end, and the main pass,
  which was a `match` inside `run_in`'s closure, is a method,
  `Looks::main_pass`, whose callees bound it. So the (k + 1) rungs are each
  bounded, and their sum is read from the driver (each pass once, the main
  pass once), not proven.
- *A ghost argument needs a call of its own.* A call inside a condition
  (`cond && add_closure(..)`) or an assignment (`matched |= ..`) took it
  as the tail of a block, `cond && { add_closure(..) }`; the match arms
  that call a rung got braces.

**Code changes.** None changes a verdict. In the matching code: the blocks
and braces above, and `Looks::main_pass`. In the NFA's validator (compile
time only): the instructions counted by `(0..n).zip(..)` where
`enumerate` counted them, the last index tested by
`n.checked_sub(1) == Some(i)` where it was `i == n - 1`, a closure's types
written out for its postcondition, and the sets' order tested by a loop,
`ordered`, where it was `windows(2).all(..)`. One trusted specification
is added: `Result::is_ok_and`.

**What they compile to.** As at P1, both trees at one path, against P1 (on
master): under json-schema-check's timed profile (fat LTO, one codegen
unit) and in the default release profile alike, every function of the
matching code is identical, byte for byte or instruction for instruction;
only `Nfa::build`, into which the validator is inlined, differs (1,198
instructions to 1,197 under LTO). The ghost code alone changes nothing:
the tree against itself stripped of it, all 801 functions of the release
library byte-identical.

**Lines.** The verified functions now hold 867 lines of code; the proof
692 lines in place and 128 in `src/trusted.rs`: 0.80 lines of proof per
line of code in place, 0.95 with the trusted specifications.

**Checks.** As at P1: every test passes with Node.js and the data
required, the output master's line for line but one resident-memory
reading; clippy with zero warnings, `cargo fmt --check` (with `fuzz/`),
the `no_std` build, and the fuzzing configuration compiling.

## P3 (2026-11-30): the parser proved panic-free, overflow-free and terminating (Verus)

The proof track's third rung (`PLAN.md`, "Proof track"), in place in
`src/` behind `cfg(verus_keep_ghost)`, as P1 and P2. Not a measured
change: nothing was timed. `docs/VERIFICATION.md` ("What is proven
(P3)") states the claim and what it trusts; this entry records how it was
reached and what it changed in the code.

**Tool.** As P1 (Verus 0.2026.10.04.426d8b0, Z3 4.16.0, rustc 1.98.1).
`tools/verus.sh proof` verifies 200 items with 0 errors in about ten
seconds, then rejects all 43 broken copies of `src/` (P1's 16, P2's 9,
P3's 18): every control caught, each by the error it names
(`docs/VERIFICATION.md`, "Controls"). The whole gate takes about twelve
minutes, nearly all of it the copies.

**What is proven.** `parse::parse` returns on every pattern and every
`Options` without a panic or an overflow, and the tree it returns has
every child before its parent (`Ast::wf`).
- *Reading.* `peek` returns a character exactly when one begins at `pos`,
  and it ends within the pattern; that is proven from vstd's model of a
  `str` as the UTF-8 encoding of its code points, with `str::get`'s
  specification (below). So `bump` and `eat` move `pos` on and keep it
  within the pattern, and the main loop's measure, the bytes left,
  decreases at every iteration that does not return. Every loop that reads
  the pattern (a group name, a class, `\u{...}`, a decimal escape, a
  property's words, the modifiers) ends the same way.
- *The arena.* Folding an alternative or a disjunction never indexes past
  `children`: the node ids held in `children`, `terms` and `alts` are no
  more than the nodes made, so a list's `u32` offset is exact, and every
  open group's alternatives begin within `alts`, an inner group's no
  earlier, so closing a group always folds at least one alternative.
- *The duplicate names' walk* ends because every node's children come
  before it, which the parser maintains for each node it makes: the walk
  replaces a node on its stack by its marker and its children, and a
  measure weighing a node b^(id + 1), with b above any node's number of
  children, decreases.
- *Arithmetic.* `pos` and every offset plus a few bytes stay within
  `isize::MAX`; the group count stays within `pos`, so the duplicate
  names' tables (`group_count + 1` entries) cannot overflow on a 32-bit
  target; `\u{...}`'s value stays within 0x10FFFF as digits are read; a
  surrogate pair's code point is at most 0x10FFFF; the running bound on E
  within its limit.

**Findings.**
- No reachable panic or overflow was found. The parser already read by
  `get` or within bounds, but three of those bounds rest on invariants the
  code kept without stating them, which the proof now states
  (`Parser::wf`): the held ids never outnumber the nodes (else a list's
  offset could saturate and an index pass the end), a group's alternatives
  begin within `alts` (else folding a disjunction of none would index
  `children` at its end), and the group count stays within `pos` (else
  `group_count as usize + 1` could overflow on a 32-bit target).
- `Ast`'s documented shape, children before parents, which lowering's
  walks over indices rely on, is now proven of `parse`'s result rather
  than read from the code.
- One trusted specification was strengthened: P1 took `str::get` only to
  return; it is now specified as vstd specifies `<[T]>::get`, by the
  index's `SliceIndex::get`, whose specifications for `str` vstd already
  has. One axiom was added, `axiom_str_bytes`: a `&str` holds at most
  `isize::MAX` bytes. It implies P1's `axiom_str_len`, which stays as it
  is.

**Taken by contract** (`docs/VERIFICATION.md`, "What it trusts"):
`unicode::lookup` and `unicode::lookup_lone` (binary searches of the
generated name tables, statics this Verus does not bring into a proof:
annotating them would mean changing the generator's output), and
`unicode::id_sets` (no input; it decodes two fixed generated tables, with
closures that capture mutable state, which this Verus does not support).
Tried first and set aside: `lookup` and `lookup_lone` verified as they
are; once their `map(Property::GeneralCategory)` and the like, a
constructor as a function value, which this Verus does not support, had
been written as closures, Verus stopped at the tables themselves
(`cannot find constant`), and both changes were reverted.

**Lines.** `parse.rs` holds 1,084 lines of code, all of it verified (1,053
before; the 31 more are the code changes below), not counting blank lines
and comments, nor the three short functions outside it (`Error::new`,
`Error::span`, `CodePointSet::contains`). The proof adds 660 lines in place
(600 in `parse.rs`, 40 in `ast.rs`, the rest attributes and imports) and 102
in `src/trusted.rs`: 0.61 lines of proof per line of code in place, 0.70
with the trusted specifications (P1: 0.58 and 0.73; P2: 0.80 and 0.95).

**Code changes the verifier needed.** None changes a verdict, an error or
its span (the test output below is master's). Each is the form, among
those this Verus accepts, closest to the code before:
1. `Parser::new` is a free function, `parser`: on an associated function
   without a receiver, `verus_spec`'s `ensures` makes this Verus report
   `cannot find function` (as P1's `sparse_set`).
2. `eat` matches `Some(x) if x == c` where it tested
   `self.peek() == Some(c)`: vstd does not specify `==` on `Option<char>`
   (`char` has no `PartialEqSpec`), and the length stepped needs `c` to be
   the character found. For the same reason (on `Option<&u8>`), the braced
   quantifier's closing brace is tested by `matches!(.., Some(b'}'))`
   where it was `!= Some(&b'}')`.
3. The braced quantifier's `digits` is a function with a loop, where it
   was a closure over `take_while(..).count()` and a `fold`, which vstd
   does not specify; `property`'s `word` is a method, where it was a
   closure taking the parser. Neither closure could carry a specification:
   an attribute on a closure bound by `let` is unstable Rust.
4. The three closures that read a hex digit (`\x`'s two, `\u{...}`'s
   loop) have their return type written out, and `\x`'s their parameter
   (`x: &u8` where it was `&x`): this Verus's specification of a closure,
   that the digit is below 16, needs both.
5. `modifiers` reads its two sides by index, where it destructured
   `let [add, remove] = sides` (slice patterns are not supported), and
   `finish` binds `let mut p = self`, where it took `mut self` (not
   supported).
6. In `check_duplicate_names`: `names_repeat`, a loop, where it was
   `windows(2).any(..)`; the position counted by hand, where it was
   `enumerate`; and the children pushed by a loop from the last, where it
   was `stack.extend(kids.iter().rev().map(..))` (vstd specifies neither
   `Vec::extend` nor `Rev` of a slice's iterator). The order of the pushes,
   and so the walk, is unchanged.
7. `PROPERTIES_OF_STRINGS` is `[&'static str; 7]`, the lifetime its
   elements had anyway, because this Verus turns a constant into a
   function, where it cannot be elided; clippy's
   `redundant_static_lifetimes` is allowed there.
8. `parse/tests.rs` calls `parser` for `Parser::new`.

**What the changes compile to.** As at P1, each tree built at one path,
function by function:
- *The annotations alone:* the branch against itself with every
  `verus_keep_ghost` item stripped: all 796 functions of the release
  library byte-identical.

Against master, addresses and symbol hashes masked:
- *json-schema-check's timed profile* (fat LTO, one codegen unit,
  `panic = "abort"`), a driver linking `Regex::new` and `is_match`: the
  program's `main`, which holds `Regex::is_match` and the rungs inlined
  into it, and every other function of es-regex's are identical (124);
  only the parser differs, `parse` (4,267 instructions to 4,176), `eat`
  (61 to 57), and `property`'s closure, now the method `word`.
- *The default release profile* (16 codegen units, no LTO), the library:
  709 functions identical. Different: `parse` (4,328 instructions to
  4,358, the parser inlined into it), `eat` (54 to 57), `property` (the
  same 566 instructions, calling `word`), the closure that became `word`,
  the instances of `Rev`, `Map` and `extend` that `check_duplicate_names`
  used and `partition_point`'s instance renamed with its closure's number;
  and one instance outside the parser, `Vec<u32>::extend` from a reversed
  copied slice iterator (`analysis.rs`, at compile time), 68 instructions
  to 66, registers and order only, whose `Rev::fold` and `size_hint` the
  parser's instance no longer shares. No matching function differs.

**Checks.** `cargo clippy --release --all-targets` with zero warnings;
`cargo fmt --check` in the crate, `fuzz/` and `tools/ucd-gen/`; the
`no_std` build for `thumbv7em-none-eabi`; the generator's `--check`; and
the fuzzing configuration building (`tools/fuzz.sh build parse`).
`ES_REGEX_REQUIRE_NODE=1 ES_REGEX_REQUIRE_DATA=1 cargo test --release
--no-fail-fast` fails three tests, `node_differential::against_v8`,
`case_folding_against_v8` and `properties_against_v8`, identically on
master: the build container's Node.js is now 22.22.2 (installed there on
2026-11-14), not the 22.19.0 that `tools/fetch_node.sh` installed, and its
V8 has the Unicode 17.0.0 data, so 156 listed disagreements, every one of
them of the Unicode-version kind (scripts and case foldings new in 17.0.0),
now agree; there is no new disagreement. Every other test passes, and the
whole output, sorted, is master's line for line. The fuzz target `parse`,
in a smoke run (`tools/fuzz.sh run parse`, 60 seconds, one job), replayed
its corpus of 15,468 inputs through the new parser in 550 seconds without
a failure; the time limit passed during the replay, so no mutation was
run, and a campaign is pending (`PLAN.md`, proof track).

**After the round (2026-11-30 and 2026-12-01).** The campaign: the `parse`
target on P3's tree (`5a0a884`), `tools/fuzz.sh run parse -jobs=8
-workers=8 -max_total_time=3600`, in one lock hold from 04:38 UTC: every
job ran its hour and exited 0, 1,822,798 inputs in all (60 to 65 a second
a job), no crash, timeout or artifact; coverage from 6,790 to 6,995
edges, the corpus, as libFuzzer merges it, from 4,608 inputs to 5,713
(log `data/fuzz-campaign-2.txt`, not committed). The Node.js pin moved to
22.22.2 (`PLAN.md`, Decisions, 2026-11-30): the 156 entries removed from
`tests/node/` (64 disagreements, 56 foldings, 36 property values) are
exactly the ones the three tests reported as agreeing, and with them the
three tests pass; no disagreement was added.

## P3b (2026-12-01): the rest of construction proved panic-free, overflow-free and terminating (Verus)

The proof track's rung P3b (`PLAN.md`, "Proof track"), from master
`f3021bb`, in place in `src/` behind `cfg(verus_keep_ghost)`, as P1 to P3.
Not a measured change: nothing was timed. `docs/VERIFICATION.md` ("What is
proven (P3b)") states the claim, the contracts between the stages and what
the proof trusts; this entry records how it was reached and what it
changed in the code.

**Tool.** As P1 (Verus 0.2026.10.04.426d8b0, Z3 4.16.0, rustc 1.98.1). On
the merged tree, `tools/verus.sh src/lib.rs` verifies 593 items with 0
errors (P3: 200). P3b's controls are 97 broken copies of `src/`
(`tools/verus.sh p3b`), named by module: f, lowering and the integration,
17; g, the backreference product, 19; h, the NFA's construction, 13; i,
the DFA's construction and minimisation, 16; j, the analysis and the
plan, 17; k, the sets and the Unicode decoding, 15. Each module's controls
were caught on its own branch, each by the error it names
(`docs/VERIFICATION.md`, "Controls"; for several of the i controls Verus
also reports its resource limit in the broken copy), and the f, i and k
controls (48) again on the merged tree before the last two merges. The
whole gate, `tools/verus.sh proof` (P1's 16 copies, P2's 9, P3's 18 and
P3b's 97, 140 in all), on the merged tree (256c2eb): 593 items verified,
then every one of the 140 copies rejected, each by the error
`docs/VERIFICATION.md` names, in 1 hour 37 minutes (2026-12-02, 05:25 to
07:02 UTC), its first half hour shared with the fuzz smoke runs. The
first attempt stopped before it ran a copy: P3b's `j13` no longer applied
once `Looks::new` was an associated function again (its loop four spaces
deeper); its pattern was moved with it.

**Method: the interfaces by contract first.** The rung was estimated at
five times the parser's size, so it was split by module along the stages of
`Regex::build`, with the interfaces between the modules fixed before any
module was proven. Three commits made the IR visible to the proof with its
shape, `Ir::wf`; stated every contract that one module needs of another,
each first taken by contract (`external_body`, marked TEMPORARY) while no
verified code called it (`Regex::build` was not yet verified), so that no
claim rested on it; and brought the fixed sets and the IR's accessors into
the proof. Each module was then proven on a branch of its own against those
contracts, its proof replacing its contracts, and the branches were merged
one at a time. At the merges:
- the trusted specifications that several modules had each written
  (`BTreeMap::entry` and its `Entry` type three times, `split_last` and
  `mem::replace` twice each) became one each, in a section of
  `src/trusted.rs` for what several modules call, the strongest kept and
  none weakened that a module needed;
- two axioms with the same claim, that a run of intervals holds at most
  `isize::MAX / 8` of them, one for a slice (the DFA's) and one for a
  vector (the sets'), were named apart (`axiom_intervals_len`,
  `axiom_interval_vec_len`), since a proof cannot take a vector's slice;
  control k04 with them;
- three functions to which two modules had each given a contract kept the
  stronger, which says what the other did: `CodePointSet::ranges` (the
  sets' `r@ == self@` over lowering's `spec_ranges`), `Ir::list` (the
  product's, with the list's length, over the analysis's) and `Dfa::bytes`
  (the DFA's `r == self.size()` over the plan's, which had none);
- `subsets`, the DFA's subset construction, which verified on its branch,
  ran past Verus's default resource limit in the merged crate, whose other
  modules' facts are in the solver's context too: it is proven in a solver
  of its own (`verifier::spinoff_prover`), with no change to its code.

**What is proven.** `Regex::new` and `Regex::with_options` return on every
pattern and every `Options` without a panic or an overflow, and every
`Regex` they return has `Regex::wf`, which `is_match` requires: the
boundary P1 read from the code is proven, up to the items taken by
contract (below). By module:
- *Lowering* (`ir.rs`): `ir::lower` and everything it calls (`ast_node`,
  `too_large`, `push`, `size_of`, `pop_result`, `charge`, `work`,
  `property`, `set_node`, `build_set`, `too_many_ranges`, `enter`, `exit`,
  `perl_set`), from `Ast::wf` to `Ir::wf`, `Ir::within(opts)` and
  `Ir::refs_within`; and `Ir::sizes`, a size for every node. The walk ends
  by P3's measure (b, the AST's child entries plus 3), with P3's lemmas
  adapted; the results' discipline is the invariant `walk_ok`; E is carried
  as `pending`, the sum of the results' sizes, with the nodes at most
  `pending` and `pending` at most `max_expanded_size`. P3's `Ast::list`,
  its code unchanged, says what it returns (the list, where it lies within
  `children`), and `Ast::items` is verified.
- *The integration* (`lib.rs`): `Regex::new`, `with_options` and `build`
  ensure `Regex::wf`, through the stages' contracts; `Plan::new`, that a
  DFA it plans has `Dfa::wf` and that it plans no lookarounds. A false
  postcondition put on `Regex::new` was rejected, a check that the
  contracts it rests on are not vacuous. No code changed: the `too_large`
  closure, `map_err`, `into`, `==` on `PatternClass` and
  `Options::default()` verified as written.
- *The backreference product* (`backref.rs`), from the `Build`'s creation
  to the output IR: `powers`, `set_size`, `canonical_size`, the errors,
  `Ctxs::new`, `charge` (the work's only writer: on success it grew by the
  charge, within `max_backref_work`), `node`, `push` (a set node's count
  within `max_set_ranges`), `out_list`, `list`, `concat`, `alt`, the set
  slots, `single`, the contexts (`intern`, `with`, `project`), `reader`,
  `subst`, `copy`, `copy_seq`, `cartesian`, `paths`, `restrict`, the
  prefixes (`fork`, `fork_depth`, `take_fork`, `lift`, `chain`), the
  merging (`merge_one`, `merge`, `finish_entry`, `merge_outputs`),
  `is_spine`, `eval`, `finish` and `product`, which requires `Ir::wf` and
  ensures of its output `Ir::wf`, E' within `max_backref_product` and
  `max_expanded_size`, and at most 2·`max_backref_product` nodes. The
  invariant is `Build::wf` (`docs/VERIFICATION.md`), with frames saying
  what a call may change (`after`: the arena only grew, the work did not
  shrink; `kept`; `charged`), and every id a function holds below the
  arena's length. Termination: `subst`, `restrict`'s odometer and
  `merge_one`'s rounds by the work left, every step or string charged;
  `copy`, `copy_seq`, `paths` and `finish` by P3's walk measure over the
  arena as the walk began (b, the children plus 3); `chain` because a
  prefix's parent comes before it; `eval` lexicographically, by the work
  left and then its frames' weight (b = 2·children + 4).
- *The NFA's construction* (`nfa.rs`): `Nfa::new`, `body`,
  `body_as_written` and `build`, which ensure `Nfa::check`'s bound (2·E,
  or 2·E_m for a body) and the lookarounds read; `match_last` (which
  requires an instruction), `own_sets`, `has_looks` and the `Builder`
  (`emit`, `pop`, `child`, `nth`, `build`, `step`). The task stack's
  weights have base b = 2·|children| + 2·`u32::MAX` + 4. `Nfa::check` and
  the pike VM are untouched.
- *The DFA's construction and minimisation* (`dfa.rs`): `Dfa::new`,
  `build` and `with_mode`, which ensure `Dfa::wf`, the state and byte
  budgets, the mode's limit on ids (2^15 for a pass, 2^16 for a search),
  1 to `MAX_CLASSES` classes and the work (neither shared counter grows,
  and on success the alphabet spent at most `ALPHABET_WORK` and the
  construction at most `max_dfa_states`·`WORK_PER_STATE`); `Work::one`;
  `anchored`; the accessors (`Dfa::states`, which requires `Dfa::wf` for
  its shift, `classes`, `bytes`, `Alphabet::len`, `Alphabet::bytes`); the
  alphabet's `Refiner` (`refine`, `refine_all`, `finish`); the closures'
  `Closer`; `construct`, `subsets` and `Budget`; `minimise_table` and
  `Partition`. In the postconditions, 0x1_0000 and 0x8000 are
  `MAX_STATE_IDS` and `MAX_PASS_STATE_IDS` written out: Verus refuses a
  private constant in a `pub(crate)` function's `ensures`. P1's `Dfa::wf`
  is unchanged.
- *The analysis, L0's sets and the lookarounds' plan* (`analysis.rs`,
  `literal.rs`, `look.rs`): `analyse`, `anchoring`, `open`, `items`,
  `as_set`, `as_set_kind` (whose measure is lexicographic, a first-round
  flag and then the weights, since the kind it starts from may hold
  anything), `single`, `literal`, `literals`, `shape`, `fixed` and `gap`;
  `CharSet::new`; `Looks::new` (one pass per lookaround, `Looks::wf`),
  `Shared::new` (the automata counted as given), `Shared::build` (the
  options unchanged but the bytes left, which do not grow; neither work
  counter grows; one automaton fewer left; a DFA built has `Dfa::wf`),
  `reads` and `only_at_start`. The passes, the rows and the matching are
  untouched.
- *The sets and the Unicode decoding* (`set.rs`, `unicode/`):
  `CodePointSet`, with a closed view (its intervals) and `wf`, and `new`,
  `all`, `from_ranges`, `normalize`, `ranges`, `is_empty`, `union`,
  `intersection`, `complement` and `push_clipped`; `codec`'s `varint`,
  `interval` (new), `decode`, `key`, `entries`, `other` and `fold`;
  `unicode`'s `decode`, `load` (new), `property_set`, `case_closure`,
  `simple_fold`, `id_sets` (trusted at P3) and `id_set` (new). The key
  step: a merge (`normalize`, `union`) keeps what it builds a set whatever
  order it takes the intervals in, each being appended past the last or
  merged into it, so `normalize` needs only that `sort_unstable` permutes,
  not the order it leaves. These modules verify with Verus's resource
  limit lowered to 3 (`--rlimit 3`).

**Findings.**
- The proof needed no fix to the code it covers: every change below is a
  form the verifier needed, and none changes a verdict, an error or its
  span.
- The class check, which is not proven, had one unguarded index (since
  guarded; `PLAN.md`, Decisions, 2026-12-02): `let
  first_matched = if backward[a as usize] { .. }` is evaluated even when
  the lowest common node `a` of a group and a backreference that names it
  is `NONE` (`u32::MAX`), out of range, so a panic, if the two lie under
  different roots. Lowering makes one node per syntax node, each taken by
  its parent, so no parsed pattern is expected to reach it; but it is
  untested, and `Ir::wf` does not say that the IR is one tree. The guard
  `lca_concat && (if backward[a as usize] { pa > pb } else { pa < pb })`
  was proposed, not made in the proof's round: the function is trusted,
  and the guard is not a change the verifier needed. It was made
  afterwards, as `lca_concat && if backward[a as usize] { .. }`, gated
  and fuzzed with the rest of P3b (`PLAN.md`, Decisions, 2026-12-02).
- Two facts of the proven product rest on the class check's contract: the
  work's starting value, within `max_backref_work`, from which the
  termination measures count down; and `fork`'s `f.depth + 1`, which
  cannot overflow because there are fewer prefixes than units of work,
  at least one charged when the spine holds a node.
- Some of construction's allocations are bounded by no limit of
  `Options`, the largest `cartesian`'s (Limits).

**Limits.** What each limit of `Options` is proven to bound:
- `max_expanded_size`: E and the nodes of lowering's IR, and the product's
  E'; with the NFA's 2·E, every NFA of a pattern within
  2·`max_expanded_size` instructions, a body's within twice its entry of
  `Ir::sizes`.
- `max_lookarounds`: lowering's count; `Looks::new` makes one pass per
  lookaround, and every NFA reads the count it was given.
- `max_set_ranges`: lowering's intervals stored and its set work. The
  product checks it at each set node it builds (`push`), with no statement
  of its output: its count starts at the input's `set_work`, which `Ir::wf`
  does not bound, and the output's `set_work` is copied from the input's.
- `max_backref_work`: kept by `Build::wf` after every successful step, and
  the termination measure of `subst`, the odometer, `merge_one` and
  `eval`; its starting value is the class check's contract; not a
  postcondition of `product`, whose output does not carry the work.
- `max_backref_product`: the arena's nodes at most those built, and those
  at most the limit, throughout; the output's nodes at most twice it, its
  E' at most it.
- `max_backref_values`: not proven; only the class check enforces it.
- `max_dfa_states`, `max_dfa_bytes` and the DFA's work: each DFA within
  them (`with_mode`); the shared budget's bytes left and work left never
  grow, the automata left count down, and the share divides by the
  automata left, at least one. That the bytes of all a pattern's DFAs are
  within `max_dfa_bytes` is not stated (Left open).

What no limit bounds in the proof (vstd models neither an allocation's
failure nor the panic of a capacity past `isize::MAX` bytes):
- *The product:* `cartesian`'s `Vec::with_capacity(a.len()
  .saturating_mul(b.len()))`, asked for before anything is charged,
  bounded only by about `max_backref_work`²/4 entries, which could pass
  `isize::MAX` bytes on a 32-bit target. That the class check's limit on
  values bounds it by `max_backref_values` is a hypothesis, neither proven
  nor tested. Bounded only indirectly, by the work: the output's
  intervals, the interned contexts and their maps, the values, the
  prefixes, `eval`'s frames and results. `finish`'s order, stack and two
  `with_capacity(order.len())`: at most twice `max_backref_product`, by
  the count. The class check, unproven: six `vec![..; n]` over the input's
  nodes and three over `group_count + 1`.
- *Lowering:* the memo tables (`properties`, `by_source`, `by_ranges`),
  whose keys hold copies bounded by the source and the charged work, not
  by a check; the class loop's `v` and `seen`; the names, cloned from the
  AST; the walk's stack, bounded only through termination.
- *The NFA:* the builder can emit up to about `u32::MAX` instructions
  before the 2·E check refuses; the bound holds of the result only.
- *The DFA:* sized by the NFA or the sets, which upstream limits bound, not
  proven here: the closures' stamps and sets (one per instruction) and
  stack; `bit_of` (one per lookaround the NFA reads, a count not checked
  here); `looks` (one per lookaround instruction before deduplication);
  `sets` and `set_ids` (one per distinct set, the keys borrowed); `holds`
  (32 bytes per distinct set); `found` and the keys of `ids`, each state's
  instruction list, up to `max_dfa_states` times the instructions
  (`max_dfa_bytes` counts only the tables); per state, `by_move`, `moved`,
  `seeds` and `state`. Bounded: the alphabet's vectors (charged before
  they are allocated, within `ALPHABET_WORK`), the closures' outputs
  (groups times width, at most 255·64), and the minimisation's
  (proportional to the tables it is given).
- *The analysis and the plan:* `literal`, `fixed` and `gap` push a
  repetition's `min` elements per item, bounded only through lowering's
  check on E, which `Ir::wf` does not state; the walks visit a node once
  per path, which would be exponential if a child were shared by several
  parents, which `Ir::wf` does not exclude; `vec![None; k]`, `reads`'
  `vec![false; k]` and `with_capacity(k)`, sized by `ir.lookarounds`,
  which lowering bounds; `only_at_start`'s stack, of the order of the
  instructions, not stated.

**Taken by contract** (`docs/VERIFICATION.md`, "What it trusts"):
- `classify`, the class check: the first part of `product`'s body, now a
  function of its own returning a new private struct, `Checked`, with
  `languages`, which only it calls. Its contract says the two facts the
  construction needs, each plain in its code: on success, the work within
  `max_backref_work`, and some work charged if the spine holds a node.
  What stands in the way of its proof: the closure `charge` captures the
  work mutably, which this Verus does not support, so every charge would
  change form; five `let .. else { continue }` in `for` loops (no
  `continue` in a `for` loop here); `Ir::groups` returns an `impl
  Iterator` with no contract; iterator chains this vstd does not specify
  (the readers' `filter(..).filter_map(..).collect()`); `languages`'
  closure `mark_kid`, with a `&mut Vec` parameter; facts beyond `Ir::wf`
  that its indexing rests on (a set's intervals ordered, a repetition's
  `min` at most its `max`, `Ir::set`'s result within `ranges`); and an
  invariant of the parent and depth tables for the walks to the lowest
  common node, yet to be written. A round of its own, at xhigh.
- `into_entries` and `next_entry`, the calls `m.into_iter()` and
  `it.next()` of a `for` loop over a map by value: the iterator is of the
  map's entries; an entry yielded is a key of the map with its value,
  under the laws of the key's order; and the entries left decrease. No
  more than `BTreeMap::into_iter`'s documentation, and a map's finiteness.
  Tried first and set aside: a specification of `<BTreeMap as
  IntoIterator>::into_iter`, which this Verus accepts but whose
  postconditions never reached a call (cause not found), and a `for` over a
  wrapper, for which `btree_map::IntoIter` has no iterator laws.
- The readers of the generated tables (`gc_leaves`, `gc_groups`,
  `scripts`, `scx_listed`, `scx_added`, `binary`, `fold_inverse`,
  `fold_tables`, `id_tables`), each only returning `&tables::X` or the two
  indices, claiming nothing of their contents: Verus refuses the generated
  statics (`cannot find constant`) and the two index constants (declared
  outside `verus!`).
- The fixed sets of `set.rs`, constants the proof takes as some slice,
  since this Verus cannot coerce an array to a slice in a constant.

**Lines.** Counted as at P3, not counting blank lines and comments, a line
inside a `cfg_attr(verus_keep_ghost, ...)` attribute, a
`#[cfg(verus_keep_ghost)]` item or a `verus!` block counting as proof;
whole files, against master `f3021bb`:

| file | code before | code after | proof before | proof after |
|---|---:|---:|---:|---:|
| `ir.rs` | 864 | 874 | 3 | 837 |
| `ast.rs` | 99 | 99 | 40 | 46 |
| `backref.rs` | 1,912 | 1,987 | 2 | 1,743 |
| `nfa.rs` | 661 | 670 | 21 | 446 |
| `dfa.rs` | 1,238 | 1,322 | 196 | 1,255 |
| `analysis.rs` | 314 | 360 | 0 | 297 |
| `literal.rs` | 392 | 392 | 31 | 32 |
| `look.rs` | 587 | 590 | 122 | 200 |
| `set.rs` | 326 | 337 | 5 | 354 |
| `unicode/mod.rs` | 216 | 243 | 7 | 99 |
| `unicode/codec.rs` | 75 | 78 | 0 | 44 |
| `lib.rs` | 439 | 439 | 22 | 43 |
| in all | 7,123 | 7,391 | 449 | 5,396 |

The files hold 7,391 lines of code (the 268 more are the code changes
below); the proof adds 4,947 lines in place and 243 in `src/trusted.rs`
(230 to 473, all of them trusted specifications): 0.67 lines of proof per
line of code in place, 0.70 with the trusted specifications (P3: 0.61 and
0.70; P1: 0.58 and 0.73; P2: 0.80 and 0.95). The code counted is the
files', the matching code that `dfa.rs`, `look.rs` and `literal.rs` also
hold included, so construction's own ratio is higher.

**Code changes the verifier needed.** None changes a verdict, an error or
its span (the tests below). Each is the form, among those this Verus
accepts, closest to the code before, and each is recorded in place
(`// Verus (P3b)`). Common to several modules:
1. *Associated functions without a receiver.* A postcondition on one
   makes this Verus report `cannot find function` (P1's `sparse_set` and
   P3's `parser` became free functions for it). The form that works was
   found here: `#[cfg_attr(verus_keep_ghost, allow(unused,
   verus_impl_method_marker))]` before the function's `verus_spec`, which
   tells the specification macro that the function is a method of its
   impl; plain rustc never sees it. So the constructors stay associated
   functions, at master's places, with master's documentation and
   callers: `Regex::new`, `with_options` and `build`, `Plan::new`,
   `Nfa::new`, `body`, `body_as_written` and `build`, `Dfa::new`, `build`
   and `with_mode`, `Looks::new`, `Work::one`, `Ctxs::new`, `Shared::new`,
   `Partition::new`, `Refiner::new` and `CodePointSet`'s. Set aside: free
   functions, the first form (they compiled byte-identically to master's
   associated functions up to the symbols' names), and an impl block
   marked `verus_verify`, which reports `Multiple #[verus_spec]
   attributes` when its methods' specifications are behind `cfg_attr`.
2. *Iterators this vstd does not specify* (`fold`, `Rev` of a slice's
   iterator or of a range, `enumerate`, `zip`, `peekable`, `chunk_by`,
   `unzip`, `take_while(..).count()`, `filter_map(..).collect()`,
   `map(..).max()`, `flatten`, `extend` of an iterator, a collect into an
   `Option<Vec<_>>`, `rposition`, `drain`, an array's iterator): loops,
   by index or counting down, over the same elements in the same order,
   with room reserved first where `extend` or `collect` reserved it.
3. *Closures:* one that captures a mutable reference (this Verus supports
   none) became a function or a method; one that needs a specification has
   its parameter and return types written out (this Verus takes a
   specification only on such a closure), and since an attribute on a
   closure bound by `let` is unstable Rust, it carries its specification
   as the tail of a block or is written inline.
4. *Forms this Verus does not support:* `continue` in a `for` loop (an
   `if` or `else` block instead), slice patterns (a match on the length,
   or reads by index), a destructuring assignment (separate stores), a
   `mut self` parameter (a local).
5. *Lints:* Clippy's `explicit_counter_loop` (`restrict`, `finish`,
   `Refiner::finish`, `construct`, `subsets`, `minimise_table`),
   `too_many_arguments` (`subsets`), `redundant_closure` (lowering's
   repetition bound), `needless_range_loop` (`Looks::new`) and
   `redundant_static_lifetimes` (the fixed sets) are allowed where these
   forms need it.

By module:
- *The base.* The fixed sets (`DIGIT`, `WORD`, `WORD_IGNORE_CASE`,
  `SPACE`, `LINE_TERMINATOR`) are spelt `&'static`, the lifetime they had
  anyway, because this Verus turns a constant into a function, where it
  cannot be elided (as P3's `PROPERTIES_OF_STRINGS`). `Ir`'s derived
  `Clone` is `external_derive(Clone)`: this Verus does not support the
  `Clone` of its fields.
- *Lowering.* `Ir::sizes` sums a list by a `for` loop, where it was
  `.iter().fold(..)`; `enter` pushes a list's children by a loop from the
  last, where it was `for &c in list.iter().rev()`, in the same order;
  four closures (`lower`'s E, `push`'s `filter`, `exit`'s list and
  repetition sizes) have their types written out and a specification; the
  repetition's bound is `max.map(|m| u32::try_from(m)).transpose()`,
  where it passed `u32::try_from` itself, which this Verus cannot take as
  a value (`Option::transpose` is trusted; a hand-written match was set
  aside as the bigger change).
- *The product.* `set_size`, a loop for `fold`; `concat`, `alt` and the
  ends of `subst`, `copy` and `finish`, a match on the length for one on
  the slice; `reader`, `.find(..).copied()` for `.copied().find(..)` (a
  provided method of `Iterator` cannot be given a specification);
  `copy_seq`, a loop for `map(|&n| self.copy(n)).collect()`, a closure
  capturing `self` mutably; `paths`, `for mut k in kids { all.append(&mut
  k) }` for `into_iter().flatten().collect()` and
  `extend_from_slice(&pow)` for `extend(pow.iter().cloned())`;
  `restrict`, a counter for `enumerate`, `cps.iter_mut()` for `&mut cps`,
  and a loop for `zip(..).filter_map(..).collect()`; `restrict`,
  `merge_one` and `merge`, `while let Some(..) = next_entry(&mut it)` over
  `into_entries(map)` for `for (k, v) in map` (above); `fork`, `chain` and
  the end of `finish`, a match for a chain of `map`, `and_then` and
  `ok_or_else`, whose closures cannot carry the fact the proof needs, with
  the same error in each failing case; `lift`, `extend_from_slice` for
  `extend`; `merge_one`, a loop for `map(..).max().unwrap_or(0)`; `merge`
  and `eval`, `let mut v = ..?; out.append(&mut v)` for `out.extend(..?)`;
  `merge_outputs` and `product`, loops of `push` with `with_capacity` for
  `into_iter().map(..).collect()`, and in `product` a loop for
  `values().fold(..)`; `eval`, the node's kind in a local before the
  match, the concatenation's and alternation's arms as blocks, and an
  `else` for a `continue` in a `for`; `finish`, `self` by value and a
  local count for `mut self` and `self.built`, and a loop of `insert` for
  `enumerate().map(..).collect()`. `product` is split at the `Build`'s
  creation into `classify` and `product`: the class check's tables
  (`parent`, `depth`, `inside`, `backward`, `group_node`) are freed when
  `classify` returns rather than when `product` does, and the order of the
  errors is unchanged. `Out`'s fields are written out where it was
  `Out::default()`, whose derived `default` carries no postcondition here
  (the derive, which nothing else used, is gone), and `Ctxs::new()`
  replaces `impl Default for Ctxs`, its only use (a postcondition on
  `Default::default` in an impl is refused: the whole impl must then be
  verified, and `verus_spec` is there twice). `eval`'s measure over
  sequences of weights ran out of resources; the weights are numeric
  functions with a lemma per step, and the function still needs
  `verifier::rlimit(400)`, about a minute on its own.
- *The NFA.* `(0..len).rev()` and `init.iter().rev()` are loops counted
  down by hand, with the same pushes and splits in the same order;
  `match_last` binds `let mut this = self` where it took `mut self`,
  moves the instructions out by `split_off(1)` where it was
  `drain(1..).collect()`, and renumbers through `iter_mut()` where it was
  `&mut insts` (tried and set aside: `drain`, unspecified; `for inst in
  &mut insts`, whose invariant failed; `iter().rev()`, unspecified);
  `Builder::nth`'s closure has its types written out, for its
  specification.
- *The DFA.* `minimise_table`: the runs of equal outputs by a loop, where
  they were `chunk_by`; the indices by hand, where they were
  `enumerate().filter(..)`; the transition's target inline, where it was a
  closure bound by `let` (its bound would need a specification there);
  tried and set aside, a spec function `shaped` for its postcondition (the
  existential through it did not verify; it is written inline).
  `Refiner::refine`: its two loops over `cls.iter().zip(&inside)
  .enumerate()` are `for k in 0..cls.len()` with `let (Some(&c),
  Some(&inn)) = (cls.get(k), inside.get(k)) else { break; }`, stopping
  where the shorter ends as `zip` did, and their `continue`s are `if`
  blocks. `Refiner::finish`: the index by hand for `enumerate`, and loops
  for `rep.into_iter().collect::<Option<Vec<u32>>>()` (the first class
  without a code point still refused, as the collect stopped there) and
  for the kinds' and bitmaps' `map(..).collect()`. `construct`: a loop
  for the lookaround indices' `filter_map(..).collect()`, two counters by
  hand for `enumerate`, and the immediately called closure that refined
  the alphabet (it captured the refiner mutably) became the method
  `Refiner::refine_all`; it hands `looks.len()` on. `subsets` takes
  `bits` from `construct` where it counted them again by
  `closer.bit_of.iter().filter(|&&b| b != NO_BIT).count()`, the same
  number (the indices are deduplicated, each given a distinct bit below
  `MAX_LOOK_BITS`, never `NO_BIT`, one out of range already refused);
  loops for `unzip`, for `map(position).collect()` and for `rposition`,
  with `matches!(.., Inst::Match)` for `== Inst::Match`; `resize` for
  `extend(repeat_n(..))`; a counter for `enumerate`; the rest of a
  symbol's loop under `else` where it followed a `continue`; `|&w| w &
  bit != 0` for `|w| ..` (this Verus's rustc panics with "bitwise AND for
  this type not supported" on `&u64 & u64`); the closures `bytes_for` and
  `intern` became methods of a new private struct, `Budget` (`intern`
  captured the map of ids mutably; both need specifications), `intern`
  taking `state: &[Pc]`, hence `state.to_vec()` for `clone()`, and
  pushing `(key.0, key.1.clone())` for `key.clone()` (no built-in tuple
  `Clone` here); the closures inside `bytes_for` and two `is_none_or`
  calls typed, for their postconditions. Tried and set aside: a raised
  resource limit and a solver of its own for `subsets` on its branch (one
  nonlinear assertion proved its symbols' loop's entry instead; the merged
  crate needed the solver after all, above); a ghost copy of `*self` in
  `refine_all` (`old(self)` serves); `kept(old(closer))` in `subsets`'
  postcondition (false: the cap changes); the private constants by name
  in the postconditions.
- *The analysis, L0's sets and the plan.* `analysis.rs`: loops by index or
  counting down for `enumerate`, `iter().rev()`, the `extend` of a
  reversed iterator, `take_while(..).count()` and
  `filter_map(..).collect()`, the same elements in the same order,
  `reserve(kids.len())` where `extend` had reserved; `single`'s one
  interval and `shape`'s one item read by index, for slice patterns; a
  destructuring assignment in `anchoring` as three stores; `fixed`'s text
  gathered by a loop, where it was `filter_map`, with a proof call (the
  axiom on a vector's order) before `ids.get`; `gap`'s closure `text`
  carries `requires ir.wf()`, its attribute on a block's tail.
  `CharSet::new` sets its ASCII bits over `lo..hi.min(127) + 1`, where it
  was `lo..=hi.min(127)`, which this vstd specifies too loosely to bound
  the shift; the same bits. `Looks::new`: the nodes and the passes by
  index for `enumerate`; the slots gathered by `for &n in nodes.iter()`
  pushing `n.ok_or(Malformed)?`, where they were
  `collect::<Option<Vec<_>>>().ok_or(Malformed)?`, the same error at the
  same first empty slot; `b != behind || neg != negative` for a tuple's
  `!=`; `if let` and `else` for `let .. else { continue }` and a
  `continue`. `only_at_start`: its stack built by a loop for
  `filter_map(..).collect()`, and a split's targets pushed `x` then `y`
  for `extend([x, y])`.
- *The sets and the Unicode decoding.* `union` walks both lists by index
  (`get(i)`, `get(j)`) where it took two `peekable` iterators, the same
  comparison (`x <= y` on the pairs) picking the same interval;
  `complement`'s vector has its type written out (Verus reads it in the
  loop invariant before rustc infers it; E0282 otherwise); `varint`
  shifts by `7 * k` for `k in 0..3u32`, where the shifts were an array's
  items; the item closure of `intervals`, which captured mutable state,
  is the function `interval`, which `decode` calls in a `while` loop where
  it was a `for` over `intervals` (the same items in the same order, the
  same `None` at the first fault), `intervals` staying, unverified, for
  `contains`, which only the tests and the generator call;
  `property_set`'s closure `load` is the function `load(bytes, out,
  work)`, and `id_sets`' closure the function `id_set`, its indices from
  `id_tables()`; the generated tables are read through their readers, and
  `simple_fold` and `case_closure` take the forward table and the deltas
  from `fold_tables()`, which loses its `allow(dead_code)`. `CodePointSet`
  takes `external_derive(Clone)`, its `Clone` specified in `trusted.rs`.
  `tools/ucd-gen`, which includes `codec.rs` and `set.rs`, builds, has no
  Clippy warning, and its `--check` passes.

**What the changes compile to.** As at P1, each tree built at one path,
function by function, addresses and symbol hashes masked:
- *The annotations alone:* the branch against itself with every
  `verus_keep_ghost` item stripped: all 707 functions of the release
  library byte-identical.

Against master `f3021bb`:
- *json-schema-check's timed profile* (fat LTO, one codegen unit,
  `panic = "abort"`), a driver linking `Regex::new` and `is_match`:
  identical are the program's `main` and `Regex::is_match` (1,720
  instructions) with the rungs inlined into it, `Dfa::run_rows` (274), the
  lookaround run's closure (1,448), the pike VM's search (422) and its
  closures' instances, `Boundary::holds` and `fixed_at`. Of es-regex's
  functions, 79 are identical and 18 differ, all of them construction's:
  the product's `alt`, `concat`, `lift`, `merge`, `merge_outputs`,
  `restrict` and `subst`, and the class check's `languages`;
  `Dfa::with_mode` (5,256 instructions to 4,898); `Refiner::refine`;
  `Lower::property` (554 to 985); `CharSet::new` (93 to 167);
  `Looks::new` (1,521 to 1,473); `Nfa::build` (1,197 to 1,147);
  `CodePointSet::union` (170 to 127); `analysis::items` and `literals`;
  and `Parser::group_name` (470 to 441), whose code is unchanged: an
  inlining difference. In one tree only: `Regex::build` and
  `Build::finish`, inlined otherwise; the product, split into `classify`
  and `product`; `Budget::intern`; `unicode::decode` and `id_set`; and
  sort instances, renamed with their closures.
- *The default release profile* (16 codegen units, no LTO), the library:
  533 functions identical, 47 different, 135 only in master (instances of
  the iterator adaptors no longer used) and 54 only in the branch. Every
  out-of-line matching function is identical: the pike VM's `is_match`,
  search, pass and closure instances, and `sparse_set`; `Dfa::pass` and
  `run_rows`; the lookaround run's closure; `Boundary::holds`;
  `set_contains`; `fixed_at`; `CodePointSet::contains`. One matching
  function differs, by inlining only: `Regex::is_match`, 1,177
  instructions to 259. Master inlined L0 (`Literal::is_match`) into it
  and called `Looks::is_match` (107) out of line; the branch calls
  `Literal::is_match` out of line (1,108) and inlines `Looks::is_match`.
  Codegen partitioning moved with the construction code, and no matching
  source changed (P1 recorded the reverse move of L0 under this profile).
  Whether it matters is for a measurement to show (`PLAN.md`, Decisions,
  2026-11-14); under the validator's timed profile `is_match` is identical.

**Checks.** On the merged branch, in the container, under the machine
lock: `ES_REGEX_REQUIRE_NODE=1 ES_REGEX_REQUIRE_DATA=1 cargo test --release
--no-fail-fast` passes 164 tests (157, 3, 2 and 2 by test binary), 3
ignored, as on master; `cargo clippy --release --all-targets` with zero
warnings; the `no_std` build for `thumbv7em-none-eabi`; `cargo fmt
--check` in the crate, `fuzz/` and `tools/ucd-gen/`; the generator's
Clippy with zero warnings and its `--check` (the committed tables equal
what the pinned files give); and the fuzzing configuration building
(`tools/fuzz.sh build`). The fuzz targets that run construction, `parse`,
`differential` and `bound`, in smoke runs (`tools/fuzz.sh run <target>`,
60 seconds, one job each), on the merged tree: each replayed its whole
working corpus (`parse` 20,173 inputs, `differential` 22,764, `bound`
19,595) without a failure, the loading taking 965, 309 and 373 seconds on
a machine the proof gate shared, and stopped at the time limit as the
corpus finished loading, so no new input was generated: a check that the
rewritten construction still takes every input the corpus holds, not a
search. A campaign of the three precedes
the merge into master (`PLAN.md`, Decisions, 2026-12-02).

**Left open.**
- The class check's proof, a round of its own (Taken by contract), and its
  unguarded index (Findings; `PLAN.md`, Open questions).
- Facts construction keeps that the proof does not state: every set node
  within `ranges` (lowering's memo lookups give no facts, since vstd
  specifies `BTreeMap::get` only for a key type whose `Ord` it knows to
  obey the laws, and the derived `Ord` of `SetKey` and `RangesKey` is not
  one); the IR one tree; the capturing groups' indices within
  `group_count` and the named backreferences' runs within the names
  (`parse` would have to ensure them first: `Ast::wf` does not state
  them); a body's entry of `Ir::sizes` within E.
- The bytes of all a pattern's DFAs within `max_dfa_bytes`, which the
  merged tree now allows: `Shared::build` could ensure, from `with_mode`'s
  postconditions, that a DFA it builds takes at most the bytes left and
  that they are taken from them, and `Looks` carry a ghost sum.
- The set operations' meaning (only the invariant and the lengths are
  proven), the result of `other`, `fold` and `simple_fold` (a code point),
  and the fixed sets' contents; `codec::intervals` and `contains`,
  unverified, used only by the tests and the generator.
- `sparse_set` (P1) and `parser` (P3) could return to associated functions
  with the marker found here.
- The functions with solver settings (`eval`'s raised limit, `subsets`'
  own solver) are the likeliest to stop verifying when Verus or vstd
  moves.

**After the round (2026-12-02).** The class check's index with no common
node was guarded (08e2116; `PLAN.md`, Decisions, 2026-12-02), and
`tools/verus.sh proof` verified that tree whole: 593 verified, 0 errors,
140 of 140 controls caught. The tests (164 passed, 0 failed, 3 ignored),
clippy, `cargo fmt --check` and the no_std build passed on it.

The campaign (`data/fuzz-campaign-3.txt`, logs in `fuzz/logs/`), each
target for an hour at `-jobs=16 -workers=16`, one after the other under
the machine lock, on 08e2116:

| target | inputs run | coverage at start → end | result |
|---|---|---|---|
| `parse` | 2,325,030 | 6,936 → 7,021 | two failures, below |
| `differential` | 2,949,925 | 7,293 → 7,672 | every job exit 0 |
| `bound` | 2,589,448 | 6,888 → 7,107 | every job exit 0 |

The two `parse` failures are the target's own check, not the engine: it
asserted that the flags `m` and `s` change no refusal, limits included,
and two inputs are refused differently with them (one by
`TooManySetRanges` at spans 491..497 and 432..438; the other by
`TooManySetRanges` at 110..112 without them and by
`BackrefProductTooLarge` at 74..76 with them). Both refusals are the same
on master (f3021bb), replayed in a worktree of its own, so P3b changed
none of them. With `s`, `.` is every code point rather than all but the
line terminators, and with `m`, `^` and `$` are line assertions; the work
charged against the limits differs, so a limit can trip elsewhere or
another first. The check now requires equal refusals only where neither
side is refused by a limit (7e65d9c; `PLAN.md`, Decisions, 2026-12-02),
both inputs replay clean, and `parse` was run again for an hour on
7e65d9c: 2,135,861 inputs, coverage 7,017 → 7,032, every job exit 0.

(The input counts are the sum of libFuzzer's final
`number_of_executed_units` over the 16 jobs; each job's final statistics
appear twice in its log, and are counted once.)

## P3b, the class check (2026-12-02): `classify` proved, from facts lowering now ensures (Verus)

The round P3b left open (P3b above, "Taken by contract" and "Left open"):
the backreference class check, `backref::classify`, with `languages` and
`Ir::groups`, which only it calls, proven where it was taken by its
contract, from master `b1d08d8`. Not a measured change: nothing was
timed. `docs/VERIFICATION.md` states the claim; this entry records how it
was reached and what it changed in the code.

**Tool.** As P1. `tools/verus.sh src/lib.rs` verifies 603 items with 0
errors (P3b: 593). The round adds 23 controls (`tools/verus.sh p3b`):
e19 and e20, the parser's facts handed on; f18 to f22, lowering's; g20 to
g34, the class check's; k16, the sets' invariant as the type's. P3b's
controls are now 120, the whole gate's 163. `tools/verus.sh proof` on the
final tree (`9e0f2d9`) verifies `src/` and catches all 163 copies, in
2 h 8 min (P3b's 140, about an hour and a half). Three of the new
controls (f21, g20, g30) also take the class check's body past its
resource limit, each reporting besides the definite error it was written
for (`docs/VERIFICATION.md`, "Controls").

**Method: what the class check reads, first.** Every index and every
operation that can overflow in `classify` and `languages` was read for
the fact it needs. Three are beyond the IR's shape (`Ir::wf`): a set's
size computes `hi - lo` of each interval (`set_size`), a repetition's
count `max - min` (`powers`), and three tables are sized
`group_count + 1`, which overflows a 32-bit `usize` if the count is
`u32::MAX`. The facts the P3b record listed as not stated (the IR one
tree, the groups' indices within `group_count`, the named runs within
the names, every set within `ranges`) are not needed: every slot, group
and name the class check reads is looked up guarded, and `Ir::set` reads
a slot out of range as empty. The three facts are a predicate of their
own, `Ir::ordered`, which `ir::lower` now ensures and `product` requires:
- every interval of `ranges` written low end first: each slot is a set's
  intervals, appended by `extend_from_slice`. The sets of lowering's memo
  of property sets come out of a `BTreeMap` keyed by a derived `Ord`,
  whose lookups vstd specifies only for a key type whose order it knows
  to obey the laws, so the set invariant could not be read from the map.
  It is made the type's invariant (`verifier::type_invariant` on
  `CodePointSet`), which Verus checks wherever `set.rs` makes a set, so
  that it holds of every set, a memo's included (`lemma_wf`). Set aside:
  an axiom that the derived `Ord` of the memo's key obeys the laws (new
  trust in derived code), and a check of the set after the lookup (a code
  change). `extend_from_slice` is specified by `cloned`, which needed
  `axiom_pair_cloned` (below).
- every repetition's minimum at most its maximum: the parser refuses
  `{n,m}` with n > m (§22.2.1.1), and now proves it (`Parser::wf` keeps
  it of every node; `braced_quantifier` ensures it; `parse` ensures
  `Ast::ordered`); lowering converts both bounds unchanged.
- the group count at most `isize::MAX`: the parser counts a group per `(`
  read (`group_count <= pos`, already in `Parser::wf`).

The class check's proof then keeps, as loop invariants: a parent is
`NONE` or a node after its child (from `Ir::wf`'s order), so each walk up
the tree ends, by `u32::MAX` less the node, and indexes only nodes; a
node of depth above 0 has a parent, so the two walks that compare depths
never step to `NONE`; a group's node is `NONE` or a node, and every group
a backreference can read has one (`reads_ok`), which the class's three
passes index unguarded; the readable map has no more keys than the
backreferences visited, so `readers.len() - readable.len()` does not
underflow; the work within the limit after every charge and at least 1
once a backreference can read a group, `languages` and `canonical_size`
only adding to it. With `loop_isolation(false)`, facts from before a
loop hold in it, so each loop states only what it changes. Both
postconditions the product rests on, the work within `max_backref_work`
and some work charged if the spine holds a node, are now proven of the
body. The product's own proof is unchanged; its precondition adds
`Ir::ordered`, which `Regex::build` has from lowering's postcondition
with no change to its proof.

**Code changes the verifier needed.** None changes a verdict, an error
or its span (the tests below); each is recorded in place (`// Verus
(P3b, classify)`):
1. *Closures this Verus does not take:* `charge`, which captured the
   work by `&mut`, is the function `charge_work(work, w, opts, span)`;
   `mark_kid`, which took the vector by `&mut`, the function
   `mark_kid(c, mark, v)` over a slice.
2. *Adaptors vstd does not specify:* loops by index where they were over
   `enumerate()` (four), counting down where over `(0..n).rev()` (two), a
   loop pushing the backreferences where they were
   `(0..n).filter(..).filter_map(..).collect()`, and one pushing
   `canonical` where it was `under_i.iter().map(..).collect()`.
3. *`continue` in a `for`*, which this Verus does not take: `if let`
   where it was `let .. else { continue }` (six, one in `languages`), and
   `if` where it followed `continue` (`languages`' alternation).
4. *`Ir::groups`* returns its two lists, one of them empty, where it
   returned them chained into one iterator; the class check reads them by
   index, the tests through `group_list` (`#[cfg(test)]`), which chains
   them as before.
5. `readable.iter()` where it was `&readable`, the same iterator, which
   vstd specifies.
6. *Closures' types written out*, for their specifications: the sort
   key, `span_of`, `refuse`, the first span's closure, the predicates of
   `any` and the group-node filter (`|gn: &&u32|`), and lowering's
   conversion of a repetition's maximum.

**Trust.** Removed: `classify`'s contract (with `languages` and
`Ir::groups`). Changed: `<[T]>::sort_by_key` keeps the elements as a
multiset (a permutation), as `sort_unstable` does, and calls its key
function on the slice's elements only, where it was taken to keep the
length for a key function that returns on every value; the class check's
key indexes the nodes, so it returns only on nodes, and the readers,
sorted, are nodes still. New: `mem::drop` returns (its body is empty), and
`axiom_pair_cloned`, a pair's clone is the pair of its elements' clones,
as `core`'s `impl Clone for (A, B)` makes it.

**What the changes compile to.** As at P3b, each tree built at one path,
function by function, addresses and symbol hashes masked:
- *The annotations alone:* the branch against itself with every
  `verus_keep_ghost` item stripped: all 703 functions of the release
  library byte-identical.
- *json-schema-check's timed profile* (fat LTO, one codegen unit,
  `panic = "abort"`), the driver linking `Regex::new` and `is_match`,
  against master `b1d08d8`: 107 functions identical (es-regex's and
  `main`), among them `Regex::is_match` (1,720 instructions) with the
  rungs inlined into it, `Dfa::run_rows`, the lookaround run's closure,
  the pike VM's search and closures, `Boundary::holds`, `fixed_at`,
  `Looks::new`, and the out-of-line functions of lowering and the parser
  (`Lower::property`, `Lower::set_node`, `parse`, the parser's methods),
  where only annotations and one closure's written-out types changed. Two
  differ, both the class check's: `languages` (1,740 instructions to
  1,666) and `product` (6,541 to 6,700), into which `classify` is
  inlined. The sort instances of the readers' key are renamed with their
  closure (`{closure#2}` to `{closure#0}`).
- *The default release profile* (16 codegen units, no LTO), the library:
  610 functions identical, 5 different: `Ir::groups` (33 instructions to
  30), `languages` (1,310 to 1,299), `product` (3,864 to 3,902), and two
  instances of the analysis's iterators, `fixed`'s `from_iter` (73 to
  234) and `single`'s `try_process` (120 both), whose source is
  unchanged: the `fold` and `try_fold` instances master called out of
  line are inlined. 19 functions only in master and 15 only in the branch:
  the class check's iterator adaptors, no longer used, the sort instances
  renamed, and codegen partitioning. No matching function differs under
  either profile.

**What did not work.**
- A specification of a pair's `Clone` (`assume_specification` for
  `<(A, B) as Clone>::clone`): this Verus refuses it ("does not support
  this verus_builtin impl"); the fact is the proof function
  `axiom_pair_cloned` instead.
- `core::mem::drop` without a specification: refused ("not supported").
- A closure's body knows nothing of a captured closure's precondition:
  the first span's closure, which calls `span_of`, states
  `call_requires(span_of, ..)` as its own, as `refuse` does. A captured
  closure without a precondition (`languages`' `get`, called in the
  predicates of `all` and `any` and in `fold`'s function) needs nothing.
- The derived `Default` of `CodePointSet` is not checked against the
  type's invariant: an invariant that also required a set to be non-empty
  was reported at every constructor of `set.rs` and not at the derived
  `Default`. The empty set meets the invariant; it is recorded as read,
  not proven (`docs/VERIFICATION.md`).

**Findings.** Reading and proving the class check found no other
unguarded index, no overflow, and no loop that the limits fail to bound:
its passes over the nodes are linear in them; the class's three passes,
`under_i` and the last readers iterate the pairs of a backreference and a
group it can read, each charged in the relation's loop; a set's classes
are charged by `canonical_size`. The index found at P3b, with no common
node (08e2116), is now proven guarded. The class check's allocations
stay as P3b listed them (six over the nodes, three over
`group_count + 1`, which now provably fits a `usize`), bounded by the
pattern, not by a limit. The work the product starts from, the class
check's, which P3b took from its contract (P3b, "Limits",
`max_backref_work`), is now proven within the limit.

**Checks.** On the final source (`9e0f2d9`; the commits after it change
only the record), in the container, under the machine lock:
`ES_REGEX_REQUIRE_NODE=1 ES_REGEX_REQUIRE_DATA=1 cargo test --release`
passes 164 tests (157, 3, 2 and 2 by test binary), 3 ignored, as on
master; `cargo clippy --release --all-targets` with zero warnings; the
`no_std` build for `thumbv7em-none-eabi`; `cargo fmt --check` in the
crate, `fuzz/` and `tools/ucd-gen/`; the generator's Clippy with zero
warnings and its `--check`; the fuzzing configuration building
(`tools/fuzz.sh build`); and the proof gate (above).

The campaign (`data/fuzz-campaign-4.txt`, logs in `fuzz/logs/`), the
non-ghost code having changed: each target that runs construction for an
hour at `-jobs=16 -workers=16`, one after the other under the machine
lock, on `9e0f2d9`, counted as at P3b (each job's final
`number_of_executed_units` once; coverage as the jobs' range):

| target | inputs run | coverage at start → end | result |
|---|---|---|---|
| `parse` | 1,887,064 | 7,024 → 7,036 | every job exit 0 |
| `differential` | 2,733,371 | 7,644–7,668 → 7,764–7,777 | every job exit 0 |
| `bound` | 2,752,827 | 7,103 → 7,200 | every job exit 0 |

7,373,262 inputs in all, with no failure and no new artifact.

**Left open.** As P3b's, less the class check: facts construction keeps
that the proof does not state (every set within `ranges`, the IR one
tree, the groups' indices within `group_count` and the named runs within
the names, a body's entry of `Ir::sizes` within E, the bytes of all a
pattern's DFAs within `max_dfa_bytes`, `max_backref_values`); the
allocations no limit bounds, `cartesian`'s capacity the largest, and the
class check's own, as P3b listed them; the set operations' meaning; and the
class check's verdicts (P4's kind of claim), that it refuses exactly the
patterns outside the class and that its counts bound the values.

## P4, the DFA against its NFA (2026-12-03): where L1 answers, it answers as the NFA does (Verus)

The first round of the proof track's rung P4 (`PLAN.md`, "Proof track"),
and its first functional-correctness proof, from master `9d322b6`, in
place in `src/` behind `cfg(verus_keep_ghost)` as P1 to P3b. Not a
measured change: nothing was timed. `docs/VERIFICATION.md` ("What is
proven (P4, first round)") states the claim, the specification and the
chain; this entry records how it was reached and what it changed in the
code.

**What is proven.** Where `Regex::is_match` answers with the DFA (L1),
its answer on every string is whether the pattern's NFA matches somewhere
in that string: `is_match` ensures
`self.on_dfa() ==> r == self.nfa_matches(haystack@)`. The NFA's language
is a specification of its own (`src/lang.rs`, ghost: runs of steps over
the instructions), and the proof is a chain of eleven links from the
validated NFA to that postcondition, every one proven: the validator,
membership in a set, the alphabet's lookup, the alphabet, the closures,
the subset construction, the simulation, the minimisation, their
composition in `Dfa::with_mode`, the matching loop, and the plan. Nothing
in the chain is assumed and no function of es-regex in it is taken by a
contract. The claim is of the DFA of the plan (a forward search of an NFA
with no lookaround); the lookaround plans' DFAs, L0 and L3 are not in it.

**Tool.** As P1 (Verus 0.2026.10.04.426d8b0, Z3 4.16.0, rustc 1.98.1). On
the final tree `tools/verus.sh src/lib.rs` verifies 841 items with 0
errors (the class check's round: 603), in about 47 s. P4's controls
are 54 broken copies of `src/` (`tools/verus.sh p4`, series l), the whole
gate's 217. `tools/verus.sh proof` on the final source (`27b645f`)
verifies `src/` and catches all 217 copies, in 3 h 13 min
(`docs/VERIFICATION.md`, "Controls"): the 54 of P4 each by a definite
error, and one of the older ones, k04, by a resource limit alone, as on
master (finding 7).

**Method: the contracts first, then the links apart.** The DFA's
construction is some 1,300 compiled lines in five stages, and the claim
relates its result to a specification that no part of the code mentions.
So the specification was written first, then the chain cut into links
with one contract each, and all the contracts stated in one commit
(`935504d`) in which every link of the construction was assumed and
everything else proven from them: the composition in `with_mode`, the
matching loop against `table_run`, the plan and `is_match` (622 items).
A contract that did not compose would have shown there, before any link
was proven. The links were then proven each on a branch of its own
against the frozen contracts (the simulation, the alphabet, the closures,
the subsets, the minimisation), none changing a contract, and merged one
at a time, as P3b's modules were. At the merges: one contract was found
short and completed (finding 2); three ghost names two links had both
chosen were renamed; the trusted specifications two links had appended
were both kept; and the whole crate was verified after each merge (646,
658, 707, 741 and 841 items). Each link's proof was probed for vacuity
with `assert(false)` at its ends and in its branches (34 probes in the
simulation, 33 in the minimisation, eight in the closures, nine in the
subsets, three in the alphabet), every probe rejected.

The minimisation was cut in two so that the round would close at a
narrower boundary if its second half did not: first that a congruence's
quotient computes the same verdicts, with "the refinement ends with a
congruence" as the one assumption, then that assumption from the
algorithm. Both halves closed.

**Findings.**
1. *The validator let touching intervals through, and the DFA's alphabet
   is wrong for them.* `Nfa::check` accepted a set whose intervals touch
   (`[(0, 5), (6, 9)]`), which `Refiner::refine` cuts into pieces of
   which one is empty, and `Refiner::finish` then takes that piece's
   first code point, a code point of the next piece, as its class's
   representative. For the hand-built NFA `Set { first: 0, len: 2,
   next: 1 }, Match` over those ranges, `check` returned true and L1
   answered true on "z" and on U+0010, where L3 answers false. No pattern
   is expected to reach it: the IR's sets are `CodePointSet`s, whose
   proven invariant (`ranges_wf`) keeps intervals apart, and the NFA
   copies them (read from the code, not yet proven). It was
   found by the proof (the alphabet's contract needs every piece to hold
   a code point). The validator's `ordered` now refuses intervals that
   touch and intervals past U+10FFFF, `Nfa::wf` states it, and
   `the_validator_rejects_bad_automata` has a case for each (touching,
   overlapping, out of order, high end first, past U+10FFFF). The
   stricter validator refuses no NFA that the tests, the suites or the
   fuzzing corpora's patterns build (below).
2. *`Nfa::wf` spoke of the instructions a `Pc` names.* The DFA's
   construction gathers the sets of every element of the instruction
   vector, by index; for an NFA of more than 2^32 instructions the order
   of a set past `u32::MAX` did not follow from `wf`. No code was wrong
   (the validator checks every index); the specification was short.
   `wf` now states the sets' order by index (`Nfa::set_ordered`), which
   `check` proves with one more invariant.
3. *Arms that cannot be taken.* The closures' proofs show every
   instruction popped in `Closer::splits` and `Closer::boundary` in
   range, so their `None => return Err(Refusal::Invalid)` arms are dead,
   as is `anchored`'s after its `get_mut`. They stay: they cost nothing
   and guard a change that would break the invariant.
4. *The sort's order is not needed by the first partition.* Each maximal
   run of equal outputs in `order` is marked and split off, so states of
   one block have one verdict for any permutation; only that `order` is
   the states in some order is used, which the trusted specification of
   `sort_by_key` already says.
5. *The simulation needs less than it is given:* of `Nfa::wf`, only that
   a `Set`'s target is an instruction; nothing of `no_looks` (a `Look`
   never steps where no row holds); of `Classes::models`, not the
   starts' order nor the bound on the classes. The hypotheses stay as
   stated: the other links need them.
6. *P1's control c16 had stopped applying:* it matched `is_match`'s
   attribute as it was before the function had a postcondition, and
   `tools/verus.sh proof` would have stopped at it. It now matches the
   attribute with both and strips both. Two of P3b's controls (i01, i04)
   stopped applying when ghost steps were first put inside the lines they
   match; the ghost steps were moved, not the controls.
7. *Six of the older controls pass a resource limit, and one of them
   reports nothing else.* At this round's gate f01 and f18 take
   `Lower::exit`'s body past its limit, f05 `Lower::build_set`'s, k07
   and k04 `CodePointSet::complement`'s and g30 the class check's (as
   at its round); f21 and g20, which did at the class check's round, no
   longer do. Five report the error they were written for as well. On
   master's tree f01, f05, f18 and k07 report that error alone (each
   run again there, by module). k04, the complement without the length
   axiom, reports the limit alone: the solver gives up before the
   overflow at `len + 2` is reported. It does on master's tree too (run
   again there, the whole crate, as the gate runs it), where the record
   said overflow; on this round's tree the overflow is reported with
   `--rlimit 30`, not with 20. The copy is rejected in either case, but
   a limit is weaker evidence than the error, and the table of controls
   now says what the gate reports. Behind it, the costs of three of
   P3b's proofs move with facts of other modules in the solver's
   context, here in millions of the solver's resource units, of which
   the default limit is 30 (`--time-expanded --output-json`):

   | proof | master | this round | the variant below |
   |---|---|---|---|
   | `CodePointSet::complement` | 4.0 | 2.7 | 19.2 |
   | `Lower::build_set` | 19.5 | 9.5 | 14.0 |
   | `Lower::exit` | 7.9 | 14.7 | 6.4 |

   The class check's `classify` is steady (20.5 on master, 21.1 now).
   Of the proofs this round rewrote, `subsets` went from 30.4 to 15.2
   and `minimise_table` from 16.4 to 13.1; `Build::eval` uses 68.2 of
   its 1,200 (master: 111.0). Of the three trees this round's leaves
   the three proofs the most room (the dearest at 14.7; master's at
   19.5), so nothing was changed for them here. They want making steady
   in a round of their own, and the two trials under "What did not
   work" say what does not do it.

**Lines.** `src/lang.rs`, 1,005, and `src/dfa/sim.rs`, 608: new, ghost
only. `src/dfa.rs` 3,260 to 11,517 (its compiled lines, ghost and
comments stripped, 1,322 to 1,359); `src/nfa.rs` 1,410 to 1,548 (compiled
670 to 706, the validator and its test's cases); `src/trusted.rs` 806 to
967; `src/set.rs` 934 to 975 and `src/lib.rs` 708 to 732, annotations
only.

**Code changes the verifier needed.** None changes a verdict, an error or
a span on any NFA construction builds (the tests and the campaigns
below); each is recorded in place (`// Verus (P4)`):
1. *The validator* (`Nfa::check`): a loop by index that returns at the
   first instruction that fails, where it was
   `(0..n).zip(&self.insts).all(..)`, whose closure can carry no fact
   out; the targets compared in place, where a closure `ok` did; and
   `ordered` checking each interval (low end first, at most U+10FFFF)
   and that neighbours do not touch, in one pass (finding 1: the one
   change of behaviour, on hand-built NFAs only).
2. *Closures bound first,* as a block's tail, so that a specification can
   be attached and shown before the call: the comparator of
   `set_contains`, the predicate of `Alphabet::class`, `roles` in
   `subsets`, `new_id` in `minimise_table`.
3. *Closures' types written out,* for their specifications: the two above
   and `class`'s index lookup, `has_looks`' predicate, the validator's
   range test, `Refiner::piece_end`'s, `Budget::intern`'s test for
   `Match`, and the three of `subsets`' class test (`|&x|` patterns
   become a dereference).
4. *`anchored`* tests the anchor by `matches!` on the two variants, where
   it compared with `!=` a value chosen before the loop: this Verus gives
   the derived `==` of `Assertion` no specification. Set aside: deriving
   vstd's `Structural` for the type, new trust in a derived impl.
5. *`Refiner::finish`* fills the ASCII table over `lo..hi.min(127) + 1`,
   where it was `lo..=hi.min(127)` (vstd does not specify the inclusive
   range's iterator; the end is at most 128), and binds the classes it
   returns before returning them.
6. *`Dfa::build`* writes its mode out, where it was `Mode::default()`
   (the derived `Default` has no specification); `subsets` writes
   `match_pc`'s type; `minimise_table` binds the new start before
   returning it.

**Trust** (`docs/VERIFICATION.md`, "What it trusts"). Nothing of
es-regex. Of `core` and `alloc`, each as its documentation states it:
- changed: `<[T]>::binary_search_by` and `<[T]>::partition_point` give
  their documented result on a slice sorted, or partitioned, as their
  argument orders it (they only returned); `<[T]>::fill` makes every
  element a clone of the value (it kept the length); `Vec::dedup` keeps
  the elements (it did not grow); `Entry::or_insert` gives the key's
  value, the given one inserted first if there was none (it only
  returned).
- new: `axiom_char_code`, `u32::from` of a `char` is its code point;
  `axiom_vec_u32_ord`, `axiom_vec_u64_ord` and `axiom_intervals_ord`, the
  orders of `Vec<u32>`, `Vec<u64>` and `&[(u32, u32)]` obey the laws
  vstd's model of a `BTreeMap` asks of its keys; `axiom_slice_key_lookup`,
  a lookup by a slice in a map keyed by slices finds that slice's key.
- removed: three of the five fixed sets of `set.rs` (`WORD`,
  `WORD_IGNORE_CASE`, `LINE_TERMINATOR`) are read by the verifier, each
  proven equal to its specification, where all five were taken unread.

The order axioms carry more than they look: with the laws, two vectors
that compare equal are one key of vstd's model, so a vector is taken to
be its elements, which vstd does not state of a `Vec`. The proofs use it
only through the maps, and conclude of two keys only what holds of their
elements.

**What the changes compile to.** As at P3b, each tree built at one path,
function by function, addresses and symbol hashes masked, the final
source (`27b645f`) against master `9d322b6`:
- *The annotations alone:* the branch against itself with every
  `verus_keep_ghost` item stripped: all 700 functions of the release
  library byte-identical.
- *The timed profile* (fat LTO, one codegen unit, `panic = "abort"`), the
  driver linking `Regex::new` and `is_match`: 114 functions identical
  (es-regex's and `main`), among them `Regex::is_match` with the rungs
  and `Alphabet::class` inlined into it, `Dfa::run_rows`, the pike VM's
  search and closures with `set_contains` inlined, and every other
  matching function. Two differ, both construction: `Dfa::with_mode`
  (4,898 instructions to 4,876), into which the construction's stages
  are inlined, and `Nfa::build` (1,147 to 1,154), into which the
  validator is.
- *The default release profile* (16 codegen units, no LTO), the library:
  617 functions identical, 8 different. Two are construction's,
  `Dfa::with_mode` (4,723 to 4,627) and `Nfa::build` (1,384 to 1,391).
  Five have the same instructions and differ in the labels of their
  relocations (anonymous constants renumbered). The eighth is a matching
  function, `Literal::is_match` (1,108 to 1,102, two registers exchanged
  throughout): its source is unchanged, and (on the tree at `935504d`)
  it differed also with `set_contains`, which it inlines, put back to
  master's text, but not with master's `nfa.rs` whole. Built with one
  codegen unit in the same profile it is byte-identical to master's (253
  functions: 248 identical, the three of construction different, two by
  relocation labels). So the difference appears only where the library
  is cut into sixteen units; that the validator's new size moves the cut
  is a hypothesis, not looked into further. Five functions only in master (the
  validator's `zip` instance and four small iterator instances, no
  longer emitted out of line) and two only in the branch (of `[u8]`'s
  `starts_with` and `ends_with`, now emitted).

  No matching function differs under the timed profile, and none by its
  code; nothing was timed.

**What did not work.**
- This vstd's `Set` is the type of finite sets (`Set::new` gives an
  `Option`); the specification's sets of instructions are `ISet`.
- An ordered sequence stated by neighbours
  (`s[i - 1] < #[trigger] s[i]`) is a matching loop, each instance making
  the next term: the sets' order is stated pairwise, with both terms as
  triggers.
- A closure passed to a trusted function whose specification reads the
  closure's own postcondition (`binary_search_by`, `partition_point`)
  cannot be written in place: the proof must name it to show the slice
  sorted by it before the call. Hence change 2.
- `u32::from(char)` has no meaning in vstd (an uninterpreted
  `FromSpec`): `axiom_char_code`. The derived `==` and `Default` of
  es-regex's own types have none either (changes 4 and 6).
- `obeys_cmp` for a `Vec` or a slice is neither provable nor refutable
  in this vstd, and a map's lookup by a borrowed key is specified only
  where the borrowed type is the key's: the four axioms above.
- A constant in `verus!` with an array coerced to a slice ("cannot call
  `array_as_slice` with mode exec"), and an exec constant read in a
  specification: the fixed sets are exec constants with a postcondition
  each, against specifications that restate their intervals.
- Whole functions as one query: `subsets` with its semantic invariants
  needed some 35M resource units (the default limit is 30M; its instance
  count was small, the query large), and `minimise_table` ran out too.
  Both now isolate their loops (`loop_isolation(true)`, each loop with
  its full invariant) and keep the invariants as a few opaque predicates
  with a lemma per step; on its branch `subsets` then verified at 16M
  and under three other solver seeds, where at `935504d` it failed under
  one of them. No function gained a raised resource limit or a solver of
  its own (`subsets` keeps P3b's).
- An isolated loop over a range knows the loop variable's bounds only if
  the invariant states them through the iterator; an invariant with a
  loop `ensures` is refused on a loop that is not isolated.
- A failing proof makes the proofs after it in the module cost more
  (`minimise_table` 14.7M units to 27.3M with an unrelated failure
  before it), so a resource-limit error beside another error is likely
  the other error's.
- `Seq::to_multiset`'s facts are not found from `count`: the sort's
  "same elements" is proven through `contains` of each sequence.
- A quantifier's conjuncts asserted together fail intermittently where
  the trigger is in one conjunct only; nonlinear facts that pass in a
  one-function run can fail in the whole crate: each is a lemma of its
  own.
- For finding 7, the fixed sets' specifications made opaque
  (`spec_word` and the two others, opened in the constants' own proofs
  and in `lemma_fixed_sets`), on the hypothesis that their ground
  sequences, which are in the context of every module that reads one of
  the constants, were what took the older controls past their limits.
  The crate verified (841 items) and k04's copy reported its overflow
  again, but `complement` itself went from 2.7M units to 19.2M and
  `build_set` from 9.5M to 14.0M, the three constants' initialisers
  became blocks (a non-ghost change), and Verus warned once for each
  ("verus-related attribute has no effect because item is already
  marked external"). Withdrawn, and the hypothesis with it: the open
  specifications had made `complement` cheaper than on master, not
  dearer.
- For finding 7, `complement` on a solver of its own
  (`spinoff_prover`, the context pruned to what the function reaches):
  it does not verify, on this round's tree at the default limit, on
  master's at the default nor at ten times it. Its proof holds in its
  module's context and not in its own; what it takes from the module
  was not looked for.

**Checks.** On the final source (`27b645f`; the commits after it change
only the record), in the container, under the machine lock:
`ES_REGEX_REQUIRE_NODE=1 ES_REGEX_REQUIRE_DATA=1 cargo test --release`
passes 164 tests (157, 3, 2 and 2 by test binary), 3 ignored, as on
master; `cargo clippy --release --all-targets` with zero warnings; the
`no_std` build for `thumbv7em-none-eabi`; `cargo fmt --check` in the
crate, `fuzz/` and `tools/ucd-gen/`; the generator's Clippy with zero
warnings and its `--check`; the fuzzing configuration building
(`tools/fuzz.sh build`); and the proof gate (above).

The fuzzing (`data/fuzz-campaign-5.txt`, logs in `fuzz/logs/`), the
non-ghost code having changed, on `27b645f`, each run under the machine
lock, one after the other. First a smoke run of each target with the
defaults (one job, 60 seconds after its working corpus is replayed):
`parse` replayed 28,843 inputs, `differential` 37,986 and `bound`
33,281, each exit 0, none adding an input. Then each target for an hour
at `-jobs=16 -workers=16`, counted as at P3b (each job's final
`number_of_executed_units` once; coverage as the jobs' range):

| target | inputs run | coverage at start → end | result |
|---|---|---|---|
| `parse` | 1,813,819 | 7,034 → 7,049 | every job exit 0 |
| `differential` | 2,666,628 | 7,748–7,773 → 7,794–7,806 | every job exit 0 |
| `bound` | 2,614,330 | 7,198 → 7,243 | every job exit 0 |

7,094,777 inputs in all, with no failure and no new artifact.

The targets take a refusal by the validator (`ErrorKind::Internal`) as
they take any refusal, so the campaigns alone would not show the
stricter validator (finding 1) refusing an NFA that construction built.
That was counted apart, by a tool not kept, over the three working
corpora as the campaigns left them, each input decoded and compiled as
its target does: `parse`, 30,525 inputs compiled with and without `m`
and `s` (43,252 accepted, 17,724 refused); `differential`, 41,652
(33,910 and 7,704); `bound`, 36,895 (30,009 and 6,873); 88 inputs do
not decode. None of the 139,472 compilations fails an internal check.


**Left open.** The rest of P4 (`PLAN.md`): the NFA against the IR, for
which the specification is already stated in the form that round needs
(`Nfa::accepts`, runs between two boundaries, in either direction and
with lookaround rows); L3 against `Nfa::matches`, which would give the
two automata rungs one proven meaning; the lookaround plans (their rows,
their passes and their DFAs, for which links 4, 5 and 7 are stated only
in the search's mode); L0's shapes; and the IR against ECMA-262. Not
claimed and not needed by the verdict: that the minimised DFA is minimal.
Upkeep, apart from P4 (finding 7): the proofs of
`CodePointSet::complement`, `Lower::build_set` and `Lower::exit` made
steady, after which k04 should report its overflow at the default
limit again.

## P4, L3 against its NFA (2026-12-04): where L3 answers, it answers as the NFA does (Verus)

The second round of the proof track's rung P4 (`PLAN.md`, "Proof
track"), from master `a6cbc7a`, in place in `src/` behind
`cfg(verus_keep_ghost)` as the rounds before it. Not a measured change:
nothing was timed. `docs/VERIFICATION.md` ("What is proven (P4, second
round)") states the claim and the chain; this entry records how it was
reached and what it changed in the code.

**What is proven.** Where `Regex::is_match` answers with L3 (the NFA
simulation, `Plan::Nfa`), its answer on every string is whether the
pattern's NFA matches somewhere in that string: `is_match` ensures
`self.on_l3() ==> r == self.nfa_matches(haystack@)`, with the
`nfa_matches` of the first round's claim for the DFA. Both automaton
rungs so have one meaning, `Nfa::matches` (`src/lang.rs`), which is
unchanged. Beyond the claim, the rest of L3 (`src/pikevm.rs`) is proven
against the same specification, for the lookaround plans that call it:
the search with rows (`run_rows`), the search anchored at the input's
start (`run_anchored_rows`), a lookaround's pass in either direction
(`pass`: it sets the bit of every boundary at which the body's NFA,
read in the pass's direction, accepts from some boundary to that one,
or, for a negative lookaround, at which it does not, and it clears no
bit), and the rows' reader (`look::Table::holds`).
Nothing is claimed yet of a lookaround plan's answer.

**Tool.** As P1 (Verus 0.2026.10.04.426d8b0, Z3 4.16.0, rustc 1.98.1). On
the final tree `tools/verus.sh src/lib.rs` verifies 884 items with 0
errors (the first round: 841), in about 48 s. The round's controls are
40 broken copies of `src/` (`tools/verus.sh p4`, series l, l55 to l94),
which makes P4's 94 and the whole gate's 257. `tools/verus.sh proof` on
the final source (`4b54776`; the commits after it change only the
record) verifies `src/` and catches all 257 copies
(`docs/VERIFICATION.md`, "Controls"), each of this round's by a
definite error, the one it was written for. The run took 8 h 26 min
of wall time, which is not the gate's own: it takes the machine lock
for each copy, and the smoke runs below and another round's proof runs
took it in turn throughout (the first round's gate, alone on the
machine, took 3 h 13 min for 217 copies). Four of the older copies
also take a function's body past its resource limit (the first round
had six): f04 `Lower::build_set`'s, k07 and k04
`CodePointSet::complement`'s, and l19 that of `lemma_closure_of_kept`,
the lemma that reads the definition l19 changes. Three report their
definite error as well; k04 reports the limit alone, as at the first
round and on the tree before P4. f01, f05, f18 and g30, which passed a
limit at the first round, pass none at this one (finding 6).

**Method: conditional postconditions on the functions P1 and P2
proved.** `pikevm.rs` was proven at P1 and P2 for any NFA, validated or
not, and no caller is asked for more now: every new fact that needs a
hypothesis is a postcondition under it (`nfa.wf() ==> ...`, a set's
`sound()`, a pass's `pass_asks`), so the driver of the lookaround plans
(`look.rs`), which is not proven to provide the hypotheses, verifies
as it did. The bottom was done first and verified before the next layer
was written (the sparse set, the assertions, the rows' ghost function),
then the closure against the first round's worklist invariant
(`dfa::closing`, made visible to the module, with its lemmas), then the
search against the specification's threads, the entry, and last the
passes. Each loop's invariant is one opaque predicate with a lemma for
each step of the loop, so that the loop's own query holds no quantifier
of the theory: the search's loops verified within two runs once their
lemmas did, and the pass, written whole on the search's pattern, at its
first.
The proofs were probed for vacuity with `assert(false)` at each exit
and in the branches (20 probes: 19 rejected as an assertion that
fails, and one, in the half of `lemma_pass_threads` that goes from a
run to the threads, by the solver's giving up at twenty times the
default limit without proving it), and a generic reader of rows was
checked not to be taken for the trait's default (an assertion that no
row holds, rejected). The contracts were then read against this record
by a second agent, read-only, given the diff and the claims and not the
proofs: it found the statements to say what is claimed (the pass's
directions, polarity and numbering among them), no contract of P1 or P2
weakened, no trust added and the three non-ghost changes below, and one
gap in the controls, that no copy showed the postcondition the trait
`Rows` gives `holds` enforced against `Table`'s own `looks`; l94 is
that copy.

A pass is specified in either direction without a mirrored text. A
run's positions go down where the NFA is compiled reversed
(`Nfa::step`'s `rev`), so the threads of a pass that has read k code
points (`Nfa::pass_threads`) are stated at the boundary the pass is at,
`pass_at`: k reading left to right, n - k reading right to left, with
the code point read between two boundaries `pass_read`. One induction
(`lemma_pass_sound`, `lemma_run_in_pass`, as the first round's for the
search) then gives `lemma_pass_threads` for both directions, and one
proof of `pass_over` covers both, the direction a ghost parameter of
its invariant.

**Findings.**
1. *No disagreement.* The proof found no input on which L3 answers
   otherwise than `Nfa::matches`, nor a pass that writes otherwise than
   `Nfa::accepts` says, and no code was wrong.
2. *A full set never refuses an instruction of the NFA.*
   `SparseSet::insert` returns false both for an instruction it holds
   and when it has no room; that the second cannot happen for an
   instruction below the capacity is a pigeonhole argument
   (`lemma_sparse_room`), which the claim needs and P1 did not. The arms
   that return false for want of room, or of a slot in `sparse`, are
   dead for a validated NFA; they stay, as the DFA's closures' do.
3. *The closure's invariant was already written.* `dfa::closing`, the
   first round's invariant for the DFA's closures over stamps, is stated
   over a set of instructions seen, a stack and a set expanded, with
   nothing of the stamps in it; L3's closure over a sparse set is the
   same worklist, and the five lemmas apply as they are. What L3 adds is
   the start: a closure that begins from a set already closed
   (`lemma_l3_start`).
4. *Two of P1's controls had stopped applying* (c15, c16): each matched
   text this round changed (code change 2 below, and `is_match`'s
   contract). Both are rewritten to show what they showed; c15 is still
   caught by the shift's overflow. The gate refuses to run with a
   control that does not apply, which is how they were seen.
5. *What a pass's claim has to ask.* `pass` takes the string's length
   `n` from its caller and counts the boundaries down from it when it
   reads right to left, and it drops a bit the row has no word for
   (`set_bit`). Its claim therefore holds for `n` the string's length
   and a row of at least n + 1 bits (`pass_asks`). The driver passes
   `Chars::count` of the string and rows of n / 64 + 1 words (read from
   `look.rs`, not proven: `Chars::count` is trusted only to return, so
   the proof of the driver needs its result specified, which is new
   trust, or the length counted by a loop the proof reads). For any
   other arguments P1's and P2's claims still hold, and nothing else.
6. *One more proof's cost moves with its context.* The round's own
   proofs are cheap: `add_closure` 6.1 million of the solver's resource
   units (the default limit is 30 million), `search` 3.5, `pass_over`
   3.2, every lemma under 1. But `dfa::lemma_mark`, a lemma of the first
   round's minimisation whose text this round does not touch, went from
   6.1 million to 19.9 million, and of the three proofs of the first
   round's finding 7, `Lower::build_set` went from 9.5 million to 17.5
   and `Lower::exit` from 14.7 to 17.4, `CodePointSet::complement`
   staying at 2.65 (its module reads nothing this round changed). The
   class check is at 23.0 (21.1), `subsets` at 13.9 (15.2),
   `minimise_table` at 12.0 (13.1), `Build::eval` at 51.8 of its 1,200
   (68.2), `Nfa`'s `Builder::build` at 4.0 (8.3). What the `dfa` module
   gained is the contracts of the functions it calls in `pikevm.rs`
   (`Boundary::holds` and the word and line-terminator tests now ensure
   the specification's; the trait `Rows` has a ghost function); that
   these are what moved `lemma_mark` is a hypothesis, not looked into,
   and `ir.rs` reads none of them. `lemma_mark` joins the proofs to be
   made steady (`PLAN.md`, the proof track's upkeep).

**Lines.** `src/pikevm.rs` 822 to 3,085 (its compiled lines, ghost and
comments stripped, 342 to 343: the block of code change 3);
`src/lang.rs` 1,005 to 1,361, ghost only; `src/look.rs` 1,103 to 1,128
and `src/lib.rs` 732 to 743, annotations and code change 2;
`src/dfa.rs`, six lines' visibility; `src/trusted.rs`, a comment.

**Code changes the verifier needed.** None changes a verdict, an error or
a span; each is recorded in place (`// Verus (P4)`):
1. *`SparseSet::contains`:* the closure given to `Option::and_then` has
   its parameter and result types written out
   (`|i: &u32| -> Option<&Pc> { .. *i .. }`, where it was `|&i| ..`), for
   its postcondition.
2. *`look::Table::holds`:* likewise the closure given to
   `Option::is_some_and` (`|x: &u64| -> bool { *x >> .. }`, where it was
   `|&x| x >> ..`).
3. *`pass_over`:* the closure that makes a boundary has its result type
   written out (`-> Boundary`) and stands in a block
   (`let boundary = { #[..] |..| -> Boundary { .. } };`), where an
   attribute may stand on stable Rust.
The other changes are ghost: contracts, ghost variables and proof steps,
a ghost function of the trait `Rows` (`looks`, declared only under the
verifier), and the visibility of `dfa::closing` and its lemmas.

**Trust** (`docs/VERIFICATION.md`, "What it trusts"). Nothing new, and
nothing of es-regex. Two items trusted before are used further:
`axiom_char_code` (`u32::from` of a `char` is its code point), trusted
since the first round for the DFA's class of a code point, by L3's step
over a code point; and `axiom_str_len` (a string holds at most
`isize::MAX` code points), trusted since P1 for the counters, by the
claim that the boundaries a search or a pass numbers are the
specification's. Of vstd, the round uses the specifications of
`Chars::next` and `Chars::next_back`, `Option::and_then` and
`Option::is_some_and` for what they return, where P1 used them for
returning.

**What the changes compile to.** As at the first round, each tree built
at one path, function by function, addresses and symbol hashes masked,
the final source (`4b54776`) against master `a6cbc7a`:
- *The annotations alone:* the branch against itself with every
  `verus_keep_ghost` item stripped: all 700 functions of the release
  library byte-identical.
- *The timed profile* (fat LTO, one codegen unit, `panic = "abort"`), the
  driver linking `Regex::new` and `is_match`: all 116 functions
  (es-regex's and `main`, of the program's 568) identical, none
  different.
- *The default release profile* (16 codegen units, no LTO), the library:
  all 627 functions identical, none different, none only in either
  tree.

  No function's machine code changed, matching or other, under either
  profile; nothing was timed.

**What did not work.**
- A ghost function of a trait in attribute mode: declared without a
  body in `verus!` inside the trait it warns; `uninterp` is refused on
  the implementations; `verus_impl!` in the trait with `verus!` in an
  implementation fails in the erasing pass (E0407); the bare
  `#[verifier::spec]` attribute gives mode errors. What works is a
  default-bodied `open spec fn` in a `verus!` block in the trait, under
  `cfg(verus_keep_ghost)`, overridden the same way in each
  implementation; a generic caller is not given the default.
- A closure given to a std function (`and_then`, `is_some_and`), or
  bound by a `let`, with a pattern parameter (`|&i|`) or an inferred
  result type cannot carry a postcondition, and without one the
  verifier knows nothing of what the function returns. Hence changes 1
  to 3.
- The attribute on a closure that is the initialiser of a `let`
  (`let boundary = #[cfg_attr(..)] |..| ..`): Verus verifies it, and
  the compiler refuses it on stable (E0658, attributes on expressions).
  In a block's tail position it compiles, as `nfa.rs` has had it since
  the first round. The proof gate does not build the crate without the
  verifier's configuration; the merge's tests do, and showed it.
- `SparseSet::insert`'s claim with only `len <= capacity` as the set's
  invariant: the two early returns for want of room cannot be excluded,
  so "it adds what is missing" does not follow. The invariant needed is
  the index's (`sound`), and the pigeonhole.
- The slice's length as a `usize` is not in the solver's context when
  only the slice's view is mentioned: `Table::holds` needs
  `words.len() == words@.len()` asserted to bound the word's index.
- A pass's hypothesis stated as one predicate that included the text's
  length fitting a `usize`: the caller would have been asked for a fact
  the function has from `axiom_str_len`. It is split: `pass_asks`, what
  the caller provides, and `pass_ok`, with what `pass` adds.

**Checks.** On the final source (`4b54776`), in the container, under the
machine lock: `ES_REGEX_REQUIRE_NODE=1 ES_REGEX_REQUIRE_DATA=1 cargo
test --release` passes 164 tests (157, 3, 2 and 2 by test binary), 3
ignored, as on master; `cargo clippy --release --all-targets` with zero
warnings; the `no_std` build for `thumbv7em-none-eabi`; `cargo fmt
--check` in the crate, `fuzz/` and `tools/ucd-gen/`; the generator's
Clippy with zero warnings and its `--check`; the fuzzing configuration
building (`tools/fuzz.sh build`); and the proof gate (above).

The fuzzing, on the source of `2024aa4`, from which `4b54776` differs
by one comment in `src/trusted.rs` and a control: a smoke run of each
target with the defaults (one job, 60 seconds; logs in `fuzz/logs/`),
each under the machine lock. Each replayed its working corpus and
stopped there, the replay being longer than the 60 seconds: `parse`
30,525 inputs in 1,983 s, `differential` 41,652 in 1,707 s, `bound`
36,895 in 1,612 s, each exit 0, none adding an input, no new artifact.

The non-ghost source changed (the three closures above), though no
function's machine code did in the two profiles compared; the fuzzing
build is a third (sanitizer coverage, debug assertions), not compared.
A campaign of the length of the earlier rounds' has not been run on
this tree.

**Left open.** Of the lookaround plans, whose answer nothing is claimed
of yet: the driver (`look.rs`: that the NFAs it runs have `Nfa::wf`,
the hypothesis of every claim here, which `Nfa::body` and `Regex::wf`
do not state for them though the function `Nfa::body` builds with
proves it; that each pass is given the rows of the lookarounds inside
it and a clear row of its own, innermost first; the string's length,
finding 5), the shortcut's analysis (`only_at_start`),
and the DFAs of the passes and of a main pass that reads lookaround
bits (the first round's links 4, 5 and 7 stated for a pass, a reversed
DFA and the rows' bits in the symbols). For those rounds the row a pass
must write is now stated (`pass_row`, with `rows_written` for a row in
the making), and L3's side of it is proven, so the DFA's passes can be
proven against the same statement. The rest of P4 as before
(`PLAN.md`): the NFA against the IR, L0's shapes, the IR against
ECMA-262. Upkeep (finding 6): `dfa::lemma_mark` with the three proofs
of the first round's finding 7 (done in the next section, measured
from master `a6cbc7a`, without this round).

## Proof upkeep: steady solver costs (2026-12-04, Verus)

The upkeep item of `PLAN.md` (P4's finding 7), from master `a6cbc7a`:
the proofs whose cost to the solver moved with facts unrelated to them
are made steady, so that every control is caught by the error it was
written for. Ghost code only (below); nothing was timed.

**Tool and method.** As P4 (Verus 0.2026.10.04.426d8b0, Z3 4.16.0,
rustc 1.98.1). A proof's cost is the solver's resource count that
`--time-expanded --output-json` reports for each function, here in
millions of units. A function's figure is the sum of its queries: its
body's, and one for each loop proven on its own. The limit, 30 million
by default (`--rlimit 10`), binds each query, not the sum: `subsets`,
15.2 in all, verifies with the limit lowered to 9.9 million (`--rlimit
3.3`) and to 7.5 (`--rlimit 2.5`), and fails at 5.1 (`--rlimit 1.7`),
where its body's query and its loop over the states each pass it;
`minimise_table`, 13.3 in all, verifies at 9.9 and fails at 5.1 in its
body's query. Each cost was read over six runs of the whole crate, as
the gate verifies it: Z3's default seed and seeds 1 to 5
(`--smt-option smt.random_seed=N`), on master and on the final tree.
Trials ran by module (`--verify-module`; a module is a query bucket of
its own, so a function costs there what it costs in the whole crate),
at the default seed first; `--profile-all` gave the quantifier
instantiations of the dearest queries. Each run took the machine lock
alone.

**The costs.** Over the six runs, the lowest and the highest, master
against the final tree, the whole crate (every run: master 841 items
verified, the final tree 857, 0 errors; about 46 s each):

| proof | master | now |
|---|---|---|
| `CodePointSet::complement` | 2.7–11.6 | 0.7–1.0 |
| `Lower::build_set` | 5.2–22.1 | 4.2–5.9 |
| `Lower::exit` | 6.7–14.7 | 4.3–6.4 |
| `classify` (the class check) | 21.1–26.9 | 6.8–7.7 |
| `lemma_mark` (now with its five parts) | 5.0–18.6 | 2.1–2.6 |
| `subsets` | 14.9–16.2 | 14.9–16.2 |
| `minimise_table` | 12.9–14.2 | 12.6–13.7 |
| `CodePointSet::union` | 1.3–2.1 | 0.6–0.8 |
| `Build::eval` (its limit 1,200) | 37.6–90.3 | 57.3–238.7 |

Every other function costs less than 10 in every run (the dearest,
`Refiner::refine`, 7.2–9.2).

**Findings.**
1. *A matching loop in the sets' invariant.* `ranges_wf` states the
   intervals' order by neighbours, `r[k - 1].1 + 1 < r[k].0`, and was
   triggered on the interval `r[k]`: an instance at `k` makes the term
   `r[k - 1]`, which matches again, down the sequence. It is the loop
   P4 met in the specification's sets ("What did not work" there), here
   in every query that knows a set's invariant: `set.rs`, and every
   caller of the set operations (lowering's `build_set`, the product).
   A query that holds cost what the solver's order of instances
   happened to be; one that fails could not saturate, so k04 ran to the
   limit before its overflow was found, and k07 took `complement`,
   after it in the module, to the limit. The trigger is now the low end,
   `r[k].0`; an instance makes `r[k - 1].1`, which matches nothing, and
   every proof that reads the order names the low end it compares
   already. The definition's meaning is unchanged, and no proof needed
   another step.
2. *`Lower::exit` was one query.* Its loop over a node's children's
   sizes was proven in the function's query
   (`verifier::loop_isolation(false)`), so one query held every arm of
   the match and the loop together. The loop is now isolated, Verus's
   default, with the one fact its body took from before it, that the
   children's sizes together are within the running bound, a clause of
   its invariant.
3. *The class check was one query*, steady but at two thirds of the
   limit, and a broken copy (g30, at P4's gate) took it past. Its
   profile showed no loop: 9,185 instantiations over 84 quantifiers,
   none of which has more than 13% of them. Ten of its top-level
   loops, those that call neither of its closures (`refuse`,
   `span_of`), are now isolated, each invariant stating what the body
   reads from before the loop (`n` and the tables' lengths, and as
   needed `ir.wf()`, `parents_ok`, `roots_ok`, `group_nodes_ok`,
   `ids_ok`); the loops nested in them, and the three that call a
   closure, stay in their enclosing query, where an invariant would
   otherwise carry the closure's contract. The loop that relates each
   reader to its groups calls `lemma_key_orders` for its own query, as
   the function's start does.
4. *`lemma_mark` was one query of every clause of `Part::inv`* after the
   swap. One clause, that a set's range holds its elements, is
   triggered on a pair of terms (`first[s]`, `elems[i]`) and took 44% of
   the 9,113 instantiations. The lemma now calls four lemmas, one for
   each group of clauses (the permutation, the sets' ranges, the
   touched list, the marks), each with the steps it had, and a fifth
   that states the facts of the swap they start from; its contract is
   as it was.
5. *`subsets` and `minimise_table` are steady*, and their figures above
   half the limit are sums. Decision (2026-12-04): both are left as
   they are, because each moves by less than a tenth over the six runs
   and no query of either reaches a third of the limit (Tool and
   method, above).
6. *`Build::eval` moved with the trigger of finding 1* (by the tree with
   that change alone, 62.5–236.6), under its own limit of 1,200
   (`verifier::rlimit(400)`), and spreads fourfold over the seeds where
   it spread 2.4-fold. Its profile at seed 5 is master's: the same
   dearest quantifier, an AST's children before their parent (`ast.rs`),
   41% of about 45,600 instantiations on the final tree and of 44,600 on
   master. Its spread is its own query's, within a fifth of its limit;
   not looked into further.

**The controls.** Every control of the gate makes the same change of
the source as on master (each copy's diff against `src/` compared, all
217). The copies that took a body past its limit at P4's gate or at the
class check's round, by the gate (`tools/verus.sh proof`) then and now:

| control | P4's gate | now |
|---|---|---|
| f01 | loop invariant, and `Lower::exit` past its limit | loop invariant |
| f05 | postcondition, and `Lower::build_set` past its limit | postcondition |
| f18 | assertion, and `Lower::exit` past its limit | assertion |
| f21 | postcondition (also a limit at the class check's round) | postcondition |
| g20 | loop invariant (also a limit at the class check's round) | loop invariant |
| g30 | precondition, and the class check past its limit | precondition |
| k04 | the limit alone | overflow (`len + 2`) |
| k07 | precondition, and `complement` past its limit | precondition |

g29 (the sorted readers taken without the lemma that keeps them nodes)
reports a loop invariant before the loop as well as its precondition:
the loop over the readers, now isolated, states that they are nodes in
its invariant, and fails there too. The table of controls says so.

Twelve other rows of the table named an error the gate does not report,
or left out one it does: c01, d02, d03, f14, i01, i02, i04, i05, i06,
i09, i14 and k01 (k01, for one, reports its loop invariant and not the
overflow the row named). Run again on master's tree, the whole crate,
the nine in modules this round changed (f14, the i series, k01) report
there what they report now; c01, d02 and d03, in `pikevm.rs`, whose
proofs reach nothing this round changed, were not run again. The nine
rows were behind the gate before this round; all twelve now say what it
reports.

**What the changes compile to.** Each tree built at one path, the final
source against master `a6cbc7a`, the default release profile (16
codegen units):
- The source as rustc sees it (`RUSTC_BOOTSTRAP=1 cargo rustc --release
  --lib -- -Zunpretty=expanded`, the annotations erased): identical,
  14,615 lines.
- The library's 700 functions: identical byte for byte, with the hashes
  LLVM appends to local symbols (`.llvm.N`, which follow the module's
  bytes) masked. The other bytes that differ are the line numbers in
  panic locations below the lines the annotations add.
- Built with the panic locations' file, line and column left out
  (`-Zlocation-detail=none`, through `RUSTC_BOOTSTRAP=1`): all 16
  object files byte-identical.

**What did not work.**
- The sets' order stated pairwise, with both terms as triggers, as
  `lang.rs` states the specification's sets (`ordered`): as steady as
  the trigger on the low end (`complement` 1.0; k04 and k07 their own
  errors), but every proof that establishes the invariant had to be
  rewritten; the trigger alone needs none.
- `Lower::exit` on a solver of its own (`verifier::spinoff_prover`),
  its loop not isolated: 9.6 at the default seed, where isolating the
  loop gave 5.7.
- The class check with only its dearest loop isolated (the readers'
  relation to their groups): 14.2 at the default seed; the ten loops
  together, 6.7.

**Checks.** On the final source (`ed3434b`; the commit after it changes
only the record), in the container, under the machine lock:
`ES_REGEX_REQUIRE_NODE=1 ES_REGEX_REQUIRE_DATA=1 cargo test --release`
passes 164 tests (157, 3, 2 and 2 by test binary), 3 ignored, as on
master; `cargo clippy --release --all-targets` with zero warnings; the
`no_std` build for `thumbv7em-none-eabi`; `cargo fmt --check` in the
crate, `fuzz/` and `tools/ucd-gen/`; the generator's Clippy with zero
warnings and its `--check`; the fuzzing configuration building
(`tools/fuzz.sh build`); and the proof gate, `tools/verus.sh proof`, which
verifies `src/` (857 items, 0 errors) and catches all 217 copies, each
by a definite error and none by a resource limit, in 6 h 29 min of wall
time, other runs taking the machine lock in turn (3 h 13 min alone at
P4). No fuzzing campaign: no code that runs changed (above).

**Left open.** `Build::eval`'s spread over the seeds (finding 6), under
its own limit.

## P4's second round and the upkeep round, merged (2026-12-04)

The two rounds above, each gated on its own tree, merged (the sources
without conflict) and gated again on the merged tree, before master moved
to it.

**Gate.** `tools/verus.sh proof`: `src/` verifies 900 items, 0 errors;
all 257 copies rejected. One copy passes a resource limit, l19 (beside the
loop invariant it was written for, as at the second round's own gate);
f04, k07 and k04 each report their definite error alone, k04 the overflow
at `len + 2`. 3 h 41 min, sharing the machine lock with documentation
builds. Merge checks on the merged tree: the tests with the data and
Node.js required (164 passed, 3 ignored, as on master), clippy with zero
warnings, the `no_std` build, `cargo fmt --check` in the crate, `fuzz/`
and `tools/ucd-gen`.

**Fuzzing campaign** for the second round's three closures (no function's
machine code changed, but they are matcher source): `tools/fuzz.sh run
<target> -jobs=16 -workers=16 -max_total_time=3600` per target, on
`4f85a9f`. No
crash, timeout or failed assertion in any target.

| target | inputs | coverage |
|---|---|---|
| parse | 1,670,803 | 7,049 → 7,053 |
| differential | 2,657,732 | 7,783 → 7,819 |
| bound | 2,335,944 | 7,243 → 7,278 |

Inputs are the sum of the 16 jobs' executed units; coverage is the
lowest at start and the highest at the end over the jobs.

## Round 2 (2026-12-05): the table again on Zen 3 at `a887603`, and the first on the N2

Round 1's protocol repeated on master at `a887603`, the tree prepared for
the first release: the engine through stage E7 (bounded backreferences)
and the proof track through P4's second round, with the changes those
rounds made to construction. Round 1's table was taken at `8356aea`,
before both. On Zen 3, round 1's three sessions (`aa2`, `t1`, `c1`) as
`aa3`, `t2` and `c2`; on the N2, the same three on each of its two cores,
its first measurement. Nothing is scored: no change is judged here, and
round 1 and round 2 are not an A/B (their binaries come from different
trees, were timed in different sessions, on a different kernel).

**Builds.**
- es-regex at `a887603` (clean tree), with the harness as committed
  there. The harness's timed code is round 1's: since `8356aea` only
  `tables`, `tools/bench.sh` and the workload's reader (the source-schema
  fields) changed.
- rustc 1.98.1 (`48a229cea`, 2026-09-01), the harness's profile:
  `opt-level = 3`, `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`,
  `debug = 1`; no `-C target-cpu`; every engine in one binary, a
  position-independent executable.
- Zen 3, built in the `dev` container by `tools/bench.sh build`: d16
  (`esb-d16-a`, md5 `328bb2ebad2f`, and its byte-identical copy
  `esb-d16-b`) and f64 (`esb-f64-a`, md5 `bd1544c203d7`).
- N2, built on the N2 by the same cargo command (aarch64-unknown-linux-gnu,
  rustc 1.98.1 `48a229cea`), from a `git archive` of `a887603` and the
  same vendored crates, offline, with `RUSTUP_TOOLCHAIN=1.98.1` in place
  of `rust-toolchain.toml` (whose x86-64 and thumbv7em targets are not
  installed there): d16 md5 `a3ce6052572a`, f64 md5 `74594a6c0227`.
- Engines as in round 1 (`bench/Cargo.lock` unchanged): `regex` 1.13.1,
  the yardstick; regex-lite 0.1.9 on json-schema-check's `translate`;
  `jsc`, json-schema-check's `ecma::Pattern` as copied at `54a20e2`, the
  validator's matcher before stage E4 (today's wraps this engine), kept
  as round 1's column; fancy-regex 0.19.2, the lookaround set's
  yardstick; regress 0.12.0; perex 0.1.18.

**Workload.** Round 1's file, `b26f557b0689ede0` (1,170,964 bytes; 742
tuning, 235 held-out and 39 lookaround patterns; 25,591, 9,959 and 2,154
pairs). Regenerated by `tools/bench.sh workload` from json-schema-check
at `e3c4339` (its sets unchanged since `54a20e2`), it gives the same
patterns, pairs and fields byte for byte; only the header line that names
json-schema-check's commit differs, and with it the hash
(`6338b707f4019f1b`). The sessions timed round 1's file, so that both
rounds name one workload.

**The check** (`tools/bench.sh check`, on Zen 3): es-regex compiles all
1,016 patterns and agrees with V8 (Node.js 22.22.2) on all 37,704 pairs
and with its reference matcher on all 37,645 it ran (59 strings over 200
code points not run, none undecided); every other engine agrees with
es-regex on every pair it times. The 118 exclusions are round 1's: the 39
lookaround patterns in `regex`, `lite` and `jsc`, and one held-out
pattern in regress's column for time (65.3 ms for one pass over its 64
strings against the 50 ms cap; 58.3 ms in round 1). On the N2, the d16
binary's check without V8 or the reference matcher (neither is installed
there): every engine agrees with es-regex on every pair it times, and the
exclusions are the same 118 by cell and reason (regress's pass 246.8
ms). Both machines time the cells of the Zen 3 check's exclusion file.

**Machines and sessions.**
- **Zen 3:** Ryzen 9 5950X, core 4 (`taskset`), performance governor
  (amd-pstate active, energy preference performance), boost on, kernel
  7.3.6 (7.2.15 in round 1), full address-space randomisation
  (`randomize_va_space` 2); the rootless `dev` container, glibc 2.42, its
  stock allocator. Every process under `env -i` through names of one
  length, the binaries in turn and the order reversed on even runs, the
  engines interleaved within a pattern, samples of about 1 ms, after a
  quiet-machine wait (load under 1.5; one process waited 15 s, in `aa3`).
  The three sessions ran back to back under one holding of the machine
  lock (`tools/bench.sh session`'s own lock pointed at another file, so
  that it could not wait on the one already held). Nobody used
  the machine meanwhile: whether it was in use was read every 30 s, 100
  readings, and one that said so would have stopped the session and
  discarded it.
- **The N2:** Odroid N2 (Amlogic S922X), Ubuntu 24.04, kernel 6.6
  (`6.6.121-147pmu`), glibc 2.39, performance governor on every core; the
  A73 on core 2 and the A53 on core 1 (core 0 takes most interrupts), full
  address-space randomisation, natively. Each session is the
  `SESSION_LOOP` body of `tools/bench.sh` at `a887603`, run by `bash` on
  the N2 with Zen 3's knobs (all seven engines, 5 samples after 1 warm-up
  round, samples of about 1 ms, the quiet-machine wait, `env -i`, names of
  one length, the order reversed on even runs, pinned by `taskset`); the
  six sessions were queued, the A73's first, under the N2's lock
  throughout. The N2's times below are its own clock, which ran 34 s
  behind the Zen 3 machine's synchronised clock.

| machine | session | binaries | samples / warm-up | runs | processes | time (UTC) | length |
|---|---|---|---|---:|---:|---|---:|
| Zen 3 | `aa3` | `esb-d16-a`, `esb-d16-b` | 5 / 1 | 12 | 24 of 46-47 s | 10:35:56-10:54:50 | 1,134 s |
| Zen 3 | `t2` | `esb-d16-a`, `esb-f64-a` | 5 / 1 | 12 | 24 of 46-47 s | 10:54:50-11:13:29 | 1,118 s |
| Zen 3 | `c2` (compile) | `esb-d16-a`, `esb-f64-a` | 5 / 1 | 6 | 12 of 46-47 s | 11:13:29-11:22:52 | 563 s |
| A73 | `aa3` | `esb-d16-a`, `esb-d16-b` | 5 / 1 | 12 | 24 of 48-49 s | 10:42:12-11:01:38 | 1,166 s |
| A73 | `t2` | `esb-d16-a`, `esb-f64-a` | 5 / 1 | 12 | 24 of 48-49 s | 11:01:38-11:21:04 | 1,166 s |
| A73 | `c2` (compile) | `esb-d16-a`, `esb-f64-a` | 5 / 1 | 6 | 12 of 50-51 s | 11:21:04-11:31:07 | 603 s |
| A53 | `aa3` | `esb-d16-a`, `esb-d16-b` | 5 / 1 | 12 | 24 of 49-50 s | 11:31:07-11:50:55 | 1,188 s |
| A53 | `t2` | `esb-d16-a`, `esb-f64-a` | 5 / 1 | 12 | 24 of 49-50 s | 11:50:55-12:10:43 | 1,188 s |
| A53 | `c2` (compile) | `esb-d16-a`, `esb-f64-a` | 5 / 1 | 6 | 12 of 56 s | 12:10:43-12:21:55 | 672 s |

Every session timed all seven engines. No process on the N2 waited for a
quiet machine.

### The A/A on Zen 3 (`aa3`)

es-regex's ratio over each engine, its change from `esb-d16-a` to the
byte-identical `esb-d16-b` (median / p90 / worst, %), with round 1's
`aa2` beside it:

| es-regex's ratio over | tuning: median / p90 / worst | within 1% / 3% | held-out: median / p90 / worst | within 1% / 3% |
|---|---|---|---|---|
| `regex` | 0.50 / 9.80 / 20.48 | 454 / 531 of 742 | 0.55 / 5.00 / 21.28 | 149 / 191 of 235 |
| regex-lite | 0.62 / 9.67 / 20.24 | 436 / 529 | 0.52 / 4.76 / 21.39 | 153 / 194 |
| `jsc` | 0.65 / 10.86 / 32.96 | 431 / 512 | 0.52 / 7.39 / 27.30 | 154 / 178 |
| `regex`, round 1 (`aa2`) | 0.24 / 6.28 / 13.98 | 539 / 592 | 0.33 / 4.38 / 18.72 | 180 / 202 |

On the lookaround set, over fancy-regex: 0.37 / 1.27 / 1.90, 32 of 39
within 1% and all 39 within 3% (round 1: 0.22 / 0.70 / 0.95, all within
1%). The rows: es-regex's tuning p90 9.81% (round 1: 6.24%), `regex`'s
0.51% (0.34%); es-regex's rows whose runs' medians spread over 10%, 513
and 522 of 742 tuning rows in the two binaries. This A/A is wider than
round 1's (tuning p90 9.8% against 6.3%, 531 cells within 3% against
592), and the width is es-regex's own: `regex`'s rows stay under 1% at
p90. Its cause is not established, any more than the levels' was in
round 1 (hypotheses H1 and H2 there); the code and its placement have
changed since, and the N2's cores (below) do not show the levels at all.
These spreads are the noise file of the table below.

### The table on Zen 3 (`t2`, compile times from `c2`)

es-regex's time per call over each engine's, the geometric mean over the
cells both time, per schema (the scored weighting) and, in brackets, per
pattern (unscored). Faster, within noise and slower count a cell only
beyond its `aa3` spread for that ratio. d16, with f64 beside it:

| set | over | d16: per schema (per pattern) | faster / within / slower | f64: per schema (per pattern) | faster / within / slower |
|---|---|---|---|---|---|
| tuning | `regex` | **0.501** (0.582) | 661 / 10 / 71 | **0.513** (0.584) | 663 / 5 / 74 |
| tuning | regex-lite | 0.053 (0.058) | 741 / 0 / 1 | 0.054 (0.058) | 741 / 0 / 1 |
| tuning | `jsc` | 0.126 (0.081) | 656 / 8 / 78 | 0.126 (0.081) | 659 / 14 / 69 |
| tuning | fancy-regex | 0.464 (0.492) | 704 / 1 / 37 | 0.470 (0.491) | 704 / 2 / 36 |
| tuning | regress | 0.118 (0.063) | 735 / 2 / 5 | 0.119 (0.063) | 736 / 0 / 6 |
| tuning | perex | 0.313 (0.219) | 734 / 0 / 8 | 0.318 (0.220) | 734 / 0 / 8 |
| heldout | `regex` | **0.566** (0.579) | 197 / 1 / 37 | **0.575** (0.583) | 198 / 1 / 36 |
| heldout | regex-lite | 0.052 (0.057) | 234 / 0 / 1 | 0.052 (0.057) | 234 / 0 / 1 |
| heldout | `jsc` | 0.125 (0.137) | 170 / 9 / 56 | 0.124 (0.135) | 167 / 17 / 51 |
| heldout | fancy-regex | 0.520 (0.521) | 206 / 0 / 29 | 0.523 (0.520) | 207 / 0 / 28 |
| heldout | regress | 0.142 (0.142) | 226 / 0 / 8 | 0.143 (0.142) | 226 / 1 / 7 |
| heldout | perex | 0.343 (0.312) | 226 / 0 / 9 | 0.346 (0.313) | 226 / 0 / 9 |
| lookaround | fancy-regex | **0.369** (0.871) | 24 / 0 / 15 | **0.371** (0.871) | 24 / 0 / 15 |
| lookaround | regress | 0.347 (0.765) | 23 / 0 / 16 | 0.342 (0.757) | 23 / 0 / 16 |
| lookaround | perex | 0.248 (0.779) | 18 / 0 / 21 | 0.248 (0.779) | 18 / 0 / 21 |

Geometric mean time per call, d16, in the order es-regex, `regex`,
fancy-regex, perex, `jsc`, regress, regex-lite: tuning 5.04, 8.66, 10.24,
23.03, 62.49, 80.01, 87.51 ns; held-out 7.90, 13.64, 15.18, 25.35, 57.69,
54.86 (over its 234 cells, where es-regex's is 7.78), 139.03 ns;
lookaround es-regex 105.28 ns, fancy-regex 120.91, perex 135.17, regress
137.65.

**By es-regex's rung**, against the yardstick, per schema (per pattern):

| set | rung | cells | d16 | f64 | faster / within / slower (d16) |
|---|---|---:|---|---|---|
| tuning | L0 | 125 | 0.510 (0.694) | 0.520 (0.687) | 75 / 0 / 50 |
| tuning | L1 | 616 | 0.536 (0.555) | 0.545 (0.559) | 586 / 10 / 20 |
| tuning | L3 | 1 | 795.7 | 702.0 | 0 / 0 / 1 |
| heldout | L0 | 95 | 0.504 (0.611) | 0.510 (0.607) | 72 / 0 / 23 |
| heldout | L1 | 139 | 0.590 (0.541) | 0.600 (0.550) | 125 / 1 / 13 |
| heldout | L3 | 1 | 41.06 | 41.24 | 0 / 0 / 1 |
| lookaround | LA | 39 | 0.369 (0.871) | 0.371 (0.871) | 24 / 0 / 15 |

**Where es-regex is slower** (d16). Against `regex`, 71 of the 742
tuning cells and 37 of the 235 held-out cells beyond their spread (74 and
36 in f64); against fancy-regex, 15 of the 39 lookaround cells. The worst
tuning cells against `regex` are round 1's, in nearly its order: the one
L3 pattern, `utcm-monitor.json`'s 46,277-character case-insensitive
alternation, over the DFA's default budget, r 796 (12.33 us a call
against 15.50 ns; 702 in f64, where `regex` takes 17.56 ns: es-regex's
time is 12.31 to 12.35 us in all four binaries of the two rounds, and the
cell's r moves with the yardstick's placement); then `1.2` (3.59),
`^(pwa|PWA|Pwa)$` (3.31), `^(CRLF|LF|crlf|lf)$` (2.95), `[^/]+/.+`
(2.94, strings of up to 796 bytes), `^(ElmahIo|Elmahio|elmahIo|elmahio)$`
(2.81), `[0-9]+(\.[0-9]+){3}` (2.70, up to 2,212 bytes) and
`http://schema.org` (2.67). On the held-out set (measured, not studied):
its L3 pattern (`dein.json`, a URL pattern with a `{1,256}` repetition;
r 41.06, 720.68 ns against 17.55 ns), `[^/]+/.+` on strings of up to
3,933 bytes (18.36, 310.07 ns against 16.88 ns), an unanchored UUID shape
(9.35), then two L0 cells at 4.80 and five between 1.9 and 2.6; the three
worst are within 2.5% of their round-1 r. Against `jsc` (the validator's
old string operations and regex-lite), 78 tuning cells are slower, the
worst `^(pwa|PWA|Pwa)$` (3.93: 13.26 ns against 3.38 ns). On the
lookaround set the worst are the zeropress patterns, 5.5 to 6.0 times
fancy-regex's time; `zeropress-preview-data-0.7.json`'s 11 cells have a
geometric mean r of 3.12 and `zeropress-build-pages-config-1.0.json`'s 6
of 2.30, which is why the set's figure is 0.871 per pattern and 0.369 per
schema.

**Long strings** (reported apart, kept in every figure), against
`regex`, d16, per schema (per pattern): the tuning set's 15 cells with a
string over 256 bytes 1.009 (0.762), its other 727 cells 0.465 (0.578);
the held-out set's 9 cells 0.952 (0.942), its other 226 0.547 (0.568).
Round 1: 1.013 (0.770) and 0.477 (0.596); 0.999 (0.960) and 0.564
(0.582).

**Compile time** (unscored; one compilation, translation included,
dropped inside the clock), geometric mean per pattern, d16 (f64 within
0.7%):

| set | es-regex | `regex` | regex-lite | `jsc` | fancy-regex | regress | perex | es-regex's median / p90 / max |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| tuning | 22.98 us | 34.54 us | 6.32 us | 4.96 us | 36.36 us | 4.70 us | 3.65 us | 35.01 us / 109.25 us / 3.28 ms |
| heldout | 5.75 us | 14.80 us | 1.76 us | 906 ns | 14.78 us | 1.53 us | 1.49 us | 5.12 us / 28.89 us / 2.35 ms |
| lookaround | 53.42 us | -- | -- | -- | 68.15 us | 6.34 us | 3.05 us | 51.89 us / 374.60 us / 547.67 us |

es-regex's compile over `regex`'s: 0.268 per schema (0.665 per pattern)
on the tuning set, 0.296 (0.389) on the held-out set; its slowest is the
L3 pattern, 3.28 ms against `regex`'s 13.03 ms.

**Stability.** es-regex's rows keep their process-to-process levels: 481
of `esb-d16-a`'s 742 tuning rows have runs' medians over 10% apart (452 of
`esb-f64-a`'s; 445 in round 1's `t1`). Rows more than twice their
median in one process: 24 es-regex rows in `esb-d16-a`, 23 of them in one
process (its run 7: consecutive `utcm-monitor.json` cells at about 17 ns
against 3.4 to 4.3 ns in their other runs, while the other engines,
timed interleaved on the same patterns, had at most 3 such rows in that
process), and 3 in `esb-f64-a`; at most 8 for any other engine and
binary. No row had a bimodal run by its `dist` line.

**Against round 1** (same layouts, sessions `t1` and `t2`):

| set | over | round 1, `8356aea`: d16 / f64 | round 2, `a887603`: d16 / f64 |
|---|---|---|---|
| tuning | `regex` | 0.514 (0.599) / 0.518 (0.600) | 0.501 (0.582) / 0.513 (0.584) |
| heldout | `regex` | 0.584 (0.593) / 0.580 (0.589) | 0.566 (0.579) / 0.575 (0.583) |
| lookaround | fancy-regex | 0.370 (0.873) / 0.372 (0.872) | 0.369 (0.871) / 0.371 (0.871) |

Per cell, r in round 2 over r in round 1 for the same layout has a
geometric mean of 0.971 (d16) and 0.974 (f64) on the tuning set, 0.977
and 0.990 on the held-out set, and 0.998 and 0.999 on the lookaround set;
on the tuning set 88 cells fell by more than 10% and 4 rose by more than
10% in d16 (74 and 3 in f64), against a per-cell A/A spread whose p90 is
9.8% in this round. es-regex's geometric mean time per call went from
5.16 to 5.04 ns on the tuning set and from 8.01 to 7.90 ns on the
held-out set, `regex`'s from 8.60 to 8.66 and from 13.50 to 13.64 ns.
The two rounds agree to within about 3% at the level of a set, in both
layouts and both weightings (the largest move, the held-out set per
schema in d16, 0.584 to 0.566); the small move in es-regex's favour is not attributed (the tree,
the kernel and both binaries' placement changed between them), and no
gain is claimed from it. Round 1's leads stand as they were: the same
cells are worst, by about the same ratios.

### The N2 (A73 and A53)

**The A/A** (`aa3` on each core), es-regex's ratio over the yardstick
(median / p90 / worst, %):

| core | over | tuning | within 1% / 3% | held-out | within 1% / 3% |
|---|---|---|---|---|---|
| A73 | `regex` | 0.29 / 1.18 / 4.28 | 645 / 733 of 742 | 0.23 / 0.89 / 3.21 | 216 / 234 of 235 |
| A53 | `regex` | 0.32 / 0.92 / 2.06 | 683 / 742 | 0.45 / 1.13 / 1.77 | 196 / 235 |

On the lookaround set, over fancy-regex: 0.25 / 0.84 / 1.38 on the A73
(35 within 1%, all 39 within 3%), 0.15 / 0.49 / 0.82 on the A53 (all 39
within 1%). es-regex's rows: tuning p90 0.67% on the A73 and 0.30% on the
A53 (Zen 3: 9.81%); rows whose runs' medians spread over 10% in `t2`,
7 of 742 tuning rows on the A73 and none on the A53 (Zen 3: 481). The
process-to-process levels that make most of Zen 3's noise do not appear
on either N2 core. That fits round 1's H1 (something indexed by the
code's randomised address on Zen 3, such as its branch predictors) but
does not test it. With spreads this narrow, a cell near r = 1 counts as
faster or slower on the N2 where on Zen 3 it would count as within noise,
so the counts below are not comparable across the machines; the
geometric means are.

**The table** (`t2`, compile times from `c2`): es-regex's time per call
over each engine's, geometric mean per schema (per pattern), with the
cells faster, within noise and slower beyond the core's `aa3` spread,
d16; f64 beside it:

| set | over | A73, d16 | faster / within / slower | A73, f64 | A53, d16 | faster / within / slower | A53, f64 |
|---|---|---|---|---|---|---|---|
| tuning | `regex` | **0.604** (0.698) | 592 / 3 / 147 | **0.604** (0.699) | **0.480** (0.601) | 622 / 0 / 120 | **0.480** (0.601) |
| tuning | regex-lite | 0.062 (0.067) | 742 / 0 / 0 | 0.062 (0.068) | 0.055 (0.063) | 742 / 0 / 0 | 0.055 (0.063) |
| tuning | `jsc` | 0.135 (0.091) | 657 / 0 / 85 | 0.136 (0.092) | 0.125 (0.086) | 679 / 0 / 63 | 0.125 (0.086) |
| tuning | fancy-regex | 0.531 (0.569) | 694 / 1 / 47 | 0.531 (0.571) | 0.437 (0.503) | 701 / 0 / 41 | 0.439 (0.504) |
| tuning | regress | 0.130 (0.074) | 736 / 0 / 6 | 0.130 (0.074) | 0.118 (0.069) | 737 / 0 / 5 | 0.118 (0.069) |
| tuning | perex | 0.293 (0.203) | 735 / 0 / 7 | 0.292 (0.203) | 0.314 (0.235) | 735 / 0 / 7 | 0.314 (0.235) |
| heldout | `regex` | **0.683** (0.677) | 178 / 0 / 57 | **0.683** (0.678) | **0.540** (0.546) | 190 / 0 / 45 | **0.541** (0.547) |
| heldout | regex-lite | 0.061 (0.064) | 234 / 0 / 1 | 0.061 (0.065) | 0.054 (0.059) | 234 / 0 / 1 | 0.055 (0.059) |
| heldout | `jsc` | 0.134 (0.146) | 167 / 0 / 68 | 0.135 (0.146) | 0.125 (0.137) | 189 / 0 / 46 | 0.125 (0.137) |
| heldout | fancy-regex | 0.595 (0.578) | 202 / 0 / 33 | 0.596 (0.579) | 0.490 (0.486) | 207 / 1 / 27 | 0.492 (0.488) |
| heldout | regress | 0.158 (0.150) | 227 / 0 / 7 | 0.158 (0.150) | 0.142 (0.137) | 227 / 0 / 7 | 0.142 (0.137) |
| heldout | perex | 0.320 (0.285) | 226 / 0 / 9 | 0.319 (0.284) | 0.341 (0.309) | 226 / 0 / 9 | 0.341 (0.310) |
| lookaround | fancy-regex | **0.400** (0.976) | 24 / 0 / 15 | **0.400** (0.979) | **0.332** (0.812) | 24 / 0 / 15 | **0.332** (0.815) |
| lookaround | regress | 0.388 (0.829) | 23 / 0 / 16 | 0.388 (0.831) | 0.309 (0.676) | 24 / 0 / 15 | 0.311 (0.684) |
| lookaround | perex | 0.304 (0.838) | 22 / 0 / 17 | 0.299 (0.830) | 0.266 (0.779) | 24 / 0 / 15 | 0.265 (0.780) |

In f64 the yardstick's counts are 594 / 3 / 145, 177 / 0 / 58 and 24 / 0
/ 15 on the A73, and 622 / 0 / 120, 191 / 0 / 44 and 24 / 0 / 15 on the
A53; the two layouts' figures above differ by at most 0.008 (the
lookaround set's, against perex on the A73 and regress on the A53, per
pattern).

Geometric mean time per call, d16, in the order es-regex, `regex`,
fancy-regex, perex, `jsc`, regress, regex-lite:
- A73: tuning 27.46, 39.34, 48.24, 135.33, 300.75, 371.13, 408.82 ns;
  held-out 40.57, 59.89, 70.25, 142.60, 278.59, 267.12 (over its 234
  cells, where es-regex's is 40.07), 633.53 ns; lookaround es-regex
  520.54 ns, fancy-regex 533.22, perex 621.34, regress 628.08.
- A53: tuning 48.37, 80.54, 96.23, 206.05, 563.88, 705.18, 773.47 ns;
  held-out 70.14, 128.54, 144.37, 226.69, 511.26, 506.90 (es-regex
  69.21), 1,190 ns; lookaround es-regex 799.54 ns, fancy-regex 985.05,
  perex 1,030, regress 1,180.

**By es-regex's rung**, against the yardstick, d16, per schema (per
pattern), faster / within / slower:

| set | rung | cells | A73 | A53 |
|---|---|---:|---|---|
| tuning | L0 | 125 | 0.661 (0.862), 70 / 0 / 55 | 0.488 (0.674), 75 / 0 / 50 |
| tuning | L1 | 616 | 0.606 (0.661), 522 / 3 / 91 | 0.526 (0.580), 547 / 0 / 69 |
| tuning | L3 | 1 | 1,043 | 722.9 |
| heldout | L0 | 95 | 0.650 (0.755), 65 / 0 / 30 | 0.469 (0.557), 69 / 0 / 26 |
| heldout | L1 | 139 | 0.665 (0.609), 113 / 0 / 26 | 0.576 (0.522), 121 / 0 / 18 |
| heldout | L3 | 1 | 58.16 | 40.97 |
| lookaround | LA | 39 | 0.400 (0.976), 24 / 0 / 15 | 0.332 (0.812), 24 / 0 / 15 |

**Where es-regex is slower** (d16). The worst tuning cells against
`regex` are of Zen 3's kinds, with `1.1` and two anchored hex shapes
among them: on the A73,
the L3 pattern at r 1,043 (61.91 us a call against 59.33 ns), then `1.2`
(4.82), `http://schema.org` (4.27), `^(pwa|PWA|Pwa)$` (3.39), `1.1`
(3.09), `^(CRLF|LF|crlf|lf)$` (3.07), `^[a-fA-F0-9]{64}$` and
`^[a-fA-F0-9]{32}$` (3.05 and 3.04, strings of up to 10 bytes); on the
A53, the L3 pattern at 723 (90.51 us against 125.21 ns), then `1.2`
(3.30), `^(pwa|PWA|Pwa)$` (3.29), `http://schema.org` (3.03) and the two
hex shapes (2.86, 2.83). L1 does relatively worse on the A73 than on the
other two cores (0.606 per schema, against 0.536 on Zen 3 and 0.526 on
the A53; 91 of its 616 tuning cells slower). On the held-out set
(measured, not studied): its L3 pattern (58.16 on the A73, 40.97 on the
A53), the unanchored UUID shape (17.47, 13.71), `[^/]+/.+` on strings of
up to 3,933 bytes (8.72, 8.96) and `1.0` (7.05, 4.71). On the lookaround
set the zeropress patterns, up to 6.91 times fancy-regex's time on the
A73 and 5.83 on the A53.

**Long strings**, against `regex`, d16, per schema (per pattern): the
tuning set's 15 cells 1.044 (0.878) on the A73 and 0.887 (0.726) on the
A53, its other 727 cells 0.570 (0.695) and 0.449 (0.598); the held-out
set's 9 cells 1.004 (0.940) and 0.802 (0.792), its other 226 0.682
(0.669) and 0.535 (0.538).

**Compile time** (unscored), geometric mean per pattern, d16:

| core | set | es-regex | `regex` | regex-lite | `jsc` | fancy-regex | regress | perex | es-regex's median / p90 / max |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| A73 | tuning | 93.72 us | 174.93 us | 32.55 us | 25.50 us | 187.04 us | 21.95 us | 15.79 us | 138.70 us / 379.60 us / 15.21 ms |
| A73 | heldout | 26.97 us | 80.99 us | 8.90 us | 4.60 us | 82.32 us | 7.16 us | 7.21 us | 24.67 us / 114.65 us / 10.72 ms |
| A73 | lookaround | 207.98 us | -- | -- | -- | 357.90 us | 31.80 us | 13.47 us | 201.90 us / 1.11 ms / 1.71 ms |
| A53 | tuning | 179.66 us | 377.61 us | 61.04 us | 46.62 us | 401.87 us | 41.90 us | 25.56 us | 253.20 us / 724.60 us / 28.31 ms |
| A53 | heldout | 54.79 us | 195.73 us | 17.38 us | 8.39 us | 195.56 us | 14.25 us | 11.92 us | 52.16 us / 208.51 us / 20.73 ms |
| A53 | lookaround | 382.38 us | -- | -- | -- | 971.38 us | 59.50 us | 21.83 us | 370.24 us / 2.03 ms / 2.83 ms |

es-regex's compile over `regex`'s: 0.234 per schema (0.536 per pattern)
on the A73's tuning set and 0.258 (0.333) on its held-out set; 0.192
(0.476) and 0.219 (0.280) on the A53.

**Stability.** No row of any engine had a bimodal run on either core.

### What the numbers do not show

- Two machines, three cores, one compiler (1.98.1), two layouts on each;
  no next-compiler column, since nothing here is an A/B.
- The workload is round 1's proxy: the strings of the same instances,
  not exactly the strings the validator would match with each pattern;
  and the `jsc` column is the validator's matcher before stage E4, not
  the validator as it is now.
- The yardsticks are the versions vendored in round 1, not their latest.
- The cause of es-regex's process-to-process levels on Zen 3 is not
  established, nor why this round's A/A there is wider than round 1's;
  on 211 of the 742 tuning cells a cell's spread is still beyond 3% (up
  to 20%). The N2's cores do not show the levels.
- Round 1 and round 2 differ in the tree, the kernel and the binaries'
  placement, so the change between them is not attributed to any of
  these.
- The held-out set is measured beside the tuning set and used for
  nothing else.

**Raw outputs** (`bench/out/`, not committed): `zen3/aa3/` (with
`aa-report.txt`, `aa-cells.txt`, `aa-ratios.txt` and `table-aa3.txt`),
`zen3/t2/` (`table-t2.txt`, the table with `--noise aa3 --compile c2`),
`zen3/c2/`, `zen3/build-r2/` (the build records), `zen3/idle-r2.txt`
(the 100 readings of whether the machine was in use) and `zen3/sessions-r2.txt` (the
sessions' start and end); the same for each
N2 core under `odroid-n2-a73/` and `odroid-n2-a53/`, each session's
progress beside it (`aa3.stderr`, `t2.stderr`, `c2.stderr`), and under
`odroid-n2/` the N2's build records, its check's report
(`check-n2.txt`, `exclusions-n2.txt`) and its queue's log.

## The release branch gated (2026-12-05)

The release-preparation branch at `cab2d46` (master `a887603` with the
release's documentation, manifest, notices, CI and tools, and round 2's
record; in `src/`, only comments, doc comments and one `#[cfg(test)]`
item changed) under the full proof gate, before master moved to it.

**Gate.** `tools/verus.sh proof`, through `tools/runner.sh`, in the build
container under the machine lock: `src/` verifies 900 items, 0 errors;
all 257 copies rejected, with the merged tree's results (l19 passes a
resource limit beside its loop invariant; f04, k07 and k04 each report
their definite error alone). 3 h 41 min. The commit after it changes
only `README.md`, `PLAN.md` and `docs/PRIOR-ART.md`.
