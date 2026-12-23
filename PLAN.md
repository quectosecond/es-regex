# Plan

What is current: the goal, where things stand, how a step is judged, the
semantics and scope, the Unicode data, testing, measurement, integration,
the stages and their sequence, what awaits approval, the decisions in force
and the open questions. Each step is a commit; once measurement starts
(stage E3), each measured step is also a round in `METRICS.md`. The rules
themselves are in `AGENTS.md`; the design is in `ARCHITECTURE.md`; the
literature review it rests on is `docs/PRIOR-ART.md`.

## The goal

**An ECMA-262 regex engine for JSON Schema's `pattern` that is as fast as
possible without giving up safety, with a stated worst case for every
pattern it accepts** (`AGENTS.md`, goals 1 and 2).
- **What it replaced,** for its first user: regex-lite 0.1.9 behind the
  `ecma::Pattern` of json-schema-check, the JSON Schema validator it was
  written for, so that the validator matches ECMA-262 directly, with no
  translation and no refusal of lookaround or `\p{...}` (E4).
- **The yardstick** is the `regex` crate's `is_match`: `jsonschema`'s
  default engine, fancy-regex, hands every pattern that needs no
  backtracking to the `regex` engine, and json-schema-check measured the two
  configurations as the same on its set (its `PLAN.md`, Decisions,
  2026-11-04). regex-lite is measured beside it as the baseline replaced,
  and fancy-regex as a column for the lookaround patterns it runs itself
  (Measurement).
- **How it is judged:** by its own benchmark (Measurement). The
  validator's own score, with the engine behind `ecma::Pattern`, decided
  that integration under the validator's rules (Integration, E4).
- There is no target ratio; every gain counts.

## Where things stand (2026-12-04)

- **Set up** (`0265700`): one crate with no dependencies,
  `#![forbid(unsafe_code)]` and `no_std`, rustc pinned to 1.98.1, and
  `AGENTS.md`, with the machine's own rules kept out of the
  repository. Engine code starts now that the maintainer has approved this
  plan (Decisions, 2026-11-07), with stages E1 and E2.
- **The pattern census** (`5c4b2da`; `docs/prior-art/pattern_census.md`):
  of SchemaStore's 1,267 distinct patterns, 96.4% need only a regular engine
  with `u` syntax and no Unicode data; 44 use lookahead, none lookbehind or a
  backreference; 80% are anchored at both ends; the strings matched are 8 to
  14 bytes at the median and over 99.6% ASCII.
- **The literature review** (`docs/PRIOR-ART.md` and six sourced notes):
  lookaround is linear-time; backreferences have no bound polynomial with a
  fixed exponent; for patterns without backreferences, is-match should not
  depend on ECMAScript's priorities (a premise the tests check); and three
  close Rust engines appeared in 2026 (perex, corvus-regex-ecma262,
  resharp).
- **The design** (`ARCHITECTURE.md`): an immutable engine ladder chosen per
  pattern at compile time (literal shapes, a DFA built under a budget, a
  bit-parallel position automaton, an NFA simulation), lookaround as one
  linear pass each, one O((k+1)·E·n) bound for every accepted pattern.
  Approved by the maintainer, 2026-11-07, with safe SIMD to be considered.
- **Stage E1, the parser and the IR, is done** (2026-11-08; "E1" below):
  every pattern of the JSON-Schema-Test-Suite compiles but those needing
  `\p{...}`, and every test262 syntax case it can decide without a
  JavaScript host passes (816 of 816).
- **Stage E2, the regular core, is done** (2026-11-08; "E2" below):
  `is_match` for every regular pattern, on L0's literal shapes, L1 (the
  DFA built at compile time) or L3 (the NFA simulation), which serve 124,
  616 and 1 of the tuning set's 741 distinct patterns; checked against a
  reference matcher transcribed from §22.2.2, against V8, and by
  coverage-guided fuzzing. Backreferences are refused as not yet (E7).
- **Stages E5 and E6 are done** (2026-11-08): Unicode 17.0.0 properties,
  case folding and group names (E5), and lookaround as one linear pass
  each (E6); every pattern of SchemaStore's census compiles, its 44
  lookahead patterns included.
- **Stage E7 is done** (2026-11-08; "E7" below): backreferences in the
  approved class as the maintainer widened it, rewritten into a regular
  finite-memory product that
  every rung matches, the rest refused with the condition that fails;
  test262's match assertions run for the first time (769 decided, all
  passing, 58 with a backreference). Nothing in `u` mode's scope is left
  unsupported but by design (the class's refusals) or by a limit.
- **E3's first table is taken** (2026-11-08; `METRICS.md`, round 1), on
  Zen 3 only, with the protocol it needed (12 processes a binary); the
  cells are weighted per source schema (Decisions, 2026-11-08). Nothing
  is tuned yet.
- **Stage E4, the integration, is done** (2026-11-11; "E4" below):
  json-schema-check matches every pattern through this engine, built at
  `a41f8e0` and unchanged by the integration; regex-lite and the
  translation are gone there. Judged under that project's rules and
  merged by its maintainer's decision (its `METRICS.md`, round 16).
- **P1, the proof track's first rung, is done** (2026-11-14;
  `METRICS.md`, P1; `docs/VERIFICATION.md`): Verus proves, in place in
  `src/`, that `Regex::is_match` cannot panic, overflow or run forever on
  any haystack, for every pattern whose DFAs passed their validator, which
  is proven to establish what the loops require; 16 broken copies are
  each rejected. It gates later changes to the code it covers (Decisions,
  2026-11-14).
- **P2, the step bound, is done** (2026-11-14; `METRICS.md`, P2): with a
  ghost counter beside every `count.step()`, Verus proves the bounds the
  fuzz target checks for each rung: L3 within 4·(E + 1)·(n + 1), L1
  within n + 1, the NFA within 2·E instructions; their sum over a
  lookaround plan's k + 1 rungs is by reading.
- **P3, the parser, is done** (2026-11-30; `METRICS.md`, P3): Verus
  proves that `parse` cannot panic, overflow or run forever on any pattern
  and any `Options`, and that its tree has every child before its parent;
  18 broken copies are each rejected.
- **P3b, the rest of construction, is done** (2026-12-01; `METRICS.md`,
  P3b): Verus proves that `Regex::new` and `Regex::with_options` cannot
  panic, overflow or run forever on any pattern and any `Options`, and
  that every `Regex` they return has `Regex::wf`, which `is_match`
  requires: the boundary P1 read from the code is proven, up to the items
  taken by contract (`docs/VERIFICATION.md`); 97 broken copies are each
  rejected. It gates later changes to construction (Decisions,
  2026-12-02). Each fuzz target ran an hour on 16 workers without an
  engine failure, and it was merged into master on 2026-12-02. The
  backreference class check, taken by contract at first, is proven in a
  round of its own (2026-12-02; `METRICS.md`, "P3b, the class check"),
  from facts lowering now ensures of its IR; 23 more broken copies are
  each rejected.
- **P4's first round, the DFA against its NFA, is proven** (2026-12-03;
  `METRICS.md`, "P4, the DFA against its NFA"; merged into master on
  2026-12-03): the first proof of what an answer is.
  Where `is_match` answers with the DFA, its answer on every string is
  whether the pattern's NFA matches somewhere in it, the NFA's language
  being a specification of its own (`src/lang.rs`). The chain from the
  validated NFA to the answer (the alphabet, the closures, the subset
  construction, the minimisation, the matching loop) is proven whole,
  with nothing assumed; 54 broken copies are each rejected. The proof
  found the NFA's validator accepting sets the alphabet is wrong for,
  which no pattern makes (Decisions, 2026-12-03).
- **P4's second round, L3 against its NFA, is proven** (2026-12-04;
  `METRICS.md`, "P4, L3 against its NFA"). Where `is_match` answers
  with L3, the NFA simulation, its answer on every string is whether
  the pattern's NFA matches somewhere in it, by the first round's
  specification, unchanged: a pattern without lookarounds that is not
  an L0 shape has one proven meaning whichever automaton answers. The
  rest of L3 is proven with it, for the lookaround plans' proof to
  stand on (the search with rows, the anchored search, a lookaround's
  pass in either direction, the rows' reader); nothing is claimed yet
  of those plans' answer. Nothing new is trusted, no function's machine
  code changed, and 40 broken copies are each rejected. The proof found
  no disagreement between L3 and the specification. Merged into master
  on 2026-12-04, with the upkeep round, after the merged tree's gate
  (900 items; 257 copies, each rejected) and a fuzzing campaign.
- **The differential oracle is Node.js 22.22.2** (pinned 2026-11-30,
  Decisions): V8 12.4 with ICU 78.2, whose Unicode 17.0 is the engine's
  version, so the 156 listed disagreements of the Unicode-version kind are
  gone from `tests/node/`, and what is left there is V8's own (a start
  inside a surrogate pair, the script value `Hrkt` refused).
- **Publication on GitHub is approved** (2026-12-23; prepared since
  2026-12-04; "Publication" below): drafts of the README, the security policy, the third-party
  notices, a map of the documents, the crate documentation for users and
  a CI workflow, with the claims tables revised; the version (0.1.0), the
  address, the manifest, the licences of the copied texts and the API
  review settled (Decisions, 2026-12-04). crates.io comes later.

## How every step is judged

1. Tests (`cargo test --release`), clippy with zero warnings,
   `cargo fmt --check`, the `no_std` build for `thumbv7em-none-eabi`.
2. From stage E2: the conformance counts (test262's selected tests and the
   JSON-Schema-Test-Suite's pattern tests) with their skip lists exact, and
   differential agreement with the reference matcher, every disagreement
   explained (Testing).
3. From stage E2: the step-bound tests (`ARCHITECTURE.md`, "The worst-case
   guarantee").
4. From stage E3: the benchmark protocol and the score, noise, floor and
   held-out guard (Measurement), with the next-compiler column for a change
   to a matching loop.
5. A commit per step, from the host, under the maintainer's git identity;
   once measurement starts, a round in `METRICS.md` per measured step,
   negative results included.
6. From P1: a change to the code the proof covers (the matching loops,
   `Regex::is_match`, `Dfa::check`, `Nfa::check`, from P3 the parser, and
   from P3b the rest of construction; `docs/VERIFICATION.md`) verifies
   with `tools/verus.sh proof`, every control caught, and carries the
   proof's update if it needs one.

## Semantics (approved by the maintainer, 2026-11-07)

The scope, each point with its reason and the alternatives set aside:
1. **ECMA-262's pattern grammar and semantics in `u` mode, at the latest
   edition (ES2026, the 17th, June 2026).** JSON Schema 2020-12 asks for the
   `u` flag and cites the 11th edition (2020) normatively. The proposals
   finished since add flags (`d` in 2022, `v` in 2024), a library function
   (`RegExp.escape`, 2026), and syntax that was an error before (modifiers
   `(?i:...)` and duplicate group names in different alternatives, both
   2025); none of them is listed as changing what a pattern valid in `u`
   mode in 2020 means (the ECMAScript note, §6, an inference from that list
   to be confirmed against test262), so the latest edition accepts every
   2020 pattern with the same meaning. An option can later refuse the post-2020 syntax for
   strict 2020-12 conformance, as corvus-regex-ecma262 offers. Stage 3
   proposals (buffer boundaries `\A`, `\z`, `\Z`) wait for the edition that
   includes them.
2. **Annex B is refused,** with an error that says the syntax is valid only
   without `u`. Under `u` the specification applies none of Annex B (B.1.2);
   SchemaStore uses none of it (the census). The validator it was written
   for, whose translation into regex-lite accepted some (`\p` without
   braces, a lone `{`), refuses them too since the integration (E4). A
   lenient mode is possible later.
3. **Flags.** JSON Schema has none; the matching is unanchored. Modifiers
   bring `i`, `m` and `s` inside a pattern, so the engine implements them,
   and `Options` exposes them as flags for other callers. `i` folds by
   CaseFolding.txt's C and S entries, as `u` mode specifies.
4. **Backreferences:** accepted in a class that keeps the linear bound
   (approved 2026-11-07, widened by the maintainer 2026-11-08): a
   backreference that can read no group matches the empty string wherever
   it is; one that can read a group is inside no lookaround, and each
   group it can read is inside no lookaround and no quantifier but `?`,
   `{0,1}`, `{0}` and `{1}`, its language finite and small
   (`ARCHITECTURE.md`, "Backreferences", says why each excluded case
   changes the answer); refused otherwise, with the reason. The class can
   widen further where ECMA-262's capture reset and empty check are
   modelled exactly. A budgeted path for general backreferences, with a
   distinct "undecided" result, is a later opt-in for callers other than
   the validator. Alternatives: refuse all (the behaviour before stage
   E7), or accept all under a budget (no bound).
5. **The `v` flag** (ES2024) later, as an opt-in: JSON Schema asks for `u`,
   and `v` refuses some `u` syntax, so it cannot be the default.
6. **Out of scope:** the non-`u` mode over UTF-16 code units (Rust strings
   hold code points), captures and match positions in the first version (the
   validator asks yes or no; a `find` API can follow, with the PLDI 2024
   algorithms for ECMAScript's capture semantics).
7. **Lone surrogate escapes** (`\uD800` alone) are accepted and match
   nothing, since a `&str` holds no lone surrogate.

## Unicode data

- **The version: Unicode 17.0.0, with test262 at a commit whose generated
  tests state 17.0.0**, because test262 is the conformance oracle and its
  property-escape tests were generated for 17.0.0 on 2026-11-07, while
  Unicode 18.0.0 (2026-09-16) is current. The two move to 18.0.0 together,
  as a scheduled round, when test262 does. ECMA-262 asks for the latest
  version, so every conformance statement names the pinned one.
- **The files** (from the version's `UCD.zip`, 5.4 MB for 18.0.0):
  `PropertyAliases.txt`, `PropertyValueAliases.txt`,
  `extracted/DerivedGeneralCategory.txt`, `Scripts.txt`,
  `ScriptExtensions.txt`, `PropList.txt`, `DerivedCoreProperties.txt`,
  `DerivedNormalizationProps.txt` (one property), `extracted/
  DerivedBinaryProperties.txt` (`Bidi_Mirrored`), `emoji/emoji-data.txt`,
  `CaseFolding.txt`; for the `v` flag later, `emoji-sequences.txt` and
  `emoji-zwj-sequences.txt` from the version's `emoji/` directory.
- **The generator:** `tools/ucd-gen`, a Rust crate with no dependencies, run
  offline, reads the pinned files under `data/ucd/` and writes
  `src/unicode/*.rs`: sorted code-point ranges per property value, the
  alias tables ECMA-262 accepts (General_Category, Script,
  Script_Extensions, the binary properties of its table, every UCD alias
  such as `digit`), and the simple case-folding classes. Its output is
  committed, carries the Unicode License v3 notice and the files' versions
  and checksums, and is reproducible byte for byte, which a test checks when
  the data is present. At generation it checks every code point against the
  parsed files.
- **The size** is measured when generated; the related-fields note
  estimates 15,000 to 20,000 ranges, 120 to 160 KB as `u32` pairs.

## Testing

- **Unit tests** for every module.
- **A reference matcher, in the tests only:** a transcription of ECMA-262's
  pattern semantics (§22.2.2, its backtracking continuations), exponential
  and run on short strings only, backreferences and lookaround atomicity
  included. It is the oracle every rung is compared with, and it tests the
  set-semantics premise (`ARCHITECTURE.md`, "The semantics the engine
  computes") rather than assuming it. Written from the specification's
  text; Warblre is the reference for reading it, not a source of code.
- **test262** (download D1): a Rust extraction tool in `tools/` takes the
  RegExp tests that need no JavaScript host: the `u`-mode early errors, the
  generated property-escape tests, and match assertions reduced to "matches
  or not". A skip list names every test not run, with its reason. Its patterns and strings are also a corpus for
  differential tests.
- **The JSON-Schema-Test-Suite** (D3): `pattern.json`,
  `patternProperties.json`, `optional/ecmascript-regex.json` and
  `optional/non-bmp-regex.json` of each draft, and the `format: regex`
  validity tests as compile-or-refuse checks.
- **Differential testing:** against the reference matcher in process; and
  out of process against V8's engine through Node.js (D4), the oracle that
  Warblre, the PLDI 2024 work and perex used, or, if a JavaScript runtime in
  the build environment is not wanted, against QuickJS's engine, an independent
  ECMAScript implementation, built from source; on test262's harvested
  patterns and on generated ones; optionally against perex in a crate of
  its own (C3). Other dialects (the
  `regex` crate, regex-lite, PCRE) are not oracles; regex-lite is compared
  only to explain the validator's verdict changes at integration.
- **Fuzzing** (C1): a `fuzz/` crate, `libfuzzer-sys` only, no cargo-fuzz, as
  smalti-json runs it. Targets: parse (no panic; every error span inside the
  pattern), compile (no panic; every limit respected), and match (every rung
  agrees with every other and with the reference matcher on short strings;
  the step counter stays within the bound). Patterns are generated from the
  fuzz bytes by an ECMAScript generator of the project's own, since Rust's
  regex generators speak another dialect.
- **Bound tests:** adversarial patterns and strings (counted repetition,
  nested quantifiers, lookaround chains, the tuning set's largest) with the step
  counter checked against `ARCHITECTURE.md`'s bound.
- **Miri** is not needed while there is no `unsafe` (Miri checks `unsafe`
  code); it would apply to an opt-in `unsafe` path, of which none is
  planned.

## Measurement

- **The harness:** `bench/`, a crate of its own (C2), built offline from
  vendored crates with the pinned compiler and no `-C target-cpu=native`,
  timing `is_match` for this engine, the `regex` crate (the yardstick),
  regex-lite (the baseline), and, as columns, fancy-regex (`jsonschema`'s
  default engine, which runs the lookaround patterns itself), perex and
  regress.
- **The workload:** pairs of a pattern and a string from json-schema-check's
  tuning set: each distinct `pattern` against the string values of its
  case's instances, each `patternProperties` pattern against their object
  keys, sampled by a recorded seed, written by a tool from the data on disk
  and never committed (other people's content). A **lookaround set**: the
  census's 44 SchemaStore lookahead patterns with strings from the test
  instances of those of their schemas that have them; none of these schemas
  is in the validator's sets, which exclude refused patterns.
- **Cells:** one distinct pattern x one core (Zen 3, A73, A53); its value is
  the median time per `is_match` over its strings; `r` is this engine's time
  over `regex`'s. The score, noise, floor and layouts are smalti-json's
  (`AGENTS.md`, "How a change is judged"): the sum of `log(r)` before
  minus after, a cell's A/A spread as its noise, no cell more than 5% worse
  beyond noise without approval, two layouts at least (three for a claimed
  win), the next compiler for a loop change.
- **The weighting is per source schema** (Decisions, 2026-11-08): in the
  score, the guard and the tables, each source schema's cells are averaged
  first, then every schema counts once; the per-pattern figure is reported
  beside it, unscored. The floor stays per cell.
- **Held out:** the patterns of json-schema-check's held-out set, with its
  instances' strings: measured, never tuned on, never profiled, guarded at
  about 3%, per source schema. Using the validator's split keeps one
  held-out set across both projects.
- **Compile time** per pattern is reported beside the cells, unscored, as
  the validator reports compilation, with the limits that bound it.
- **The machines:** Zen 3, and the Odroid N2's Cortex-A73 and Cortex-A53.
  A timed run takes the machine's lock, so that no two runs on it overlap.

## Integration with json-schema-check

- In json-schema-check, under its rules: `src/ecma.rs`
  wraps this engine's `Regex`, its literal shapes move here (or stay, by
  measurement), and the regex-lite dependency goes. Its suite, golden output
  and sets decide correctness; its score, floor and held-out guard decide
  the merge; the new dependency (a path dependency until publication) is its
  maintainer's approval.
- **Verdict changes it must weigh:** patterns accepted today that strict
  `u` refuses (none in SchemaStore or the tuning set, by the census); the
  skipped `\p{...}` cases (20, 14 and 14 by draft) passing after stage E5;
  lookahead patterns accepted after stage E6, which lets the 28 SchemaStore
  schemas its pool excludes qualify, if it regrows its sets.
- **First milestone for it:** after stage E2, the engine accepts every
  pattern the validator accepts today (but the Annex B forms) with the same
  verdicts on the suite and the sets.

## Stages

### E0 -- setup, census, literature review, plan (done 2026-11-07)

### E1 -- the parser and the IR (done 2026-11-08)

- The `u`-mode grammar of ECMA-262 2026 with every early error of
  §22.2.1.1, Annex-B-only forms refused with an error that says so,
  modifiers and duplicate named groups; an iterative parser into an arena
  AST; interval sets of scalar values; the IR in post-order with every
  capture group, the expanded size E and the lookaround count k, each limit
  refusing as soon as a running count passes it (`src/parse.rs`,
  `src/ir.rs`, `src/set.rs`, `src/error.rs`, `src/options.rs`).
- Public API: `Regex::new`, `Regex::with_options`, `Options` (flags `i`,
  `m`, `s` and the limits, `max_set_ranges` among them), `Error`,
  `ErrorKind`, `AnnexB`, `NotYet`. Refused as not yet: `\p{...}` that needs
  the tables, `i`, non-ASCII group names (stage E5).
- **Tests:** 52 unit tests (a randomised parse-and-lower test checking the
  IR's invariants among them); test262 at `e4fbf57`, every case decidable
  without a JavaScript host, the counts pinned so that a regression in the
  extractor fails the test: negative literals 126 of 126, must-compile 227
  of 227, `assert.throws` 138 of 138, and the ES2025 syntax files whose
  verdict does not depend on `u` re-run with `u` added (80, 172 and 73),
  816 of 816 in all, none skip-listed; 3,704 refused as not yet (property
  escapes 3,575, `i` 80, non-ASCII group names 49); the files the extractor
  cannot decide counted by reason (not `u` mode 1,299, `v` mode 197, others
  187). The JSON-Schema-Test-Suite: every pattern compiles but those
  needing `\p{...}` (4, 6 and 4 by draft), and its `format: regex` cases
  decide 12 valid and 12 invalid per draft.
- **Review:** a fresh-context review against the specification's text
  found two quadratic paths on crafted patterns (`\k<name>` over many
  same-name groups; the duplicate-name check), sets that E did not bound,
  limits checked after the work they bound, a wrong Annex B note on `\k`,
  early errors left as not yet, harness counting gaps, and tests that held
  decoded characters where they meant escapes; every one fixed, with a test
  each. The grammar and early errors otherwise held against every
  production of §22.2.1 in `u` mode.

### E2 -- the regular core

- **E2a (done 2026-11-08):**
  - **The reference matcher** (`src/reference.rs`, built only for tests
    and under `--cfg es_regex_reference`): §22.2.2 transcribed step by step
    from the 2026 text, the spec's steps as comments, every feature the
    parser accepts (lookarounds and backreferences included), with its own
    transcription of CompileToCharSet, independent of `src/set.rs`, so that
    a set bug cannot be shared by engine and oracle. Recursive, with a step
    budget and a depth limit, on a large-stack thread: test-only.
  - **L3** (`src/nfa.rs`, `src/pikevm.rs`): a Thompson NFA of at most
    2·E instructions, built iteratively and checked by a validator after
    construction, simulated with two sparse sets, scratch per call;
    at most L·(2n+1) ≤ 4·(E+1)·(n+1) steps on a string of n code points.
    `Regex::is_match` runs it; `Regex` stays immutable.
  - **Tests:** 79 unit tests. The engine's sets for `\d \D \s \S \w \W .
    [^]` and three classes equal the reference's own over every Unicode
    scalar value. L3 against the reference on 32,000 generated cases
    (4,000 patterns), all decided, none disagreeing, the step and size
    bounds checked on each. Against V8 (Node.js 22.19.0, out of process):
    2,000 generated patterns of every feature, the syntax verdicts agreeing
    on all, L3 on 7,673 match verdicts and the reference on 11,357; and
    test262's 4,141 distinct patterns, syntax agreeing on every one
    compared (557; the rest need stage E5's data), L3 on 656 match verdicts
    and the reference on 772. One listed disagreement: on
    `"1\u{10400}b"` with `\B` under `m`, V8 12.4 tries a start position
    between the halves of a surrogate pair, which the specification never
    visits under `u`; both matchers follow the specification. The
    JSON-Schema-Test-Suite's `pattern` verdicts: 60 string cases and 6
    non-string cases a draft agree, 7, 10 and 7 set apart (`\p`). Step
    bound: 15 adversarial cases up to n = 3,000 and E = 100,000, the worst
    at 0.936 of the bound.
  - **Where the differential suites live:** in `src/` as unit tests, since
    an integration test cannot see the test-only reference matcher;
    `tests/common/` is shared with the integration tests.
- **E2b, first half (done 2026-11-08):**
  - **The analysis and L0** (`src/analysis.rs`, `src/literal.rs`):
    anchoring by one pass over the IR (sound: it never claims an anchor
    that is not there), and the shapes json-schema-check decides today and
    more: exact, prefix, suffix and contains literals; a set of literals;
    a fixed run of sets; one set repeated `{min,max}`; the gap `a.*b`; each
    under every anchoring. Under `m` the anchors are line assertions and
    the pattern goes to the automata.
  - **L1** (`src/dfa.rs`; `ARCHITECTURE.md`, "L1", "As built"): the DFA
    under its budget, with a validator of its invariants and Valmari and
    Lehtinen's minimisation, at most n + 1 table steps a match. New
    `Options` fields: `max_dfa_states`, `max_dfa_bytes`. Dispatch: L0 if a
    shape applies, else L1 if built, else L3.
  - **Tests:** 107 unit tests. The rungs against each other and the
    reference matcher: 4,000 generated patterns (32,000 cases, all decided)
    and 3,000 shaped ones (24,000 cases), with 28,000 longer cases against
    L3, no disagreement; minimisation against a naive Moore refinement on
    1,500 DFAs; against V8, L1 on 7,673 generated and 656 test262 verdicts
    and L0 on 3,696 and 636, the one listed disagreement as before; the
    step bound on every case and on 13 adversarial ones; the budget's
    fallbacks.
  - **On the tuning set** (741 distinct patterns; the held-out set never
    read): L0 124, L1 616, L3 1 (the 46,277-character case-insensitive
    alternation, over the budget), refused 0. L1's states after
    minimisation: 26 at the median, 61 at the 90th percentile, 323 at
    most; table bytes 916, 2,765 and 14,374. The default budget fits every
    pattern but one; E3 sets it by measurement.
  - **Not yet:** case-insensitive literal sets in L0, SWAR, quick rejects,
    the shift-based layout, premultiplied state ids (E3 measures them).
- **E2b, second half (done 2026-11-08):**
  - **Fuzzing** (`fuzz/`, `tools/fuzz.sh`, `fuzz/README.md`): a crate of
    its own on the vendored libfuzzer-sys tree (C1), no cargo-fuzz, the
    flags cargo-fuzz would set copied as smalti-json copies them, built
    with `--cfg es_regex_reference --cfg es_regex_fuzzing` (a doc-hidden
    `Rungs` API that gives every rung and its step count, in no default
    build). Targets: `parse` (no panic; spans on character boundaries; the
    flags and tighter limits change no verdict; every rung agrees with L3
    within the bounds), `differential` (a structure-aware generator of the
    project's own; L0, L1, L3 and the reference matcher agree; lookarounds
    and backreferences on the reference alone), `bound` (L3 within
    4·(E+1)·(n+1) steps, L1 within n + 1, the NFA within 2·E
    instructions, every DFA validated and within its budget, the budget
    driven down to 2 states). A seed corpus from the test suites' patterns.
    Smoke runs only, 60 seconds a target on one core while the machine was
    in use: 60,357, 91,731 and 65,610 executions, coverage still growing,
    no crash. Longer campaigns wait for a free machine.
  - **The V8 suite's thresholds** (from the reference matcher's review):
    per origin at least 99% of the reference's cases decided, each verdict
    above 30% of them, at least 10,000 decided generated cases and 700 from
    test262; `Reference::new` refusals counted by kind, only the not-yet
    kinds allowed; with `ES_REGEX_REQUIRE_NODE=1` a missing `node` fails.
- The milestone above: every pattern the validator accepts today, but the
  Annex B forms, matched with the same verdicts. L3 matches every such
  pattern; agreement with the validator's current verdicts is checked at
  integration (E4), and L0 and L1 make it fast.

### E3 -- the first measurement

- The harness (C2), the workload, the first table on Zen 3 and the N2, the
  A/A spreads; then the L1 budget, the class layout and the bytes-against-
  characters question decided by measurement.

### E4 -- integration (in json-schema-check)

**Status (2026-11-11): built and judged in json-schema-check, under its
rules** (its `METRICS.md`, round 16, and `PLAN.md`, stage 8; this
project's `METRICS.md`, the note of 2026-11-11), and merged into its
master on 2026-11-11 by the maintainer's decision, over seventeen tuning
cells that are losses by that project's rule and are not the change's
work.

- **What the validator does:** its `ecma::Pattern` compiles every pattern
  with `Regex::with_options` and matches with `Regex::is_match`; the
  translation into regex-lite's syntax and the regex-lite dependency are
  gone. es-regex is a path dependency there, built at `a41f8e0`, and is
  not changed by the integration: nothing it needed was missing from the
  public API.
- **The validator's shapes stay**, by measurement ("their literal shapes
  move here (or stay, by measurement)", above): with the engine alone
  the validator loses on its `pattern` keyword case, whose pattern L0's
  fixed run decides 2.8 ns a validation slower than the validator's own
  shape. A pattern of one of its shapes is compiled here, which decides
  that it is accepted, and matched there.
- **The DFA budget is set by the validator**, through `Options`: the
  default for a pattern of up to 2,048 bytes, and a state and 128 bytes
  of tables for each byte of a longer one. The tuning set's one pattern
  over the default budget then gets a DFA (2,431 states, 173 KB) in
  place of L3, and no tuning pattern is left on L3.
- **Verdicts** (the verdict changes "Integration" asked the validator to
  weigh): the suite's 20, 14 and 14 `\p{...}` cases pass; no verdict on
  the validator's sets changes; no pattern of the suite, the sets or
  SchemaStore's 1,271 is newly refused, for Annex B or for a limit; the
  44 lookahead patterns and the one `\p` pattern of SchemaStore that the
  translation refused compile. Strict `u` mode is the validator's
  decision (its Decision 2026-11-11): Annex B's forms are refused there
  too. The first milestone's condition (the same verdicts on the suite
  and the sets) holds.
- **The score** is json-schema-check's: +164.9 to +177.8 on Zen 3,
  +160.9 and +169.9 on the A73 and +181.0 and +178.8 on the A53 on its
  full sets, positive under the next compiler on each; its own validate
  time 0.87 to 0.88 of what it was on the verdict and 0.89 to 0.90 with
  every error.
- **What it leaves for this project** (the note of 2026-11-11): L0
  against the validator's shapes; whether the default DFA budget should
  follow the pattern's length; compile time, 8 times regex-lite's on the
  tuning set's patterns; two V8 12.4 faults in the scope of a modifier
  that the record did not have.
- **Compile time is accepted, and to be reduced** (the maintainer,
  2026-11-11, in json-schema-check's `PLAN.md`): a schema's patterns
  are prepared once and no validated document pays for it, so setup
  traded for match speed is the right trade; reducing compile time,
  DFA construction for long patterns above all, where that costs no
  match speed, is work to come here.

### E5 -- Unicode properties and case folding (done 2026-11-08)

- **The generator and the tables** (`tools/ucd-gen`, no dependencies, with
  a `--check` mode; `src/unicode/`): from the pinned Unicode 17.0.0 files,
  each checked by its own sha256 against `tools/fetch_ucd.sh`'s pins, it
  writes `src/unicode/tables.rs`, reproducible byte for byte, with the
  Unicode License v3 text and every source file's name, version, date and
  sha256: every General_Category value and alias (30 leaves, 8 groups),
  all 176 Script values for Script and Script_Extensions, the 53 binary
  properties of the specification's table with exactly its aliases,
  ID_Start and ID_Continue, and simple case folding (CaseFolding.txt's C
  and S entries) with its inverse. **Encoding:** each property one byte
  string of (gap, length - 1) pairs as LEB128 numbers, decoded into
  intervals when a pattern names the property (nothing is looked up at
  match time, so no two-stage table is needed); groups are unions of
  leaves; Script_Extensions is Script less the listed code points plus
  those listed with it; folding is two binary-searched tables of packed
  `u32`s (1,512 entries each, 12,508 bytes). **Sizes:** 19,030 ranges in
  41,067 bytes of property data; `tables.rs` 234,325 bytes of source; a
  release `.rlib` grows by 520,672 bytes, a stripped release binary that
  compiles and matches patterns by 113,312 bytes. **Checks at
  generation:** every table against the parsed files at every code point
  0..=0x10FFFF through the engine's own decoder; the leaves partition the
  code points and each group is the union of its leaves; Script_Extensions
  at every code point; folding and its inverse at every code point, and
  its idempotence; the hard-coded Zs set behind `\s`. An engine test
  regenerates the tables and fails if the committed file differs.
- **`\p{...}`, `\P{...}`** resolved at parse time, with the early errors
  for unknown names and values; **`i`** and `(?i:...)`: every set closed
  under case folding at lowering, a negated set complemented after the
  closure, `\w` and `\b` under `i` with U+017F and U+212A (a new neighbour
  kind in L1); the reference matcher transcribes Canonicalize and builds
  its property sets from the raw tables, independent of the engine's
  closure; **group names** checked against ID_Start and ID_Continue. The
  not-yet kinds for properties, `i` and group names are gone.
- **Tests:** 117 unit tests. test262's 448 property-escape files, every
  listed set equal to the engine's at every code point (3,491 calls,
  158,840 sampled match verdicts; the 21 `v`-mode files skipped by rule);
  the syntax harness 4,520 of 4,520 decided, none not yet; the
  JSON-Schema-Test-Suite's patterns all compile and its `pattern` verdicts
  agree (67, 70 and 67 strings by draft); a differential seed of 4,000
  patterns with `\p`, `i` and `(?i:` (32,000 cases, none disagreeing);
  against V8 (Node.js 22.19.0, V8 12.4 with ICU 77.1, Unicode 16.0), every
  rung and the reference agree, with the differences that Unicode 17
  explains listed (the four new scripts; U+0951's Script_Extensions; two
  Extended_Pictographic changes) and V8's refusal of
  `Script=Katakana_Or_Hiragana`, which PropertyValueAliases.txt lists and
  the specification therefore accepts (an empty set). The tuning set's
  plan is unchanged (L0 124, L1 616, L3 1).
- **Licence:** `(MIT OR Apache-2.0) AND Unicode-3.0`, `LICENSE-UNICODE`.
- **Review** (fresh context, against the specification and the UCD files):
  no wrong verdict in the engine or the reference matcher. Fixed after it:
  the compile work of building sets, which no limit counted (closing a
  wide set under `i` walked the whole folding table each time, so a 100
  KB `(?i:...)` pattern took seconds; a property decoded again for every
  occurrence), now memoised per pattern (a property's set, a closure, a
  class; identical sets share one slot) and counted, with every set node's
  intervals, as one running total under `max_set_ranges` (the 100 KB
  pattern lowers in 21 ms); the backreference node now carries whether `i`
  is in force there; case folding gained an independent check, a V8 sweep
  over every member of every simple-folding class (6,030 of 6,086
  agreeing, the 56 others all explained by Unicode 17 against V8's 16,
  listed); `ES_REGEX_REQUIRE_DATA=1` makes a missing `data/` fail the
  data-dependent tests; the V8 comparison's excuse for code points V8
  calls unassigned is narrowed and its 10 cases counted; the missing tests
  added (`(?i:[^\P{Lu}])`, group names with escaped astral starts and
  ZWJ, U+2E2F refused as a name start). 122 unit tests.
- **Fuzzing:** a first campaign on E5's tree before those fixes, about 42
  minutes, 16 workers a target: about 1.2 to 1.4 million executions a
  target, no crash. Its rate, about 65 to 100 executions a second a worker,
  is set by a thread spawned per input for the reference matcher.
- Under `i`, a negated set is complemented after its closure under case
  folding, not before (§22.2.2.7.1 compares Canonicalize of both sides);
  the test that pins it: `[^k]` under `i` refuses `K` and U+212A. The
  generator checks E1's hard-coded Zs set behind `\s` against
  `DerivedGeneralCategory.txt`. The "not yet" error kinds for properties,
  `i` and non-ASCII group names go when they are implemented, a change of
  public API that costs nothing while the crate is unpublished.

### E6 -- lookaround (done 2026-11-08)

- **Built** (`src/look.rs`; `ARCHITECTURE.md`, "Lookarounds"): one pass
  per distinct lookaround node, innermost first, each filling a row of
  truth values at every boundary (lookbehind left to right on `Σ*·B`,
  lookahead right to left on `Σ*·rev(L)`, assertions decided at absolute
  positions in both directions); the main pass reads the rows. Passes and
  main pass on L1 where they fit (a pass a Mealy machine; the main pass
  reading up to 6 lookaround bits in its input symbol), else on L3. Rows on
  the stack while k·(⌊n/64⌋ + 1) ≤ 64 words. The boundary-0 shortcut for a
  leading `^(?!...)` or `(?!...)^`. Not built: the intersection of leading
  lookaheads inside L1. Lookaround patterns are no longer refused.
- **The bound:** at most 4·(k+1)·(E+1)·(n+1) steps, (k+1)·(n+1) table
  steps all on L1; measured worst ratios 0.464 on generated patterns, 0.243
  on 12 adversarial ones (64 lookarounds, 30 levels of nesting, n up to
  3,000), 0.194 on SchemaStore's.
- **Tests:** 139 unit tests. Two differential suites (4,000 patterns each,
  about a quarter with lookarounds), every rung against the reference
  matcher, every L1 row compared with L3's at every boundary; the shortcut
  taken in 878 and 910 patterns (a floor); a lookaround deciding the
  verdict (its row set true changes it) in 19.7% and 17.8% of the decided
  cases (floor 15%). Against V8 (Node.js 22.19.0): generated lookaround
  patterns, test262's lookaround literals (`lookBehind/` among them), and
  1,000 patterns on subjects of 60 to 140 code points (a third under `i`),
  all agreeing but listed cases of V8 starting a match between a surrogate
  pair's halves. **SchemaStore's 44 lookahead patterns** (an ignored test,
  reading SchemaStore from the validator's checkout, never its held-out
  set): all compile, all 136 passes on L1 and 39 main passes on L1;
  10,385 verdicts on instance, generated and NFA-guided strings agree with the reference matcher and
  V8, a lookaround deciding 675 of them, with floors so that the test
  cannot pass vacuously. 64 nested lookarounds of alternating direction
  checked at the row form's edge (62 to 200 code points).
- **Review** (fresh context, against the specification): no wrong verdict;
  the semantics, the L1 bits, the shortcut's conditions, the bound and the
  rows judged sound. Fixed after it: memory amplification (each lookaround
  automaton copied every set; the reviewer's 7 KB pattern compiled to 504
  MB, now 8.2 MB, with each automaton holding only its own sets and a test
  bounding the compiled size), budget starvation (the main pass now built
  first, each automaton at its fair share), the alphabet work now shared
  (2^23 for a pattern's automata), the documentation of when `is_match`
  allocates, and the tests above (shortcut and deciding counts, the plan's
  own rows compared, SchemaStore floors, per-rung checks on long subjects).
- **Fuzzing throughput, a corrected premise:** the per-input thread for
  the reference matcher was not what limited the `differential` target
  (removing it changed nothing: 55 executions a second either way); pattern
  compilation was, with the DFA built twice per input in the fuzzing API.
  Reusing the pattern's own DFA took steady fuzzing from about 55 to about
  290 executions a second a worker.
- **Not done here:** the lookaround set's timing against fancy-regex (stage
  E3).

### E7 -- the rest of ECMA-262 in `u` mode (done 2026-11-08)

- **Built** (`src/backref.rs`; `ARCHITECTURE.md`, "Backreferences", "As
  built"): backreferences `\n` and `\k<name>` (over duplicate names too) in
  the class as the maintainer widened it on 2026-11-08 (Decisions): a
  backreference that can read no group (the lowest node holding it and
  the group is not a concatenation matching the group first: a forward
  reference, one inside its own group, one from another alternative)
  matches the empty string wherever it is; one that can read a group is
  inside no lookaround, reading groups inside no lookaround and no
  quantifier but `?`, `{0,1}`, `{0}` and `{1}`, whose language is finite
  and small. A pattern of the class is rewritten into its **finite-memory
  product**, a regular IR in which each group's value is spelled out
  where a backreference can read it, `(x)?` as `(?:(x)|)`, each code
  point's case closure where `i` is in force at the backreference; every
  rung, the lookaround passes and the boundary-0 shortcut then match the
  product unchanged (lookaround copies share their pass). Named groups
  and `\k` were parsed and lowered since E1. L2 is not built: nothing has
  measured a need for it (Decisions).
- **Refusals and limits** (public API, approved by the maintainer,
  Decisions): a backreference outside the class is refused as
  `ErrorKind::Backreference` with the condition it fails
  (`InLookaround`, `GroupInLookaround`, `GroupInQuantifier`,
  `GroupNotFinite`), the span its own, after the whole pattern has been
  found valid and the relation of backreferences to groups computed
  (charged as work), before any other limit of the product; three new
  limits, each with its error and refused as soon as its running count
  passes it:
  `max_backref_values` (1,024; a group's strings, an upper bound counted
  before anything is built, `TooManyBackrefValues`), `max_backref_work`
  (4,194,304; relating backreferences to groups and enumerating paths and
  strings, `BackrefWorkTooLarge`) and `max_backref_product` (100,000; the
  nodes built and the product's expanded size E', `BackrefProductTooLarge`).
- **The bound:** at most 4·(k + 1)·(E' + 1)·(n + 1) steps for the product's
  expanded size E' ≤ min(`max_backref_product`, `max_expanded_size`) and
  the pattern's k lookarounds; (k + 1)·(n + 1) table steps when all runs
  on L1. Measured worst ratios: 0.391 on 10 adversarial patterns of the
  class (eight values read in a loop, 676 values, five groups alive
  together, duplicate names, lookarounds beside them, `i`, n up to
  3,000), 0.347 and 0.306 on the two differential suites.
- **Tests:** 157 unit tests (3 more ignored, one of them a probe the
  memory test runs). The hard cases of `ARCHITECTURE.md` refused
  with their conditions while the reference matcher decides them (and so
  shows why the set semantics would be wrong), `(?<=\1(a))b` among them
  (in a lookbehind `\1` written first reads `(a)`); 47 hand-written
  patterns of the class against the reference on every string over their
  alphabets up to 2 to 6 code points (4,516 cases), the widening's among
  them (forward references to quantified or infinite groups, references
  inside their own group in a loop or from another alternative in one,
  references in lookarounds that read nothing, `(?<=(a)\1)b`,
  `^(['"])?[a-c]*\1$`, `(x)?`, `(x){0,1}`, `(x){1}`, `(x){0}`, nested
  optional groups), and its near misses refused (`(a){0,2}\1`,
  `(?:(a)?)*\1`, `(a)+\1`); the second review's cases (below); the
  limits each refused at the least value that compiles less one; patterns
  whose product would be huge refused in about 50 to 110 ms; 25,000
  groups alive across two groups of 300 values each refused by the work
  limit in under 0.1 s at a 17 to 18 MB peak resident set (a child
  process, its `/proc` figure; a ceiling of 512 MB and 30 s); 64 chains of
  999 nested groups (128 KB) in 13 ms and 33,000 groups of one name read
  by `\k` (330 KB) in 0.29 s (a ceiling of 5 s each); a prefix before a
  carried group built once (the product's size equal whichever side a
  fixed run lies); the largest folding class (4) checked against the
  tables. Two differential suites of 4,000 generated patterns each
  (`gen::backref_class`, optional groups included; one in eight a near
  miss): 3,511 and 3,475 compiled, every near miss refused for the
  condition it breaks (about 100 to 150 of each kind a suite), 28,088
  and 27,800 cases decided by the reference, none disagreeing with any
  rung, the product's IR invariants checked on each; a value carried in
  2,387 and 2,358 of the products, whose E' is at most 128 and 265 times
  the pattern's E; a backreference decides the verdict (writing each as
  `(?:)` changes it) in 8.9% and 9.0% of the decided cases (floor 1/14),
  and in more than 100 cases for each of alternatives, duplicate names,
  `i` on one side only, references in quantifiers, nested groups,
  lookarounds and optional groups (floors); 0 and 1 patterns refused by a
  limit (a ceiling of 2%). Against V8 (Node.js 22.19.0): 1,500 generated
  patterns of the class over each alphabet (`backref`, `backref-i`),
  1,326 and 1,320 compiled with 7,956 and 7,920 match verdicts agreeing,
  174 and 180 near misses refused and found valid by V8 too; test262's
  84 distinct backreference literals with their files' strings
  (`test262-backref`), 416 verdicts agreeing, 31 refused (valid, outside
  the class) and 8 by a limit; the general generated origins' 176 and 101
  compiled patterns with backreferences agreeing too; no listed
  disagreement. Two V8 12.4 faults were met and investigated on the way,
  the reference matcher agreeing with every rung each time; the
  generator's later changes no longer reach them, so they are not in
  `tests/node/disagreements.txt`: V8 applies the outer `i` inside `(?-i:`
  to an alternation there, without backreferences too
  (`/^((K|)(?-i:((?<!K)|b))[a-c]|)(?:(S)|[a-c])$/iu` on "kaſ" false, the
  specification true), and its verdict on
  `/^(?:K(?i:\1))+(?-i:((?<!k)))[KA]\u212A*\1+$/iu` on "KK" depends on
  the regular expressions run before it in the process (true alone,
  false after the 31,756 queries before it in one run, found by bisection
  over the run's queries, which `ES_REGEX_DUMP_QUERIES` keeps).
- **Review** (fresh context, against the specification): no wrong
  verdict, on 35 hand-written patterns and 6,000 random ones of the
  class; the readable relation, the projection, case handling, the
  lookaround copies and the bound judged sound. Fixed after it, each with
  a test: compile memory and time were unbounded (a context of every
  carried group copied per value and per alternative, keyed whole; a
  pattern of 25,000 groups took gigabytes), now interned and every
  context built or projected charged as work; a prefix copied once per
  context, now shared (`^x{1000}(a|...|j)\1$`: E' 10,053, now equal to
  that of the run-after form); a class refusal that a work limit could
  pre-empt, now checked uncharged once per group and name run before
  any limit;
  groups refused as infinite through a backreference that reads nothing
  (`(?:(a)|((?:\1)*))\2`), now with each backreference reading only its
  readable groups; a quadratic enumeration of a fixed run
  (`(a{2900})\1` refused), now extended in place; the product's set
  copies not counted against `max_set_ranges`, now counted; the fuzz
  target accepting a class refusal of a pattern its generator wrote in
  the class, now failing; and the match harness reading a call that was
  only part of an assertion's argument.
- **Second review** (fresh context, after the widening): no wrong verdict
  in about 18.5 million cases against the reference matcher, with about
  300,000 random patterns, groups and backreferences inside all four
  lookarounds among them; the direction rule, `?` as `(?:(x)|)`,
  duplicate names, Canonicalize, the contexts, the prefixes and the bound
  judged sound. Fixed after it, each with a test: groups inside a
  negative lookaround or under `{0}` were refused though no backreference
  outside can read them (now unreadable: `^(?!(a))b\1$`,
  `^(?<!(a))b\1$`, `(?:(?:(a)){0})*\1b`); the copy of input nodes and
  `\k`'s scan of a name's groups were uncharged (now 1 a node visited,
  and the context probed from its shorter side, charged; ceilings of 5 s
  on 64 chains of 999 nested groups and on 33,000 groups of one name);
  E' was not capped by `max_expanded_size` (now by the smaller of the
  two); an automaton's failure to build was reported as
  `ExpandedSizeTooLarge` over the whole pattern (now `AutomatonTooLarge`
  or `Internal`); groups read only under `i` were counted by strings (now
  by case classes: `^([a-z]{2})\1$` under `i`, 676 values, refused
  before at 2,916; tests with K and U+212A, ß and U+1E9E, Θ's class); the
  order of the class's passes was not stated. Added: groups under `{0}`
  with lookarounds, a lookahead inside a lookbehind (`(?<=(?=\1(a))a)b`
  accepted, `(?<=(?=(a)\1)a)b` refused), products of no strings
  (`([])\1`), and the fuzzer's class mode writing capturing groups in
  negative lookaheads and forward references in every lookaround.
- **Re-review of the fixes** (fresh context): no wrong verdict in about
  762,000 hand-made and 164 million random cases, a case-folding mode
  among them. Fixed after it, each with a test: the case-class count ran
  before the finiteness check and charged work for sets that add no
  strings (a lookaround's body, a `{0}`'s), so a pattern read under `i`
  was refused as `BackrefWorkTooLarge` where its plain `\1` form compiled
  or was refused as `GroupNotFinite`; it now runs after finiteness, and
  only on sets that add strings. The values option's doc states the
  case-class count; a ceiling test puts the nested chains behind a group
  of 1,024 values.
- **test262, every test in scope:** the syntax harness decides 4,514 of
  its 4,520 cases (all passing; 6 now refused by `max_backref_values`,
  groups of `.` read by a backreference; 17 backreferences outside the
  class counted as valid). The match assertions, which no harness ran
  before, run in `tests/test262_match.rs`: every `test`, `exec`, `match`
  and `search` call on a literal or a name bound once to one, with a
  string subject, inside an assertion that states "matches or not": 212
  cases in `u` mode and 557 from tests without `u` whose verdict cannot
  depend on it (ASCII pattern without `\p`, `\P` or `\u`, valid under `u`,
  ASCII subject; Decisions), 769 decided, all passing, 58 of them with a
  backreference; 40 refused as outside the class, 8 by a limit. Out, by
  reason: 1,803 files with no such call (the RegExp object, its methods,
  flags and syntax), 323 calls whose result is used beyond "matches or
  not", 212 on receivers that are no literal and no single binding, 101
  with a subject that is no string literal, 71 with `g` or `y`
  (`lastIndex`), 94 not `u` and not decidable with `u` added, 21 with a
  lone surrogate in the subject; besides the syntax harness's skips (not
  `u` mode 1,299, `v` mode 197, others 187). `tests/test262/
  match_skips.txt` is empty.
- **Fuzzing:** the generator writes the class (for `bound` always, for
  `differential` one input in two with backreferences on; capturing
  groups under `?`, `{0,1}`, `{1}` and `{0}` since the widening), the
  targets check every rung of the product, and `differential` fails if
  the engine refuses a pattern the generator wrote in the class for any
  reason but a limit. Smoke runs on one core while the machine was in
  use, no crash: at 60 seconds each target spent its time replaying its
  corpus (`parse` 9,990 inputs in 169 s, `differential` 14,447 in 130 s,
  `bound` 11,227 in 94 s), so `differential` and `bound` ran again for
  240 seconds, past the replay (45,645 and 45,373 executions). Then two
  campaigns, 8 workers a target, each target in a lock hold of its own:
  on the review's fixes, 20 minutes a target (`parse`, `differential`,
  `bound`: at least 733,572, 674,546 and 689,624 executions, by the 5 of
  8 jobs a target that printed their final statistics; 3,350, 4,365 and
  4,701 new corpus units); on the widening, 10 minutes a target (at least
  141,995, 222,735 and 185,727 executions, 174, 494 and 388 new units).
  No crash in either. On the final tree, after the second review, while
  the machine was in use: 2 workers for 5 minutes a target, which spent
  the time replaying each target's whole corpus, the campaigns' finds
  included (15,468, 22,765 and 19,596 inputs), without a crash; longer
  campaigns on it wait for a free machine.

### E8 -- opt-ins for other callers (later, if wanted)

- The `v` flag; the budgeted backreference path; a `find` API with captures.

### S -- SIMD sections (opt-in, after E3, under the gate)

- `std::simd` behind a `--cfg`, never the default build, tried in the order
  `ARCHITECTURE.md` ("SIMD") gives: a prefilter for unanchored patterns on
  long strings, class bitmasks with the bitstream lead, several patterns at
  once, an ASCII check. Only once E3's tables show where the time goes,
  scalar rounds have stopped paying, and a fresh-context review finds no
  scalar idea left; each section kept only for a measured gain on the cores
  where it wins.

### Proof track (from E2 on)

- P1: the matching loops (L0 to L3, the lookaround passes) panic- and
  overflow-free and terminating, in Verus, in place, behind a cfg that only
  the verifier sets, as smalti-json does; the automaton validator's
  postcondition as their precondition.
  Done (2026-11-14; `METRICS.md`, P1): 89 items, 16 controls caught,
  `Dfa::check` proven to establish the L1 loops' precondition, the trust
  list in `docs/VERIFICATION.md`.
- P2: the step bound, with a ghost counter.
  Done (2026-11-14; `METRICS.md`, P2): L3 within 4·(E + 1)·(n + 1) a
  rung, L1 within n + 1, `Nfa::check` within 2·E; 106 items, 25 controls
  caught in all. The sum over k + 1 rungs is by reading: this Verus cannot
  pass a ghost argument through the lookaround driver's closures.
- P3: the parser panic-free and terminating.
  Done (2026-11-30; `METRICS.md`, P3): `parse` returns on every pattern
  and every `Options` without a panic or an overflow, and its tree has
  every child before its parent (`Ast::wf`); 200 items, 18 controls
  caught, 43 in all. The property-name lookups and the ID_Start and
  ID_Continue tables are taken by their contracts (they read generated
  statics). Fuzzed: the `parse` target for an hour on 8 workers, without
  a failure (`METRICS.md`, P3, "After the round").
- P3b: the rest of construction panic-free and terminating, in place as
  P3, a module at a time against contracts between the modules fixed
  first: lowering, the backreference product, the NFA's construction, the
  DFA's construction and minimisation, the analysis and the plan, and the
  set operations and the Unicode decoding.
  Done (2026-12-01; `METRICS.md`, P3b): `Regex::new` and
  `Regex::with_options` return on every pattern and every `Options`
  without a panic or an overflow, and every `Regex` they return has
  `Regex::wf`: the boundary P1 read from the code is proven, up to the
  items taken by contract. Lowering ensures, from `Ast::wf`, the IR's
  shape (`Ir::wf`, children before parents), the limits it checks
  (`Ir::within`: E, the lookarounds, the sets within `max_set_ranges`)
  and its references (`Ir::refs_within`); the product, the shape of its
  output and E' within `max_backref_product`; the NFAs, `Nfa::check`'s
  2·E as a postcondition; every DFA, its validator's `Dfa::wf` and the
  budgets of states, bytes and classes; every set, the set invariant
  (`CodePointSet::wf`). 593 items, 97 controls caught, 140 in all
  (`tools/verus.sh proof`, every copy rejected). Taken by contract: the
  backreference class check (`classify`, the product's first part), a
  map's owning iterator (`into_entries`, `next_entry`), and the generated
  tables' readers; P3's `id_sets` is now proven. Every code change is one
  the verifier needed, none changing a verdict, an error or its span; the
  matching code compiles as before, except `Regex::is_match` under the
  default profile, out of which codegen partitioning moved L0
  (`METRICS.md`, P3b). Fuzzed before the merge (Decisions, 2026-12-02):
  `parse`, `differential` and `bound` an hour each on 16 workers, about
  10 million inputs in all, with no failure of the engine; `parse`'s own
  check of the flags `m` and `s` was corrected on the way and `parse` run
  again (`METRICS.md`, P3b). Merged into master on 2026-12-02.
  The class check (`classify`, with `languages` and `Ir::groups`) is
  proven in a round of its own (2026-12-02; `METRICS.md`, "P3b, the class
  check"; its index with no common node guarded before it, Decisions,
  2026-12-02): it returns without a panic or an overflow, and its
  contract, on which the product rests, is now a postcondition of its
  body. What it reads beyond the IR's shape, lowering now ensures
  (`Ir::ordered`: every interval written low end first, every
  repetition's minimum at most its maximum, the group count at most
  `isize::MAX`), from the parser (`Ast::ordered`) and the sets, whose
  invariant is the type's. 603 items, 120 P3b controls caught, 163 in
  all. Fuzzed as P3b was: `parse`, `differential` and `bound` an hour
  each on 16 workers, about 7.4 million inputs in all, with no failure.
  Merged into master on 2026-12-03.
  Left open: facts construction keeps that the proof does not state
  (every set within `ranges`, the IR one tree, the groups' indices within
  `group_count` and the named runs within the names, a lookaround body's
  size within E, the bytes of all a pattern's DFAs within
  `max_dfa_bytes`, `max_backref_values`); the allocations no limit bounds
  (`METRICS.md`, P3b, "Limits"), `cartesian`'s capacity the largest; the
  set operations' meaning; and `sparse_set` (P1) and `parser` (P3) back as
  associated functions, by the marker P3b found.
- P4: functional correctness, stage by stage from the matcher back to
  the pattern.
  - **The DFA against its NFA: proven** (2026-12-03; `METRICS.md`, "P4,
    the DFA against its NFA"; `docs/VERIFICATION.md`, "What is proven
    (P4, first round)"). `Regex::is_match` ensures that, where the plan
    is the DFA, its answer is `Nfa::matches` of the pattern's NFA on the
    string. The specification (`src/lang.rs`) gives an NFA's language by
    runs of steps, in either direction and with lookaround rows as a
    parameter; the chain is the validator (`Nfa::wf`), membership and
    the alphabet's lookup, the alphabet (`Classes::models`), the
    closures, the subset construction (`Abs::tables`), the simulation
    (ghost only), the minimisation, `Dfa::with_mode`, `Dfa::run` and the
    plan, each proven, none assumed. 841 items, 54 controls (217 in the
    gate).
  - **L3 against its NFA: proven** (2026-12-04; `METRICS.md`, "P4, L3
    against its NFA"; `docs/VERIFICATION.md`, "What is proven (P4,
    second round)"). `Regex::is_match` ensures that, where the plan is
    L3, its answer is `Nfa::matches` of the pattern's NFA on the string,
    as where it is the DFA. The chain is the sparse set, the assertions
    and the rows' reader, the closure (on the first round's worklist
    invariant), the search against the specification's threads
    (`Nfa::threads`), the runs and the plan. All of `pikevm.rs` is
    proven with it: the search with rows and the anchored search, for
    any rows, and a pass in either direction, whose row is stated
    (`pass_row`: at each boundary, whether `Nfa::accepts` holds from
    some boundary to it in the pass's direction) and proven for a
    caller that gives it a validated NFA, the string's length and a row
    with a bit for every boundary. No function of P1 and P2 gained a
    precondition; the new facts are postconditions, under their
    hypotheses where they have one, and `Regex::wf` asks `Nfa::wf`
    where the plan is L3. 884 items, 40 controls (P4's 94; 257 in the
    gate).
  - Left of P4, their order not yet decided: **the NFA against the IR's
    set semantics** (`Nfa::accepts` of the NFA `Nfa::build` makes of a
    node, by induction on the IR) and **the link to ECMA-262** through
    an audited transcription tested against Warblre's engine, as
    planned; and the other answers against the NFA: **the lookaround
    plans** and **L0's shapes**. Of a lookaround plan, L3's side is
    proven (above). What is left, in the order the pieces depend on
    each other: the driver in `look.rs` (`Nfa::wf` of the NFAs it runs,
    which `Nfa::body` and `Regex::wf` do not state yet for a lookaround
    plan though construction proves it of each; each pass given the
    rows of the lookarounds inside it, a clear row of its own and the
    string's length, innermost first, so that the rows are the
    specification's
    `looks` for the lookarounds' bodies; the length is `Chars::count`'s
    result, which is trusted only to return and needs a specification
    or a counting loop the proof reads); the shortcut's analysis
    (`only_at_start`); and the DFAs of the passes and of a main pass
    that reads lookaround bits, for which the first round's links 4, 5
    and 7 are stated only in the search's mode and need a pass's (a bit
    written at every boundary, against `pass_row`), a reversed DFA's and
    the rows' bits in the symbols. That a lookaround's row equals the
    lookaround's meaning is then the NFA-against-IR round's, for the
    body's NFA.
  - P3b proves the shapes and sizes construction hands on, not that any
    stage before the DFA keeps the pattern's language: the later rounds
    start from its invariants (the sets' `wf`, the IR's children-before
    order and `refs_within`, `body_built`) and need the functional facts
    it leaves open: the set operations' meaning, the class check's
    verdicts, every set within `ranges`, the IR being one tree, the
    groups within `group_count`.
- Upkeep of the proofs that exist (`METRICS.md`, "P4, the DFA against
  its NFA", finding 7, and "P4, L3 against its NFA", finding 6): done,
  2026-12-04 (`METRICS.md`, "Proof upkeep: steady solver costs"). The
  costs of `CodePointSet::complement`, `Lower::build_set` and
  `Lower::exit` moved two- to sevenfold with facts of other modules in
  the solver's context, the class check's and `lemma_mark`'s were large
  or moving, and one control (k04) was caught by a resource limit
  alone. A matching loop in the sets' invariant
  (`ranges_wf`) is gone, and the class check's and `Lower::exit`'s loops
  and `lemma_mark`'s clauses are each a query of their own: every one is
  now steady over the solver's seeds and below a third of the limit,
  and every control is caught by its own error at the default limit.
  Ghost code only; no limit raised.

### Publication (the maintainer's decision)

The name, the licence, crates.io, a README with the AI-built note at its
top, public statements scoped as `docs/PRIOR-ART.md`'s claims tables say.
Decided so far (Decisions, 2026-11-30 and 2026-12-04): a new public
repository from one clean snapshot, on GitHub first at version 0.1.0,
crates.io later.

**The release checklist (2026-12-04).** Prepared on a branch from master
(`a887603`, the merged tree `760a9e7` with its gate recorded). Every file
it adds or rewrites was a draft for the maintainer's review, and every
outward-facing statement in them is scoped as `docs/PRIOR-ART.md`'s
revised claims tables allow.

**Approved (2026-12-23, the maintainer's):** publication on GitHub, with
the texts as drafted and the working record with them, crates.io later.
Changed for it: the draft marks taken out, the sentence that contributions
are accepted under the same terms added to the README's "Licence" (as
smalti-json's says), and, in `METRICS.md`, what a benchmark session read
of the machine's use said in general words. No file under `src/` changed
for it.

Done:
- `docs/PRIOR-ART.md`'s claims tables revised to what may be claimed now
  (P1 to P4's second round, test262's counts, the V8 agreement, round 1
  with its full scope), the 2026-11-07 wording kept in each row that
  changed, the list of claims es-regex cannot make kept and extended
  (`6e2dab0`).
- Stale statements fixed: `ARCHITECTURE.md`'s opening (the engine is
  built and measured; its speed statements stay the literature's) and its
  proof status (P1 to P3b and P4's two rounds, and what the bound's proof
  leaves to reading); this file's "Where things stand" heading
  (`1962721`).
- `.github/workflows/ci.yml`, after smalti-json's and with only
  `actions/checkout@v4`: the tests on stable, the `no_std` build, a
  library build on 1.82, and on 1.98.1 clippy with warnings denied,
  rustfmt in the crate, `fuzz/` and `tools/ucd-gen`, and rustdoc with
  warnings denied. Without the data or Node.js, whose tests print their
  note and pass (`2b89f80`, the 1.82 job added since).
- The crate documentation (`src/lib.rs`) rewritten for users: what it
  answers, an example run as a doctest, the bound and how it is known, how
  a pattern is matched, the scope, safety and the proof's reach. The stage
  log it replaced is in "Stages" here. Doc comments only (`0f7f661`).
- Drafts: `README.md` (the AI-built note at its top; a comment marking
  where a speed section would go), `SECURITY.md`,
  `THIRD-PARTY-NOTICES.md` and `docs/README.md` (the documents for users
  against the engineering record; the history before the snapshot is not
  published) (`95ee032`, `589b5a4`).
- The other projects' mentions (Decisions, 2026-12-04): json-schema-check
  is named where it is the use case or a source, and generalised where it
  was incidental; smalti-json likewise, credited where its rules, methods
  and pins are adopted. Kept, and described as optional: the code that
  reads a checkout of the validator (`tools/bench.sh workload`, the
  benchmark's workload tool, `tools/pattern-census`'s `set` mode, the two
  ignored tests that read `ES_REGEX_JSC`).
- The licence of `bench/src/ecma.rs` and `bench/src/translate.rs`
  (resolved; Decisions, 2026-12-04): MIT OR Apache-2.0, as json-schema-check,
  by the same author; their headers, `bench/README.md` and
  `THIRD-PARTY-NOTICES.md` say so.
- ECMA-262's licence (resolved; Decisions, 2026-12-04): the
  edition's copyright page fetched and pinned (`c46f675`); its notice and
  disclaimers reproduced in full in `THIRD-PARTY-NOTICES.md`, from the
  pinned copy; the statement it asks for at the head of
  `src/reference.rs` and at the end of `src/parse.rs`, which quotes the
  early-error rules (comments only); `tools/fetch_spec.sh`'s note on what
  is copied corrected.
- The version and the release line (Decisions, 2026-12-04): `0.1.0`; the
  README says 0.1.0 is released on GitHub only, depended on by its git
  address and the tag `v0.1.0`.
- The repository's address: `https://github.com/quectosecond/es-regex`, in
  the manifest, `README.md` and `SECURITY.md`.
- The manifest (Decisions, 2026-12-04): `publish = false` kept until
  crates.io; `repository`; `keywords = ["regex", "ecmascript",
  "javascript", "json-schema", "no-std"]`; `categories =
  ["text-processing", "no-std"]`; `include` = `/src/**/*.rs`,
  `/Cargo.toml`, the three `LICENSE-*`, `/README.md`,
  `/THIRD-PARTY-NOTICES.md`, `/SECURITY.md`, `/ARCHITECTURE.md` and
  `/docs/VERIFICATION.md`, as smalti-json's lists its own. `bench/` and
  `fuzz/`'s lock files carry the new version.
- `rust-version`: not declared. CI's job on 1.82 (`Option::is_none_or`;
  `core::error::Error` needs 1.81) is to verify it at the first run; the
  field is added, and the README states the minimum, once that job
  passes.
- The API review (Decisions, 2026-11-08 and 2026-12-04): done; documents
  and a test changed, no signature.
- The mentions of the maintainer's machine (Decisions, 2026-12-04): the
  downloads' network route and the command that took it, the container's
  name and mount, the lock's place in another checkout and the Node.js
  packages' recipe are out of the tree and the record; `tools/bench.sh`, `tools/fuzz.sh`, `tools/verus.sh` and
  `tools/fetch_node.sh` run through `tools/runner.sh`, whose container,
  mount and lock come from `ES_REGEX_CONTAINER`, `ES_REGEX_MOUNT` and
  `LOCK`, unset by default (on the machine, a lock in the checkout). The
  benchmark machines stay named.
- done: the proof gate on the merged tree `760a9e7` (900 items, 257
  copies rejected; `METRICS.md`, "P4's second round and the upkeep
  round, merged"); master moved to it.
- Checked on the branch at `68b6501`, in the build container, under the
  machine lock, on 1.98.1: the tests with the data and Node.js required
  (`ES_REGEX_REQUIRE_DATA=1`, `ES_REGEX_REQUIRE_NODE=1`; 165 passed and 3
  ignored, master's 164 and the crate documentation's doctest); clippy on
  every target with warnings denied; the `no_std` build for
  `thumbv7em-none-eabi`; rustdoc with warnings denied; rustfmt in the
  crate, `fuzz/` and `tools/ucd-gen`; the generator's `--check`; and
  `cargo package --list --offline`: the manifest, `Cargo.lock`, the three
  licences, the README, the notices, the security policy,
  `ARCHITECTURE.md`, `docs/VERIFICATION.md` and the 36 files of `src/`.
  Verus on `src/` (`tools/verus.sh src/lib.rs`, through `tools/runner.sh`
  with its variables set): 900 verified, 0 errors. The full gate was
  run later, on `cab2d46` (below). The
  compiled library is unchanged: `cargo build --release --lib` for x86-64,
  run in one directory on master `a887603`'s tree and again with the
  branch's `src/` in its place (the same path and manifest, so the same
  symbol hashes), gives rlibs whose 16 object files are byte-identical;
  only `lib.rmeta`, which carries the documentation, differs. The
  version's move to 0.1.0 changes the symbols' hashes, not the code; the
  other targets and the verifier's build were not compared.

- Done (2026-12-05): the README's speed section, from benchmark round 2
  (`METRICS.md`; Zen 3 and the Odroid N2's Cortex-A73 and Cortex-A53, on
  `a887603`, whose compiled library this branch's equals), worded and
  scoped as `docs/PRIOR-ART.md`'s claims tables, revised to round 2 the
  same day, require.
- Done (2026-12-05): the proof gate on the branch at `cab2d46` (900
  items, 257 copies rejected, the same results as on `760a9e7`;
  `METRICS.md`, "The release branch gated"). In `src/`, only comments, doc
  comments and one `#[cfg(test)]` item changed from master. After it, only
  documentation changed. Master moved to the branch.

- **CI's first run (2026-12-23, on the public repository's first commit):**
  the 1.82 build, the `no_std` build and the lints passed; the tests on
  stable (1.100.1) failed in two tests against V8. They took the runner's
  own Node.js, 24.24.0 (V8 13.6), which gives 79 results otherwise than the
  engine and the pinned V8 12.4, all in patterns with `(?i:`. Run here with
  the same Node.js, the same 79 differ. The fault is V8 13.6's where it was
  looked at: of six characters outside Latin-1, each against its Latin-1
  counterpart under case folding, it finds no match with `(?i:`, and a match
  with the flag `i`, or with a character outside Latin-1 after it in the
  subject. Because the lists of expected disagreements are exact for the
  pinned V8, the tests now take a `node` with that V8 and Unicode version
  alone, and otherwise print a note and pass (`tests/common/node.rs`). The
  library's code is unchanged.

At publication, by the maintainer:
- GitHub's private vulnerability reporting, enabled once the repository
  exists, as `SECURITY.md` names it as the route.
- The CI workflow's first run, and its settings: which platforms
  (smalti-json's adds macOS, Windows, i686 and s390x), and whether CI
  fetches the data. The 1.82 job's outcome settles `rust-version`.
- The tag `v0.1.0` on the published snapshot, which the README's git
  dependency names.
- json-schema-check published soon after es-regex, so that the record's and
  the README's references to it resolve. es-regex is first, because
  json-schema-check depends on it (2026-12-23).

Settled on 2026-12-23 by the approval above:
- The README, the AI-built note's wording among it, read and approved. It
  says how contributions are licensed, as smalti-json's does.
- `SECURITY.md`, `THIRD-PARTY-NOTICES.md` and the `# Panics` sections the
  API review added to `Regex::new` and `Regex::with_options`: published as
  drafted.
- The other notices (`THIRD-PARTY-NOTICES.md`, section 6): test262's paths
  and assertion forms, SchemaStore's patterns quoted in `METRICS.md` and the
  census, and the libFuzzer flags in `tools/fuzz.sh` are named and credited
  there, and published so. What that section calls open, whether more than
  credit is needed, the record does not settle.
- The snapshot's contents: all of the record. `docs/prior-art/` uses the
  working name ecma-regex, and the record cites commit hashes of the
  unpublished history (`docs/README.md` says so).

## Sequence

| # | Work | Machine | Needs the maintainer | After | Effort |
|---|---|---|---|---|---|
| E0 | Setup, census, literature review, plan | PC | -- | -- | xhigh |
| E1 | Parser and IR | PC | the semantic scope; D1 for its early-error tests | approval of this plan | high |
| E2 | Regular core: L3, L0, L1, the reference matcher, bound tests, fuzz targets | PC | C1; D4 | E1 | high; xhigh for the guarantee's tests |
| E3 | Harness and first table | both | C2 | E2 | xhigh |
| E4 | Integration | both | json-schema-check's approval of the dependency | E3 | xhigh (keep/reject calls on timings) |
| E5 | Unicode properties and case folding | PC | D2 | E1 | high |
| E6 | Lookaround | both | -- | E2, E5 for `\p` in bodies | xhigh |
| E7 | The rest of `u` mode, bounded backreferences | PC | -- | E6 | high |
| E8 | Opt-ins: `v`, budgeted backreferences, `find` | PC | each opt-in | E7 | high |
| S | SIMD sections, opt-in | both | -- (the gate's review is a fresh agent's) | E3, and scalar rounds no longer paying | xhigh |
| P1-P4 | Proof track | PC | the trust list | E2 for P1 | xhigh, max if it stalls |
| -- | Publication | -- | all of it | E4 | xhigh |

**Effort** is the reasoning level an item needs; the rule is smalti-json's
(`AGENTS.md`, "Effort levels"). **High** is the floor for all plan work;
xhigh for design, measurement protocols, keep or reject calls on timings,
public wording and proofs.

## Downloads and dependencies (approved 2026-11-07, but D6)

Approved by the maintainer as listed (Decisions), D6 not now. Each
download goes through a `tools/fetch_*.sh` script run on the host, outside
the build container, pinned by sha256; each crate tree
is vendored and built offline, in a crate of its own, never in the engine's
`[dependencies]` or `[dev-dependencies]`. What has been fetched, with sizes
and checksums, is recorded under "Fetched" below.

**Downloads**

| # | What | Where, version | Size | Licence | For |
|---|---|---|---|---|---|
| D1 | test262, kept: `test/built-ins/RegExp`, `test/language/literals/regexp`, `test/annexB/built-ins/RegExp`, `harness/`, `LICENSE` | github.com/tc39/test262, a commit pinned at fetch whose generated property tests state Unicode 17.0.0 | not checked; tens of MB as a tarball, the kept part much less | BSD-3-Clause (Ecma International) | conformance; a pattern corpus |
| D2 | the UCD | www.unicode.org/Public/17.0.0/ucd/UCD.zip (or 18.0.0, open question 5); later `emoji-sequences.txt`, `emoji-zwj-sequences.txt` | about 5.4 MB zipped (18.0.0's); the two emoji files 192 KB and 271 KB (18.0.0's) | Unicode License v3 | the generated tables |
| D3 | the JSON-Schema-Test-Suite | commit `245a45abc90190c0bff04d97e6d2b541b4bb9f12`, the validator's pin, sha256 `b60bdf58fd414e9b86c8be70b03e3b2d596b8bc3bc822a2083d86041cea4b20e` | as fetched for json-schema-check | MIT | the pattern tests |
| D4 | the out-of-process ECMAScript oracle, one of: (a) Node.js, V8's engine, installed in the build container from its distribution's packages; (b) QuickJS's source, built in the container into `qjs` | (a) the distribution's current Node.js; (b) bellard.org/quickjs, the latest release, pinned at fetch | not checked: (a) tens of MB installed, (b) a source tarball of a few MB | (a) MIT for Node.js, BSD-style for V8; (b) MIT | differential tests; (a) is recommended, as the oracle the literature uses |
| D5 | optional reading: the Linden (MIT), Warblre (BSD-3-Clause) and RegElk (MIT) repositories; PDFs of arXiv 2311.17620, 2507.13091, 2603.26139 and 2407.20479 | GitHub; arXiv | about 1 MB each for the PDFs; the repositories not checked | as listed | the proof blueprint and the algorithms, ideas only |
| D6 | optional: the regex corpora of Davis et al. (537,806 regexes, Zenodo) and Turoňová et al. (609,992) | as published | not checked | to check at fetch | how often counting and lookaround shapes occur outside JSON Schema |

**Crate trees**

| # | Crate | Crates (versions as smalti-json's and the validator's lock files pin them) | Build-time code | Licences | For |
|---|---|---|---|---|---|
| C1 | `fuzz/` | libfuzzer-sys 0.4.13, arbitrary 1.5.0, cc 1.8.0, find-msvc-tools 0.1.14, jobserver 0.1.32, libc 0.2.190, shlex 2.0.1: the tree smalti-json's `fuzz/` locks and runs | libfuzzer-sys's build script compiles the libFuzzer C++ sources it bundles, with cc | checked at fetch (libfuzzer-sys bundles LLVM's libFuzzer) | fuzzing |
| C2 | `bench/` | regex 1.13.1, regex-automata 0.4.18, regex-syntax 0.8.11, aho-corasick 1.1.5, memchr 2.8.3; regex-lite 0.1.9; fancy-regex 0.19.2, bit-set 0.8.0, bit-vec 0.8.0 (all locked and audited in json-schema-check's `bench/`); perex 0.1.18 (no dependencies); regress 0.12.0 and its tree, listed at fetch | no build script or proc-macro in the regex crates; `unsafe` lines by json-schema-check's count: regex 1, regex-automata 55, memchr 333, aho-corasick 227, bit-set 2, bit-vec 4, fancy-regex, regex-lite and regex-syntax 0 (its `bench/README.md`); perex and regress to check | MIT OR Apache-2.0 (the regex crates, bit-set, bit-vec); MIT (fancy-regex); Unlicense OR MIT (memchr, aho-corasick); MIT AND Unicode-3.0 (perex); MIT OR Apache-2.0 (regress) | the yardstick and the columns; measurement only, never linked into the engine |
| C3 | `difftest/` (optional) | perex 0.1.18 | none | MIT AND Unicode-3.0 | an in-process ECMAScript oracle beside D4 |

**Fetched** (2026-11-07 unless stated, on the host, each checked against
its pin; never committed):

| # | What | Script | Pin | Size |
|---|---|---|---|---|
| D1 | test262 at `e4fbf57745c6aae3d1f12f181ecef78b1665d812` (2026-11-06; its generated property tests state Unicode v17.0.0), the RegExp directories, `harness/` and `LICENSE` kept: 2,352 files | `tools/fetch_test262.sh` | tarball sha256 `01b5c93c8960a549375fd9d8085d06aadcc96cd29cf6bc137eff32ac98d592eb` | 9,615,896 bytes (11 MB kept) |
| D2 | Unicode 17.0.0: 13 data files (every header names 17.0.0; the emoji files' "Version: 17.0") and `license.txt` (Unicode License v3) | `tools/fetch_ucd.sh` | a sha256 per file, in the script | 3,926,405 bytes |
| D3 | the JSON-Schema-Test-Suite at `245a45a` | `tools/fetch_suite.sh` | tarball sha256 `b60bdf58fd414e9b86c8be70b03e3b2d596b8bc3bc822a2083d86041cea4b20e` (json-schema-check's pin) | 290,551 bytes |
| C1 | libfuzzer-sys 0.4.13 and its 6 crates, vendored into `vendor/fuzz/` | `tools/fetch_fuzz_deps.sh` | each `.crate`'s sha256, the sparse index's `cksum`, as smalti-json pins them | 1,229,104 bytes of `.crate`s |
| D5, part | ECMA-262 2026 edition, as tc39.es publishes it (`ecma262/2026/multipage/`): `text-processing.html` (§22.2, the grammar, early errors and pattern semantics) and `additional-ecmascript-features-for-web-browsers.html` (Annex B, B.1.2); `copyright-and-software-license.html` (Ecma's copyright notice and licence, added 2026-12-04 with the maintainer's approval, for the notices `THIRD-PARTY-NOTICES.md` reproduces); plain-text extracts of §22.2 and B.1.2 derived beside them | `tools/fetch_spec.sh` | sha256 `4029356521e47af8e7baeeebf5e224e1447e9480733e579352b250ed565f05ff` and `9eba508ad72a80f151fc3e904cba50a7805f01f788683161928ea3ffaead631c`, pinned 2026-11-07, and `cf7102c0e9d8f78a7d3549e989574fe96c7ecce55ff964cb665e44cad9dab854`, pinned 2026-12-04 (generated pages, so each pin is of that day's copy) | 1,210,516, 725,057 and 568,815 bytes |
| C2 (and C3's perex) | regex 1.13.1, regex-automata 0.4.18, regex-syntax 0.8.11, aho-corasick 1.1.5, memchr 2.8.3, regex-lite 0.1.9, fancy-regex 0.19.2, bit-set 0.8.0, bit-vec 0.8.0, perex 0.1.18, regress 0.12.0 (its only dependency at default features memchr), vendored into `vendor/bench/`, for `bench/` and `difftest/` only | `tools/fetch_bench_deps.sh` | each `.crate`'s sha256: the first nine as json-schema-check's `bench/Cargo.lock` pins them, perex and regress the sparse index's `cksum` (read 2026-11-08) | 2,567,537 bytes of `.crate`s |

**Node.js (D4), the oracle's pin.** Since 2026-11-30 (Decisions),
Node.js 22.22.2 (V8 12.4, ICU 78.2), Fedora 43's build
`1:22.22.2-2.fc43`, with c-ares 1.34.5. It is installed offline in the
build container from packages fetched on the host, each checked by its
Fedora 43 signature and pinned by sha256 in `tools/fetch_node.sh`, which
installs them so; any Node.js on PATH with V8 12.4 and Unicode 17.0
serves the tests, and any other is not taken (since 2026-12-23; CI's first
run, "Publication"). The installed build was checked against the pinned packages
on 2026-11-30 (signatures, header digests and files), so nothing was
reinstalled; the distribution's updates repository drops a build once a
newer one replaces it, so a re-fetch can fail, and the pin then moves
again or the same build is taken from the distribution's build system and
checked the same way. The first pin, 22.19.0 (Fedora 43's release build,
resolved offline from the container's cached metadata with weak
dependencies such as npm left out), was installed the same way on
2026-11-07, 20 MiB downloaded and 80 MiB installed.

**The two crates json-schema-check had not audited** (read in the vendored
sources, 2026-11-08): perex 0.1.18 has `build = false`, no proc-macro, no
dependencies, `#![forbid(unsafe_code)]` and the word `unsafe` only in
comments, licence MIT AND Unicode-3.0; regress 0.12.0 has `build = false`,
no proc-macro, 59 lines with `unsafe` in 7 source files (a
`prohibit-unsafe` feature replaces them), licence MIT OR Apache-2.0; no
network code in either. Both are measurement and test oracles only.

Not fetched yet: the rest of D5 (not needed so far).

## Decisions in force

- **Decision (2026-11-07, the maintainer; restated 2026-12-04): the engine
  is a project of its own, begun as stage 8 of the JSON Schema validator it
  was written for, with the goals and safety requirements of smalti-json,
  from which they are adopted:** `#![forbid(unsafe_code)]`, zero dependencies, stable Rust
  on any target, `no_std` with `alloc` where practical, and no catastrophic
  backtracking, with a stated worst-case guarantee and the way it is
  enforced. Any `unsafe` would need a machine-checked proof and the
  maintainer's approval. Because a validator checks untrusted input and its
  zero-`unsafe` property means something only when it holds transitively,
  and because the engine was to replace regex-lite behind that validator's
  `ecma::Pattern`, in one module (done: E4).
- **Decision (2026-11-07, the maintainer): a literature review of current
  techniques, in regex engines and related fields, comes before the
  architecture and before any engine code,** favouring work from 2019 on
  and searching for anything newer, with the plan and the design built from
  it; engine code waits for the maintainer's decision on them. Because the
  architecture is chosen once, at the start, where the largest choices are
  made, and it should start from the current state of the art; this record
  follows it: `docs/PRIOR-ART.md` and its notes, then this plan and
  `ARCHITECTURE.md`.
- **Decision (2026-11-07, the maintainer, open question 1): the project is
  named es-regex** (crate `es-regex`, directory `es-regex`), in place of the
  working name ecma-regex, which is taken on crates.io. Every reference
  moved with it; the dated research notes keep the working name they were
  written under, as `docs/PRIOR-ART.md` says.
- **Decision (2026-11-07, the maintainer, open question 2): the licence is
  MIT OR Apache-2.0, as smalti-json's** (`LICENSE-MIT`, `LICENSE-APACHE`,
  the manifest's `license`). The generated Unicode tables, once committed
  (stage E5), are under Unicode-3.0 as well and carry its notice, and the
  manifest's field becomes `(MIT OR Apache-2.0) AND Unicode-3.0`. Publication
  stays the maintainer's decision, so `publish = false` stays.
- **Decision (2026-11-07, the maintainer, open question 3): the design is
  `ARCHITECTURE.md`'s,** the immutable ladder chosen per pattern at compile
  time with its stated bound, **and safe SIMD is to be considered**: under
  smalti-json's rules, adopted here, that is `std::simd` only (no `asm!`,
  no `core::arch`), nightly, so an opt-in behind a `--cfg`, never the
  default build, after the scalar engine exists and is measured, each
  section kept only for a measured gain (`ARCHITECTURE.md`, "SIMD"; stage S).
- **Decision (2026-11-07, the maintainer, open question 4): the semantic
  scope is the one under "Semantics"**: `u` mode at the 2026 edition with an
  option for the 2020 one later, Annex B refused, the narrow backreference
  class and the rest refused, `v` later as an opt-in, lone surrogate escapes
  matching nothing.
- **Decision (2026-11-07, the maintainer, open question 5): Unicode 17.0.0,
  pinned together with test262,** moved to a later version only with it.
- **Decision (2026-11-07, the maintainer, open question 6): the downloads
  are approved, each fetched on the host:** D1 (test262 at a pinned commit,
  the RegExp directories kept), D2 (UCD 17.0.0), D3 (the
  JSON-Schema-Test-Suite at `245a45a`), D5 (the reading, if wanted); D6 not
  now. D4 is Node.js, installed offline in the build container: its
  packages fetched on the host, checked by their distribution's signatures
  and installed without network, as smalti-json installs its cross-target
  packages, the exact packages, versions and sizes recorded first; if Node's dependency set makes that
  impractical, the maintainer is told rather than the install forced.
- **Decision (2026-11-07, the maintainer, open question 6): the crate trees
  C1 (`fuzz/`), C2 (`bench/`) and C3 (`difftest/`) are approved,** in their
  own crates, never in the engine's dependencies, fetched on the host and
  vendored, cargo offline.
- **Decision (2026-11-07, the maintainer, open question 7): the measurement
  design is the one under "Measurement"**: the `regex` crate the yardstick,
  regex-lite the baseline column, cells per distinct pattern weighted
  equally (the weighting since replaced, Decision 2026-11-08 below), the
  validator's held-out set as this project's.
- **Decision (2026-11-07, by the goals; restated 2026-12-04): the
  toolchain is rustc 1.98.1, the compiler the validator it was written for
  pins,** because the engine was built and measured as that validator uses
  it. Until 2026-12-04 the pin was to move only with the validator's and
  smalti-json's; since then a move is a measured round of this project's
  own (Decision 2026-12-04, below).
- **Decision (2026-11-07, by the goals): the census reads SchemaStore whole
  and json-schema-check's tuning set, never its held-out set on its own,**
  because the held-out set is never profiled for leads, and this project's
  own held-out set is drawn from it (Measurement); feature counts over the
  whole catalogue tune nothing.
- **Decision (2026-11-07, by the goals): the review's notes are dated
  working notes, not maintained; `docs/PRIOR-ART.md` carries the claims and
  closed leads that bind later work,** because the notes record what was read
  on one date, while the claims and closed leads are what later work must
  respect, and a single place keeps them consistent.
- **Decision (2026-11-08, by the goals): the IR keeps every capturing
  group, numbered as in the source,** in place of `ARCHITECTURE.md`'s first
  wording (group markers only where a backreference reads them), because the
  reference matcher must transcribe RepeatMatcher's reset of the groups
  inside a quantified atom and the source numbering of backreferences, which
  dropping groups would turn into renumbering or holes for an audit to
  cover, because a later `find` reports every group, and because the fast
  paths lose nothing: a pattern without backreferences has its groups
  stripped before analysis, and in the bounded class only the referenced
  groups carry state. Recommended by E1's fresh-context review.
- **Decision (2026-11-08, by the goals): the IR's sets hold Unicode scalar
  values only, never U+D800 to U+DFFF;** a lone surrogate escape, or a range
  inside the block, lowers to the empty set, because a `&str` subject holds
  no surrogate, so the verdict is the same (on such subjects a set and the
  set without its surrogates accept the same strings), while "matches
  nothing" becomes structural for every later stage, every set holds only
  `char`s (an invariant a literal matcher and a proof can state), and a
  conversion such as `char::from_u32` cannot silently drop a surrogate and
  turn `a\uD800b` into the literal `ab`. Recommended by the same review.
- **Decision (2026-11-08, by the goals): a limit on the total set intervals
  of a pattern, `max_set_ranges` (1,048,576),** because the expanded size E
  counts a set once however many intervals it holds, so E alone would not
  bound the alphabet's work, and every input-dependent quantity must have a
  cap (`AGENTS.md`, goal 2). Found by the same review.
- **Decision (2026-11-08, by the specification): `\p{Script=Katakana_Or_Hiragana}`
  (and `sc=Hrkt`, `scx=Hrkt`) is accepted, as an empty set,** where V8 12.4
  refuses it, because ECMA-262 accepts any Script value that
  PropertyValueAliases.txt lists and that file lists Hrkt, while
  Scripts.txt assigns it no code point; listed as a known difference from
  V8 in the comparison's list.
- **Decision (2026-11-08, the maintainer): the benchmark's cells are
  weighted per source schema,** in `tables score`, `tables guard` and
  `tables table`: each source schema's cells (their `log r`, or their
  contributions to the score) averaged first, then every schema counted
  once, a pattern in several schemas counting in each; the per-pattern
  figure is reported beside it, unscored; the floor stays per cell, and
  the held-out guard is a source schema whose mean loses more than 3%.
  It replaces the equal weight per pattern of open question 7's design and
  settles the weighting that round 1 left open (`METRICS.md`, round 1 and
  the note after it). Because one schema, `utcm-monitor.json`, holds 457
  of the tuning set's 742 patterns, one pattern family on one string set,
  so that counting every pattern once would let that family decide most
  of the score.
- **Decision (2026-11-08, by the goals): the bounded backreference class
  is realised as a rewrite of the IR into its finite-memory product, a
  regular IR, not as a product inside the NFA,** because the analysis, L0's
  shapes, L1, L3, the lookaround passes and the boundary-0 shortcut all
  read the IR, so the product then needs no second path through any of
  them, and every check the regular patterns have (the NFA's 2·E bound,
  the DFA validator, the step counters, the IR invariants) applies to it
  as built, with E the product's expanded size E' in the bound.
- **Decision (2026-11-08, the maintainer): the backreference class is
  widened, in two ways.** (a) A backreference that can read no group
  (the lowest node holding it and the group is not a concatenation that
  matches the group first: a forward reference, one inside its own
  group, one from another alternative) always matches the empty string,
  so the class's conditions are waived for it: it is accepted wherever it
  is, whatever its groups. (b) A group under `?`, `{0,1}`, `{0}` or `{1}`
  is in the class, treated for is-match as `(?:(x)|)`, `(x)` or never
  set, as §22.2.2's RepeatMatcher gives (an empty iteration it rejects
  leaves the group unset, read as the empty string, at the same
  position). Stage E7's review raised both; they are built with tests
  against the reference matcher and V8, near misses and
  `^(['"])?[a-z]*\1$`-style cases among them. Consequences, by the goals:
  the conditions apply to the pairs a backreference can read, so the
  relation of backreferences to groups (charged as work) comes first,
  and a class refusal depends on no limit but that work; inside a
  lookbehind, whose body is matched right to left, "first" is the group
  written after (so `(?<=\1(a))b` reads `(a)` and stays refused, and
  `(?<=(a)\1)b` reads nothing).
- **Decision (2026-11-08, the maintainer): `(.)\1` and other groups of
  more strings than `max_backref_values` stay refused by that limit;**
  stage E8's budgeted opt-in for general backreferences covers them
  later.
- **Decision (2026-11-08, by the goals): "small" is a limit,
  `max_backref_values` (1,024), on an upper bound of a group's strings
  counted before anything is built** (each path's product of its sets'
  sizes, a zero-width path counting one, a set read under `i` inside
  another group counted 4·n, the largest case-folding class, which a test
  checks against the tables), with two more limits on the product, the
  work and the product's size, each refusing as soon as its running
  count passes it, because every input-dependent quantity needs a cap
  (`AGENTS.md`, goal 2), a count made first refuses `(.)\1` (1,114,112
  strings) without enumerating anything, and enumeration and relation
  work can exceed the nodes they make. Six test262 positive cases are
  refused by the first (groups of `.` read by a backreference); the
  defaults are starting values, to be tuned by measurement.
- **Decision (2026-11-08, the maintainer): the public API changes of
  stages E5 and E7 are approved, and while es-regex is unpublished an API
  change need not wait for approval:** each is listed in its stage's
  report and in this plan, and the maintainer reviews the whole API before
  any release. Stage E7's: the not-yet error kinds removed
  (`ErrorKind::NotYet`, `NotYet`, `ErrorKind::is_not_yet`), as nothing
  raises them any more; a backreference outside the class refused as
  `ErrorKind::Backreference` with the failed condition (the enum
  `Backreference`, `ErrorKind::is_backreference`); and the three limits
  as `Options` fields (`max_backref_values`, `max_backref_work`,
  `max_backref_product`) with their kinds (`TooManyBackrefValues`,
  `BackrefWorkTooLarge`, `BackrefProductTooLarge`); after the second
  review, two more kinds: `AutomatonTooLarge { max }`, a limit (an
  automaton past `u32` instructions, possible only with
  `max_expanded_size` raised near `u32::MAX`), and `Internal`, an
  internal consistency failure reported rather than panicked on (a bug);
  both replace the `ExpandedSizeTooLarge` over the whole pattern that an
  automaton's failure to build used to report.
- **Decision (2026-11-08, by the goals): a group every backreference that
  can read it reads under `i` is counted and split by case classes,** its
  strings keyed by each code point's simple case folding and each set
  narrowed to the class, because such a backreference compares
  Canonicalize of both sides (§22.2.2.7.2), so strings of one class are
  one value to every reader: it changes no verdict and only refuses less
  (`^([a-z]{2})\1$` under `i`: 676 values, not the 2,916 strings of its
  closed sets, which passed `max_backref_values`), and it cut the
  product's largest growth under `i` in the differential suite from 802
  to 265 times the pattern's E. A group with a reader not under `i`
  keeps its strings. Stage E7's second review proposed it.
- **Decision (2026-11-08, by the goals): a group inside a negative
  lookaround, or under `{0}`, that the backreference is outside, cannot be
  read,** and so is under the maintainer's waiver (a) of the same day,
  because §22.2.2.4 continues after a negative lookaround with the
  captures from before it, and `{0}` never sets the group: `^(?!(a))b\1$`
  and `(?:(?:(a)){0})*\1b` are accepted, their `\1` matching the empty
  string. Found by the second review.
- **Decision (2026-11-08, by the goals): the product's expanded size E' is
  capped by the smaller of `max_backref_product` and
  `max_expanded_size`,** each refused as itself, because `max_expanded_size`
  is documented as the cap on the E the bound uses, and E' is that E for
  a pattern with backreferences.
- **Decision (2026-11-08, by the goals): L2 is not built in stage E7,**
  because no measurement asks for it: on the tuning set L3 serves one
  pattern of 741 (E2b), the worst cell of E3's first table (`METRICS.md`,
  round 1: r 749), but that pattern is a 46,277-character alternation with
  thousands of positions, far past L2's 64 or 128, so L2 would not serve
  it (round 1's lead for it is L1's budget); L2 stays a candidate for
  patterns over the L1 budget with few positions, to be built when a
  measured cell needs it.
- **Decision (2026-11-08, by the specification): test262's match tests
  written without `u` are decided with `u` added when their pattern's
  text is ASCII with no `\p`, `\P` or `\u`, the pattern is valid under
  `u`, and the subject is ASCII** (`tests/test262_match.rs` gives the
  argument in full), because then both modes parse the same tree (Annex B
  only adds readings of text that `u` refuses) and match the same way
  (§22.2.2: an ASCII string's code units are its code points; under `i`
  an ASCII character is Canonicalize-equal in both modes exactly to its
  ASCII case pair, since the subject holds neither U+017F nor U+212A),
  and most of test262's backreference and modifier match tests are
  written without `u`. 557 cases are decided so, all passing.
- **Decision (2026-11-14, by the goals): from P1 on, no change to the code
  the proof covers merges unless `tools/verus.sh proof` verifies it and
  catches every control of every rung,** as the tests gate a merge, and a
  change that needs the proof updated carries the update; the covered
  code is the matching loops, `Regex::is_match`, `Dfa::check` and
  `Nfa::check` (`docs/VERIFICATION.md`). Because a proof that exists
  gates every later change to the code it covers (`AGENTS.md`, goal 3),
  as smalti-json's Verus proof gates its reader.
- **Decision (2026-11-14, by the goals): the proof's trust list is kept
  in one place, `docs/VERIFICATION.md` ("What it trusts"): the assumed
  specifications of `core` and `alloc` in `src/trusted.rs`, each saying
  no more than the function's documentation, and every function of
  es-regex taken by its contract marked TRUSTED where it is,** because
  a proof is worth no more than what it trusts, and an item that is not
  listed cannot be reviewed or removed.
- **Decision (2026-11-14, by the goals; restated 2026-12-04): a code
  change made for the verifier takes, among the forms Verus accepts, the
  one whose compiled matching code is closest to the code before, judged
  function by function under the default profile and a whole-program one
  (fat LTO, one codegen unit, as the validator that uses the engine builds
  it), and what remains different is recorded** (`METRICS.md`, P1),
  because a proof is not a reason to move a measured loop, and whether a
  remaining difference matters is for a measurement to show: this
  project's benchmark, or an application's under its own rules.
- **Decision (2026-11-14, by the goals): every `count.step()` in the code
  the proof covers is followed by the ghost counter's increment, and a
  step added to a matching loop comes with its increment,** because the
  proven bound counts what the ghost counter counts, and the fuzz target
  counts the `count.step()` calls: the two are the same only while each
  step is mirrored, which is read from the code, not proven (P2).
- **Decision (2026-11-30, by the goals): from P3 on, the proof's gate
  (Decision 2026-11-14) covers the parser as well: `parse.rs`, and the
  functions outside it that its proof verifies (`Error::new`,
  `Error::span`, `CodePointSet::contains`) or takes by contract
  (`unicode::lookup`, `unicode::lookup_lone`, `unicode::id_sets`, whose
  contracts a change must keep true),** because a proof that exists gates
  every later change to the code it covers (`AGENTS.md`, goal 3), and an
  unchecked change to the parser would void the claim that no pattern
  makes compilation's first step panic or run forever.
- **Decision (2026-11-30, the maintainer's): the differential oracle's
  Node.js pin moves from 22.19.0 to 22.22.2, the version already installed
  in the build container,** because its V8 has Unicode 17.0, the engine's
  version, so that the oracle checks the Unicode data instead of excusing
  156 differences, and the installed build was found genuine (its
  signature, header digest and files checked against the pinned packages;
  "Downloads and dependencies"). It had been installed online on
  2026-11-14, outside the offline route this plan sets; the route stands.
- **Decision (2026-11-30, the maintainer's): the repository is published
  as a new public repository from one clean snapshot; the development
  history stays unpublished,** because its commit messages are working
  notes, while the engineering record they carry is in this file,
  `METRICS.md`, `ARCHITECTURE.md` and `docs/`; as smalti-json was
  published.
- **Decision (2026-11-30, the maintainer's): GitHub first; crates.io
  later,** because the engine's API is narrow while E8's opt-ins are
  undecided, and nothing needs it there until the validator that uses it
  is published on crates.io, which refuses a path dependency.
- **Decision (2026-12-02, by the goals): from P3b on, the proof's gate
  (Decisions, 2026-11-14 and 2026-11-30) covers the rest of construction
  as well: lowering (`ir.rs`), the backreference product (`backref.rs`),
  the NFA's construction (`nfa.rs`), the DFA's construction and
  minimisation (`dfa.rs`), the analysis (`analysis.rs`) and L0's sets
  (`literal::CharSet::new`), the lookarounds' plan and its budget
  (`Looks::new`, `Shared`, `look.rs`), the set operations and the Unicode
  decoding (`set.rs`, `unicode/`), `Plan::new`, and `Regex::new`,
  `Regex::with_options` and `Regex::build`; with the functions the proof
  takes by contract there (`into_entries` and `next_entry`, the generated
  tables' readers), whose contracts a change must keep true,** because a
  proof that exists gates every later change to the code it covers
  (`AGENTS.md`, goal 3), and an unchecked change to construction would
  void the claims that no pattern makes compilation panic or run forever
  and that every compiled pattern meets what `is_match` requires.
  `unicode::id_sets`, which the decision of 2026-11-30 took by contract,
  is now proven, and gated as proven code; so is `backref::classify`,
  with `languages` and `Ir::groups`, which this decision first listed as
  taken by contract, since the class check's round (`METRICS.md`, "P3b,
  the class check").
- **Decision (2026-12-02, by the goals): P3b's tree merges into master
  only after a fuzz campaign, without a failure, of the three targets
  that run construction, `parse`, `differential` and `bound`, on that
  tree,** because `AGENTS.md` wants a change to a matcher or the parser
  fuzzed before it merges, and P3b rewrote construction in many small
  places for the verifier (loops for iterator adaptors, matches for slice
  patterns, closures made functions, the product split in two), each
  argued to build the same thing, which the tests check on their patterns
  and fuzzing on generated ones; the proof shows that construction cannot
  panic or run forever, not that it builds the same automata. Only
  60-second smoke runs on one job have been made so far, which replayed
  each target's working corpus without a failure and generated no new
  input.
- **Decision (2026-12-02, the maintainer's): the class check's index with
  no common node is guarded, `first_matched` being asked only of a
  concatenation (`lca_concat && ..`),** because `backref::classify`, which
  the proof takes by its contract, evaluated `backward[a as usize]` when
  the lowest common node `a` of a group and a backreference that names it
  is `NONE`, an index out of range, so a panic, if the two lie under
  different roots, and no input may make the engine panic (`AGENTS.md`,
  goal 2). No parsed pattern is expected to reach it (lowering makes one
  node per syntax node, each taken by its parent), but nothing proves
  that: `Ir::wf` does not say that the IR is one tree. The guard changes
  no verdict, since `first_matched` was only ever read together with
  `lca_concat`, which requires `a != NONE`; it is gated (`tools/verus.sh
  proof`) and fuzzed with the rest of P3b. The class check's own proof,
  which would remove it from the trust list, stays open (a round of its
  own at xhigh), as does the proof that lowering's IR is one tree, which
  P4 needs too. (The class check's proof has since been made, in a
  round of its own: `METRICS.md`, "P3b, the class check".)
- **Decision (2026-12-02, by the goals): the `parse` fuzz target requires
  the flags `m` and `s` to leave a refusal unchanged only where neither
  side is refused by a limit,** because they change what `.`, `^` and `$`
  compile to, and so the work charged against the limits: a limit can
  trip at another span, or another limit first, as two inputs of P3b's
  campaign showed, on master as on P3b (`METRICS.md`, P3b). The syntax
  verdict still may not depend on them. Charging the limits as if the
  flags were absent would bound work the engine does not do.
- **Decision (2026-12-03, by the goals): the NFA's validator refuses a
  set whose intervals touch or reach past U+10FFFF** (`Nfa::check`,
  through `ordered`: each interval low end first and at most U+10FFFF,
  each ending at least two before the next begins), where it asked only
  that they be in order and not overlap, because the DFA's alphabet is
  wrong for a set of touching intervals: the refinement makes an empty
  piece between them and reads the next piece's first code point as its
  class's, and L1 then answers differently from L3 (`METRICS.md`, "P4,
  the DFA against its NFA", finding 1, with the NFA and the strings). A
  validator that accepts an automaton the matcher answers wrongly on
  validates nothing (goal 5), and the proof of the DFA against its NFA
  starts from what the validator establishes (`Nfa::wf`). No pattern is
  expected to make such a set (a `CodePointSet`'s intervals are proven
  apart, and the NFA copies them, which is read from the code, not yet
  proven), and the tests, the suites and the fuzzing corpora's patterns
  build none (`METRICS.md`), so no verdict, error or span of the engine
  changes; the alternative, an alphabet that tolerates touching
  intervals, would change construction for a case that does not arise.
- **Decision (2026-12-03, by the goals): an NFA's language is specified
  by its runs, for every mode the automata have** (`src/lang.rs`:
  `Nfa::accepts` between two boundaries, read in either direction, with
  the lookarounds' rows as a parameter; `Nfa::matches` is the unanchored
  search), and what a simulation holds at a boundary (`Nfa::threads`) is
  derived from it, because the specification has to serve every later
  round of P4 and be read against the pattern's meaning: a run composes
  as the IR's nodes do, which the proof of the NFA against the IR needs,
  and a set of live threads is what a matcher computes, not what a
  pattern means. P4's claims are stated against this specification, and
  it changes only with its reason recorded in `docs/VERIFICATION.md`,
  since a proof against a changed specification proves something else.
  The proof gate covers P4 as it covers P1 to P3b (Decisions,
  2026-11-14, 2026-11-30, 2026-12-02): a change to the DFA's
  construction, its minimisation, its matching loop or the validators
  merges only if `tools/verus.sh proof` verifies it and catches every
  control, P4's 54 included (94 from the second round, which the
  matching loops' gate already covered: 2026-11-14).
- **Decision (2026-12-04, the maintainer's): es-regex is presented as a
  project of its own; json-schema-check, the JSON Schema validator it was
  written for, is named where it is the use case or the source of
  something, and the mentions where it was incidental are generalised,**
  because that validator is to be published as well, so naming it is not
  the concern, while no reader should take es-regex to depend on another
  project's rules, goals or schedule. Kept: the benchmark's workload and
  held-out set, drawn from the validator's sets; the pattern census; the
  integration that motivated the scope (E4); the literal shapes and the
  measurement code taken from it, credited; the pins it set first (the
  JSON-Schema-Test-Suite's commit, the audited bench crates). Generalised:
  the goals and rules phrased as inherited from it, the toolchain moving
  only with its pin (the pin stays 1.98.1, and a move is now a scheduled,
  measured round of this project's own), and the decisions whose outcome
  waited on its rules (2026-11-07 and 2026-11-14, restated above). The
  code that reads a checkout of it (`tools/bench.sh workload`, the
  benchmark's workload tool, `tools/pattern-census`'s `set` mode, the two
  ignored tests that read `ES_REGEX_JSC`) works as before and is described
  as optional. smalti-json's mentions follow the same rule: kept where its
  rules, methods and pins are adopted, as credits. The validator is to be
  published before es-regex or with it, so that these references resolve
  (AGENTS.md's rule that other private projects are not named stands).
- **Decision (2026-12-04, the maintainer's): `bench/src/ecma.rs` and
  `bench/src/translate.rs` are under MIT OR Apache-2.0,** because the
  validator they are copied from and follow carries the same licence, by
  the same author; their headers, `bench/README.md` and
  `THIRD-PARTY-NOTICES.md` say so.
- **Decision (2026-12-04, the maintainer's): the specification text the
  source quotes is used under Ecma International's alternative copyright
  licence,** whose notice and disclaimers `THIRD-PARTY-NOTICES.md`
  reproduces in full from the pinned page (`tools/fetch_spec.sh`), and
  whose statement of what was copied ("material copied from or derived
  from ECMAScript® 2026 Language Specification", with Ecma's copyright)
  stands at the head of `src/reference.rs` and at the end of
  `src/parse.rs`, which quotes the early-error rules, because the licence
  permits derivative works on those three conditions. Comments only, and
  at the end of the parser so that no line of compiled code moves: the
  compiled library is unchanged.
- **Decision (2026-12-04, delegated by the maintainer, by the goals): the
  first release is 0.1.0, on GitHub at
  `https://github.com/quectosecond/es-regex`, with `publish = false` kept
  until crates.io, a decision of its own,** and the manifest gains
  `repository`; five keywords (`regex`, `ecmascript`, `javascript`,
  `json-schema`, `no-std`: the dialect under both its names, since it is
  searched for as JavaScript's, the use and the build, `regexp` left out
  as `regex`'s duplicate); two categories (`text-processing`, `no-std`);
  and an `include` list after smalti-json's (the source, the licences and
  notices, the security policy, and the user documents the README links
  to). **No `rust-version` is declared until a build has checked it:** the
  source needs 1.82 at least (`Option::is_none_or`) and no release below
  1.98.1 has built it, so CI's draft has a job on 1.82 and the field is
  added once that job passes, because a declared minimum is a promise.
- **Decision (2026-12-04, the maintainer's): the public tree names the
  benchmark machines (Zen 3, the Odroid N2) and nothing else of the
  maintainer's machine,** because that setup is private and nothing needs
  it to be reproduced. The downloads' network route and the command
  that took it, the build container's name and mount, the lock's place in another project's checkout and the
  recipe that installed Node.js's packages are out of the tree and the
  record, which describes the method instead (on the host, offline in the
  build container, under the machine lock). `tools/bench.sh`,
  `tools/fuzz.sh`, `tools/verus.sh` and `tools/fetch_node.sh` go through
  `tools/runner.sh`, which reads `ES_REGEX_CONTAINER` (a podman container
  to run in), `ES_REGEX_MOUNT` (what it mounts, and where) and `LOCK`
  (the machine lock), all optional: unset, builds run on the machine
  under a lock in the main checkout; set, every command runs as before.
  `tools/fetch_node.sh` stays, generalised, as smalti-json keeps its
  `tools/fetch_cross.sh`: one way to install the pinned Node.js offline
  into a Fedora 43 build container, its `install` refused without one.
- **Decision (2026-12-04, delegated by the maintainer, by the goals): the
  API review that Decision 2026-11-08 requires before any release is done,
  and the API stands as it is, its documentation corrected.** The API is
  `Regex` (`new`, `with_options`, `is_match`), `Options`, `Error`,
  `ErrorKind`, `AnnexB` and `Backreference`; `Rungs` and `Reference`
  exist only under the fuzzing and reference cfgs, hidden. What keeps
  later growth compatible was in place: `#[non_exhaustive]` on `Options`,
  `ErrorKind`, `AnnexB` and `Backreference` since E1, `#[must_use]` on
  `is_match` and every accessor, `Send`, `Sync`, `Clone` and `Debug` on
  every public type, `Display` and `core::error::Error` on `Error`.
  Changed, in documentation and one test, with no signature and no
  compiled code moved: `Error::span` no longer speaks of a flag reported
  at 0 (no flag has raised an error since E1's not-yet kinds went; a
  pattern over `max_pattern_len` spans `0..0`, an automaton's failure the
  whole pattern); `Options` and the crate documentation say that over the
  DFA's two budgets a pattern goes to the NFA simulation rather than
  being refused; `ErrorKind::is_limit` says it covers the engine's `u32`
  indices too, which no option lifts; `Regex::new` and
  `Regex::with_options` gain a `# Panics` section, restating
  `docs/VERIFICATION.md` (the proof's model of allocation does not see a
  capacity overflow); the cfg-gated re-exports say that no semver promise
  covers them; and the auto-trait test checks `UnwindSafe` and
  `RefUnwindSafe` as well, and `ErrorKind`. Kept, each for its reason:
  `Options`' public fields under `#[non_exhaustive]`, with no builder
  (construction is proven on every `Options`, so setters would check
  nothing; every caller builds from `Options::new()` and sets fields; a
  builder can come later without a break; the fields' types are now a
  commitment); no `Hash` on the error types or `Options` (an addition is
  compatible later, and each of these types is in the proof, so it waits
  for a gate run); the enums' variants without `#[non_exhaustive]` (it
  would stop other crates building `ErrorKind::Backreference(..)`, as the
  crate's own example does, and `ErrorKind` is built in verified code);
  `ErrorKind: Copy`, so that a later payload is `Copy` too; no
  `#[must_use]` on `new` and `with_options`, whose `Result` has it
  (clippy's `double_must_use`); no `Display`, `FromStr` or `as_str` on
  `Regex`, each compatible later; `Regex`'s `Debug` output unchanged, as
  the benchmark reads it. Because the goals ask for the smallest change
  that keeps evolution compatible, and a change to a type the proof reads
  waits for the proof's gate.

## Open questions (the maintainer's to decide)

None. Publication on GitHub was approved on 2026-12-23 ("Publication");
crates.io comes later. The last other, P3b's class-check index, was settled
on 2026-12-02 (Decisions).

Answered on 2026-11-07 (Decisions): 1, the name (es-regex); 2,
the licence (MIT OR Apache-2.0); 3, the design (approved, SIMD to be
considered); 4, the semantic scope (approved); 5, the Unicode version
(17.0.0 with test262); 6, the downloads and crate trees (approved, fetched
on the host, D6 not now, D4 as Node.js installed offline); 7, the measurement
design (approved).
