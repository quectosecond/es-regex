# es-regex

An ECMA-262 regular-expression engine for Rust, written for JSON Schema's
`pattern` and `patternProperties`. It answers one question, whether a
pattern matches somewhere in a string, with ECMAScript's `u`-flag syntax
and semantics at the 2026 edition (ES2026) and Unicode 17.0.0, and it
matches every pattern it accepts within a stated worst-case bound.

**How it was built.** The code, its proofs and the record of how they
were made were largely produced by AI agents (Anthropic's Claude),
directed by the maintainer, who set the goals and the rules and decided
what was kept. This repository starts from a snapshot of that work; the
record of how it was built is in [`PLAN.md`](PLAN.md),
[`METRICS.md`](METRICS.md) and [`docs/`](docs/README.md).

- **No `unsafe`, no dependencies.** `src/lib.rs` sets
  `#![forbid(unsafe_code)]` for every build but the proof verifier's, and
  the crate has no dependencies, so the only `unsafe` code in a build is in
  Rust's own `core` and `alloc`.
- **`no_std`**, needing only `alloc`.
- **A bound for every accepted pattern,** with no step budget or timeout:
  at most 4·(k + 1)·(E + 1)·(n + 1) steps on a string of n code points, for
  a pattern of expanded size E with k lookarounds. A pattern the bound
  cannot cover is refused when it is compiled, with the reason
  ([The worst case](#the-worst-case)).
- **Part of it is machine-checked.** Verus proves, on a stated trust list,
  that compiling any pattern and matching any string cannot panic,
  overflow or run forever, that each matcher stays within its share of the
  bound, and that where the engine answers with its DFA or its NFA
  simulation, the answer is whether the pattern's NFA matches. That the
  NFA means what the pattern means, and so agreement with ECMA-262, is not
  proven; it rests on the tests ([What is proven](#what-is-proven)).
- **Tested** against test262's RegExp tests that need no JavaScript host,
  the JSON-Schema-Test-Suite, a transcription of ECMA-262's pattern
  semantics, V8 through Node.js, and coverage-guided fuzzing
  ([Testing](#testing)).

Version 0.1.0, released on GitHub only: the crate is not on crates.io yet,
so a project depends on it by its git address (below). Before 1.0, a
minor version may change the API.

## Why

JSON Schema asks for ECMA-262 regular expressions with the `u` flag,
matched anywhere in the string. Validators differ in how they do it: some
translate patterns into another engine's dialect, which changes the
meaning of some and refuses others, and some match them by backtracking
under a step limit or a timeout, which makes a verdict depend on the
limit ([`docs/PRIOR-ART.md`](docs/PRIOR-ART.md), a review of 2026-11-07).
es-regex implements ECMA-262's syntax and semantics directly, and keeps
one stated bound for every pattern it accepts, refusing the rest when they
are compiled. It was built as the pattern engine of a JSON Schema
validator, json-schema-check, where a pattern is compiled once and matched
against many short strings.

## Getting started

```toml
[dependencies]
es-regex = { git = "https://github.com/quectosecond/es-regex", tag = "v0.1.0" }
```

```rust
use es_regex::{Backreference, ErrorKind, Options, Regex};

fn main() -> Result<(), es_regex::Error> {
    // A JSON Schema `pattern`: matched anywhere in the string, in `u` mode.
    let id = Regex::new(r"^[a-z][a-z0-9_]*$")?;
    assert!(id.is_match("user_id"));
    assert!(!id.is_match("User-Id"));

    // Lookarounds and Unicode property escapes.
    let password = Regex::new(r"^(?=.*\d)(?=.*\p{Lu})\S{8,}$")?;
    assert!(password.is_match("Passw0rd!"));
    assert!(!password.is_match("password1"));

    // A backreference of the bounded class.
    let quoted = Regex::new(r#"^(['"])[^'"]*\1$"#)?;
    assert!(quoted.is_match("'single'"));
    assert!(!quoted.is_match("'mixed\""));

    // ECMAScript's `i`, `m` and `s` flags, for callers other than JSON Schema.
    let mut options = Options::new();
    options.ignore_case = true;
    let k = Regex::with_options("^k$", &options)?;
    assert!(k.is_match("K") && k.is_match("\u{212A}")); // KELVIN SIGN

    // A refusal names the rule broken, and where.
    let e = Regex::new("a{").unwrap_err(); // a lone `{`: valid only without `u`
    assert!(e.kind().is_annex_b());
    assert_eq!(e.span(), 1..2);
    let e = Regex::new(r"^(?:(a)|b)*\1$").unwrap_err();
    assert_eq!(
        e.kind(),
        ErrorKind::Backreference(Backreference::GroupInQuantifier)
    );
    Ok(())
}
```

The same example is the crate documentation's, where it runs as a test.
The API is small: `Regex::new` and `Regex::with_options` compile a
pattern, `Regex::is_match` matches it, `Options` holds the flags and the
limits, and `Error` says why a pattern was refused: its `ErrorKind` names
the grammar rule, early error, limit or backreference condition, and its
span the bytes of the pattern at fault. A compiled `Regex` is immutable,
`Send`, `Sync` and `Clone`, with no cache and no lock, so one value can
serve every thread.

## The worst case

On a string of n code points, `Regex::is_match` takes at most
**4·(k + 1)·(E + 1)·(n + 1)** steps, and at most (k + 1)·(n + 1) table
steps when every pass runs on a DFA, where:
- **E** is the pattern's expanded size: every node counted, each counted
  repetition's body as many times as its largest finite bound, through
  every level of nesting. It is at most `Options::max_expanded_size`,
  100,000 by default. For a pattern with backreferences, E is the expanded
  size of the regular pattern it is rewritten into (below), at most
  `Options::max_backref_product` as well, also 100,000 by default.
- **k** is the number of lookarounds, counted before counted repetitions
  are expanded, at most `Options::max_lookarounds`, 64 by default.

No matcher backtracks, so the bound comes from construction, not from a
step budget or a timeout, and no call gives up undecided. A call's
scratch is O(E) words and k·(n + 1) bits. What the bound cannot cover is
refused when the pattern is compiled: a backreference outside the bounded
class, with the condition it fails, and a pattern over a limit of
`Options`, with the limit's name. By design, compilation's time and
memory are bounded through the same limits, each checked as the running
count it bounds passes it; the tests and fuzzing check this, the proof
does not. The defaults suit untrusted patterns; a caller whose patterns
are trusted can raise them.

How it is known: each matcher's share of the bound is proven (P2, below);
that the shares add up over a pattern's lookaround passes is argued from
the code, not proven; and the tests and the fuzz target `bound` count the
steps of whole calls against it, on adversarial patterns and strings
among others. It is a bound, not a promise of speed: near the caps, E·n
can still be large.

How a pattern is matched: once, when it is compiled, it gets the cheapest
matcher that applies: string operations for a literal shape, else a DFA
built within a budget of states and bytes, one table step per code point,
else a simulation of its NFA, which always fits. Each lookaround is one
more linear pass over the string, innermost first, recording its truth at
every boundary for the passes that read it, after Mamouras and
Chattopadhyay, and Barrière and Pit-Claudel. A pattern with
backreferences of the bounded class is rewritten into a regular pattern
that spells out each group's possible values where a backreference reads
them, and matched as above. [`ARCHITECTURE.md`](ARCHITECTURE.md) sets out
the design and the alternatives set aside.

## What is proven

The proof is in place in `src/`, behind a cfg that only the Verus
verifier sets, so a normal build compiles none of it. It is checked with
Verus 0.2026.10.04.426d8b0 and Z3 4.16.0 on rustc 1.98.1, and every
proof has controls, broken copies of the code that the verifier must
reject. In order:
- **P1, the matchers.** `Regex::is_match` cannot panic, cannot overflow,
  and terminates, on every string, for every pattern `Regex::new` and
  `Regex::with_options` compile.
- **P2, the step bound.** Each matcher stays within its bound: the NFA
  simulation within 4·(E + 1)·(n + 1) steps, a DFA within n + 1 table
  steps, each NFA within 2·E instructions.
- **P3, the parser,** and **P3b, the rest of compilation.**
  `Regex::new` and `Regex::with_options` return a `Regex` or an `Error`
  on every pattern and every `Options` without a panic or an overflow, and
  every `Regex` they return meets what `is_match` requires.
- **P4, the answers of the two automata.** Where `is_match` answers with
  the DFA (a pattern without lookarounds whose DFA fits the budget) or
  with the NFA simulation (one whose DFA does not), its answer on every
  string is whether the pattern's NFA matches somewhere in it, the NFA's
  language being specified on its own terms (`src/lang.rs`). The NFA
  simulation's other entries, which patterns with lookarounds use (a pass
  in either direction, a search that reads lookaround rows), are proven
  against the same specification for whatever rows they are given; the
  answer of a pattern with lookarounds as a whole is not (below).

"Cannot overflow" means no arithmetic overflow, checked as a debug build
checks it, on any target whose `usize` has at least 32 bits. Allocation is
modelled as always succeeding: an allocation that fails aborts, and the
model does not see a vector's capacity passing `isize::MAX` bytes, which
is a panic.

**What is not proven:**
- that the NFA means what the pattern means, and so that any verdict is
  ECMA-262's: the NFA against the pattern and the pattern against the
  specification are later rungs; the tests are the evidence today;
- the answers of the literal shapes, and of patterns with lookarounds as a
  whole (the passes' driver, its shortcut, and the DFAs of the passes);
- the parser's verdicts: that it accepts exactly ECMA-262's `u`-mode
  grammar with its early errors;
- the Unicode tables' contents, which the proof reads through trusted
  functions (the table generator checks them against the Unicode files,
  and test262 against its own lists);
- the bound of a whole call, whose parts are proven (above);
- that compilation's memory stays within the limits;
- the code compiled only for the tests and the fuzzing.

The proof trusts Verus and Z3, vstd's specifications of `core` and
`alloc`, a list of further specifications in `src/trusted.rs`, each saying
no more than the documentation of `core` or `alloc`, and some functions of
es-regex taken by their contracts, each marked where it is (among them the
readers of the generated Unicode tables). [`docs/VERIFICATION.md`](docs/VERIFICATION.md)
states every claim, the full trust list and the controls, and how to run
the proof. CI does not run it.

## Scope

- **ECMA-262 2026's pattern grammar in `u` mode,** with its early errors.
  Syntax that Annex B allows only without `u` (`\a`, a lone `{`, `\p`
  without braces, legacy octal escapes and the like) is refused, with an
  error that says the syntax is valid only without `u`.
- **Unicode 17.0.0:** `\p{...}` and `\P{...}` with every property, value
  and alias that ECMA-262 accepts, and case-insensitive matching by simple
  case folding, as `u` mode specifies.
- **Flags:** JSON Schema has none, but `Options` offers ECMAScript's `i`,
  `m` and `s`, and patterns may use modifiers such as `(?i:...)` and
  `(?-m:...)`.
- **Lookarounds** of all four kinds, nested to any depth, and named
  groups, with duplicate names in different alternatives.
- **Backreferences in a bounded class.** A backreference that can read a
  group is accepted when it is inside no lookaround and every group it can
  read is inside no lookaround and no quantifier but `?`, `{0,1}`, `{0}`
  and `{1}`, and matches finitely many strings (at most
  `Options::max_backref_values`, 1,024 by default; so `(.)\1` is refused).
  A backreference that can read no group (a forward reference, one inside
  its own group, one from another alternative) matches the empty string
  and is accepted anywhere. Any other is refused with the condition it
  fails. Each condition keeps the answer within reach of a finite
  automaton; outside the class, ECMAScript's capture reset, its empty
  check or a lookaround's atomicity can decide the answer, and
  backreferences in general make matching NP-hard
  ([`ARCHITECTURE.md`](ARCHITECTURE.md), "Backreferences").
- **A lone surrogate escape** such as `\uD800` is accepted and matches
  nothing, since a `&str` holds no surrogate.
- **Not supported:** the mode without `u` (over UTF-16 code units),
  captures and match positions (no `find`), and the `v` flag, which may
  come later as an opt-in.

[`PLAN.md`](PLAN.md), "Semantics", gives each choice its reason.

## Testing

- **test262** at commit `e4fbf57`, whose generated tests state Unicode
  17.0.0: every RegExp test that can be decided without a JavaScript host
  and lies in the scope above. Syntax: 4,514 of its 4,520 cases decided,
  all passing, the other 6 refused by the limit on a backreferenced group's
  values. Property escapes: the 448 generated files in `u` mode (21 more
  need `v`), all passing, each listed property compared with the engine's
  set at every code point. Matching: 769 assertions decided,
  all passing; 48 more refused, 40 as backreferences outside the class and
  8 by a limit. The files out of scope are counted by reason (1,299
  without `u`, 197 with `v`, and others), and every count is pinned, so
  that a harness that decides fewer cases fails.
- **The JSON-Schema-Test-Suite** at commit `245a45a`: every pattern of the
  drafts 7, 2019-09 and 2020-12 compiles, every verdict of the `pattern`
  keyword agrees, and the `format: "regex"` cases (12 valid and 12 invalid
  per draft) are decided as the suite says.
- **A reference matcher**, compiled only for the tests: ECMA-262's pattern
  semantics (§22.2.2) transcribed step by step, backtracking and
  exponential, run on short strings. Every matcher is compared with it on
  generated patterns, lookarounds and backreferences included, and it is
  the check of the premise the fast paths rest on: that without a
  backreference, whether a pattern matches does not depend on
  ECMAScript's backtracking order.
- **V8,** through Node.js 22.22.2 (V8 12.4, ICU 78.2, Unicode 17.0), out of
  process: syntax verdicts and the match verdicts of every matcher and of
  the reference, on generated patterns and on test262's, and every
  property value's code points, on a sample of code points. Every
  disagreement fails the test unless it is listed with its reason in
  [`tests/node/`](tests/node/): today, V8 starting a match
  between the two halves of a surrogate pair, which the specification
  never does under `u`, and V8 refusing the Script value
  `Katakana_Or_Hiragana`, which the specification accepts.
- **The step bound:** adversarial patterns and strings, with every step
  counted against the bound.
- **Fuzzing,** coverage-guided with libFuzzer, in [`fuzz/`](fuzz/README.md):
  the parser, the matchers against each other and against the reference
  matcher, and the step bound, on patterns from a generator of the
  project's own.

The data sets are downloaded by the scripts in `tools/`, pinned by
SHA-256, and never committed; without them the tests that need them print
a note and pass, and `ES_REGEX_REQUIRE_DATA=1` (and `ES_REGEX_REQUIRE_NODE=1`
for Node.js) makes their absence a failure.

```bash
cargo test --release
cargo clippy --release --all-targets
cargo build --lib --release --target thumbv7em-none-eabi   # no_std
```

The crate is built and tested with Rust 1.98.1 (`rust-toolchain.toml`) on
x86-64 Linux; `no_std` is checked by building for `thumbv7em-none-eabi`
(compiled, not run).

<!-- PLAN.md, "Publication": a minimum supported Rust version is stated
here, and `rust-version` set, once CI's job on 1.82 has passed. -->

## Speed

Measured on is-match calls over 37,704 pairs of a pattern and a string:
the 742 tuning and 235 held-out patterns of a JSON Schema validator's
benchmark sets, each against up to 64 strings from its schemas'
instances, and SchemaStore's 39 lookahead patterns with strings from their
schemas' test instances. es-regex's compiled library as released (the
development tree `a887603`, 2026-12-05), built with rustc 1.98.1 (fat LTO,
one codegen unit, no `target-cpu`), against `regex` 1.13.1, regex-lite
0.1.9 (on patterns translated to its syntax), fancy-regex 0.19.2, regress
0.12.0 and perex 0.1.18 in the same binary, on a Ryzen 9 5950X (Zen 3) and
the Cortex-A73 and Cortex-A53 cores of an Odroid N2, each binary timed in
12 interleaved processes.

es-regex's time per call over the other engine's, as a geometric mean
averaged per source schema (in brackets, every pattern counted once):

| patterns | against | Zen 3 | Cortex-A73 | Cortex-A53 |
|---|---|---|---|---|
| 742 tuning | `regex` | 0.50 (0.58) | 0.60 (0.70) | 0.48 (0.60) |
| 235 held-out, never used for tuning | `regex` | 0.57 (0.58) | 0.68 (0.68) | 0.54 (0.55) |
| 39 lookahead, which `regex` cannot compile | fancy-regex | 0.37 (0.87) | 0.40 (0.98) | 0.33 (0.81) |

It is not faster on every pattern. Beyond each pattern's run-to-run noise
(up to 10% at the 90th percentile on Zen 3, about 1% on the N2), 71, 147
and 120 of the 742 tuning patterns and 37, 57 and 45 of the 235 held-out
patterns are slower than with `regex`, on the three cores in that order.
Most are short literal alternations and short unanchored patterns, at up
to 4.8 times `regex`'s time. A few are slower by much more: a URL pattern
with a `{1,256}` repetition (41 to 58 times), an unanchored pattern over
strings of up to 3,933 bytes (9 to 18 times), and one 46,277-character
case-insensitive alternation, too large for the DFA's default budget, at
700 to 1,040 times (12 to 91 µs a call). 15 of the 39 lookahead patterns
are slower than with fancy-regex, by up to 6.9 times. The figures are for
the default code layout; a second, with every function aligned to 64
bytes, is within 2.5%. The method, every table and the noise:
[`METRICS.md`](METRICS.md), round 2.

## Safety

Patterns and strings are treated as untrusted input. The default build
compiles no `unsafe` code: `#![forbid(unsafe_code)]` is checked by the
compiler, and no `allow` inside the crate can lift it. Only the Verus
verifier, through a cfg of its own, relaxes it to `deny`, for its trusted
specifications of `core` and `alloc` in `src/trusted.rs`, which no other
build compiles. With no dependencies, the only `unsafe` code in a build is
in Rust's `core` and `alloc`. What this does not cover: memory safety says
nothing about whether verdicts are right. That rests on the tests; the
proof above shows two of the matchers faithful to the pattern's NFA, not
the NFA faithful to the pattern.

To report a vulnerability, see [`SECURITY.md`](SECURITY.md).

## Licence

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE)
or the [MIT licence](LICENSE-MIT), at your option. Contributions are
accepted under the same terms. The Unicode data in
`src/unicode/tables.rs`, generated from the Unicode Character Database
17.0.0 by `tools/ucd-gen`, is also under the
[Unicode License v3](LICENSE-UNICODE), so the crate's licence expression is
`(MIT OR Apache-2.0) AND Unicode-3.0`.
[`THIRD-PARTY-NOTICES.md`](THIRD-PARTY-NOTICES.md) lists what comes from
elsewhere and under which terms.

## Credits

The library takes ideas from other work, not code. Lookarounds are
matched as one linear pass each after Mamouras and Chattopadhyay (POPL
2024) and Barrière and Pit-Claudel (PLDI 2024); the premise that, without
backreferences, whether a pattern matches does not depend on ECMAScript's
backtracking order follows Moseley et al. (PLDI 2023), who prove it for
.NET's patterns without lookarounds or backreferences; the
NFA simulation is Thompson's construction; the DFA is minimised by Valmari
and Lehtinen's partition refinement. The proof follows smalti-json's use
of Verus, in place, and Linden (Barrière, Deng and Pit-Claudel, POPL 2026)
and Warblre (ICFP 2024) are the blueprint for its later rungs. perex,
corvus-regex-ecma262 and resharp are the nearest Rust engines.
[`docs/PRIOR-ART.md`](docs/PRIOR-ART.md) reviews this work and more, with
sources, and says which claims es-regex can and cannot make. The tests
rest on test262 (Ecma International's TC39), whose property-escape tests
are generated by Mathias Bynens's unicode-property-escapes-tests, on the
JSON-Schema-Test-Suite, on the Unicode Character Database, and on V8; the
pattern census on SchemaStore's catalogue.

## Further reading

[`docs/README.md`](docs/README.md) says which documents are for users of
the library and which are the project's working record.
- [`ARCHITECTURE.md`](ARCHITECTURE.md): the design, the worst-case
  guarantee and its limits, and the alternatives set aside.
- [`docs/VERIFICATION.md`](docs/VERIFICATION.md): what is proven, what is
  not, what the proof trusts, its controls, and how to run it.
- [`docs/PRIOR-ART.md`](docs/PRIOR-ART.md): the literature review, with the
  claims es-regex can and cannot make.
- [`PLAN.md`](PLAN.md): the scope and its reasons, the stages, the
  decisions in force.
- [`METRICS.md`](METRICS.md): every measured round and every proof round.
- [`fuzz/README.md`](fuzz/README.md), [`bench/README.md`](bench/README.md):
  the fuzzing crate and the benchmark harness.
