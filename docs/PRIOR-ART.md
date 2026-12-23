# Prior art: how to match ECMAScript patterns in linear time is published; doing it in safe Rust, immutable, bounded by construction and proven is not

*Literature review, 2026-11-07, before any engine code (the project's first
commits hold only its rules and a census tool). Six research agents (AI
models working for the project, each briefed on one area) covered
linear-time ECMAScript matching and its semantics; derivatives, counting and
ReDoS; automata engineering and SWAR; verified regex semantics and engines;
related fields, Unicode data and the `v` flag; and prior engines with the way
JSON Schema validators handle `pattern`. A seventh note counts what real
schemas use. Their sourced notes are in [`docs/prior-art/`](prior-art/),
dated working notes, not maintained; claims below link to primary sources
where the notes read them, and the notes give the provenance of each. The
plan built from this review is [`PLAN.md`](../PLAN.md), the design
[`ARCHITECTURE.md`](../ARCHITECTURE.md). The project took the name es-regex
on 2026-11-07, after the notes were written; they use its working name,
ecma-regex, which was taken on crates.io.*

**Verdict (2026-11-07).** Every algorithm the engine needs is published.
Patterns without backreferences, lookarounds included, can be matched in
O(|r|·n) time, |r| the pattern's size with counted repetitions expanded
([Mamouras & Chattopadhyay, POPL 2024](https://doi.org/10.1145/3632934);
[Barrière & Pit-Claudel, PLDI 2024](https://doi.org/10.1145/3656431)). For
such patterns, whether a pattern matches at all should not depend on
ECMAScript's backtracking priorities: Moseley et al. prove it for .NET's
class without lookarounds or backreferences
([PLDI 2023, §3.3](https://doi.org/10.1145/3591262)), and for ECMAScript it
is a well-supported premise, not a published theorem, so a yes-or-no engine
can be a plain automaton that tests the premise rather than assumes it.
Patterns with backreferences have no bound polynomial with a fixed
exponent: matching is NP-hard (Aho 1990), the best known algorithm takes
O(n^(2k+1)·m) for k referenced groups, and with JavaScript's atomic
lookarounds the problem is PSPACE-hard
([Deng, Barrière & Pit-Claudel, arXiv 2603.26139, 2026](https://arxiv.org/abs/2603.26139),
a preprint).
The field moved fast in 2026: **perex** is already a `no_std`,
`#![forbid(unsafe_code)]`, zero-dependency ECMAScript engine
([perex 0.1.18](https://github.com/PerryTS/perex), MIT AND Unicode-3.0,
first published 2026-09-12; checked on crates.io and in its `lib.rs` for
this review), **corvus-regex-ecma262** claims linear time for
backreference-free patterns by memoised backtracking, its memo taken into
use after 64 steps at a position
([design](https://raw.githubusercontent.com/corvus-dotnet/corvus-regex-ecma262-rs/main/docs/design.md),
self-reported; two dependencies, and 25 `unsafe` occurrences in the one SIMD
file scanned), and **Linden** proves a PikeVM correct against Warblre's
semantics in Rocq
([Barrière, Deng & Pit-Claudel, POPL 2026](https://doi.org/10.1145/3776710)),
its repository adding, after the paper, step bounds for that PikeVM and for
a memoised backtracker ([Linden](https://github.com/LindenRegex/Linden)).
So "the first safe ECMAScript engine in Rust" is not available as a claim.
What no one has published, as far as this search reached, is the
combination this project is for: **every accepted pattern bounded by
construction rather than by a step budget, a compiled pattern that is
immutable and shareable across threads with no per-call cache, a design
tuned to JSON Schema's short, anchored strings, and machine-checked
properties of the executable matcher.** That is worth building, and the
novelty is again the combination and its evidence, not a mechanism.

## The theory: everything but backreferences is linear

- **Lookarounds.** Mamouras and Chattopadhyay compute, for each lookaround,
  its truth value at every position of the string by a separate automaton
  pass, then run the main automaton reading those values: O(m·n) time under a
  set semantics in which a lookaround is a zero-width condition
  ([POPL 2024](https://doi.org/10.1145/3632934)); a Coq-verified version
  followed ([Chattopadhyay, Li & Mamouras, CPP 2025](https://popl25.sigplan.org/details/CPP-2025-papers/14/Verified-and-Efficient-Matching-of-Regular-Expressions-with-Lookaround),
  leftmost-longest semantics, not JavaScript's). Barrière and Pit-Claudel do
  the same for JavaScript's exact semantics, captures and priorities
  included, in O(|r|·n) plus an O(|r|·n) oracle table, and three of their
  algorithms went into V8's linear engine
  ([PLDI 2024](https://doi.org/10.1145/3656431); prototype RegElk, MIT).
  Compiling lookarounds into one DFA instead can cost doubly exponential
  size (Mamouras & Chattopadhyay, §1).
- **Backreferences.** NP-hard in general; with k referenced groups the known
  upper bound is O(n^(2k+1)·m), and conditional lower bounds of n^(2k−ε) were
  shown in 2026 ([Nogami, Nakamura & Terauchi, arXiv 2601.03020](https://arxiv.org/abs/2601.03020);
  [Kumabe & Uezato, arXiv 2605.07289](https://arxiv.org/abs/2605.07289)).
  Even one group has an n^(2−ε) lower bound; the best known for it is
  O(n²·m) ([Bille, Gørtz & Jessen, arXiv 2609.16914](https://arxiv.org/abs/2609.16914)).
  Nogami et al. and Bille et al. are 2026 preprints; Kumabe and Uezato
  appeared at ICALP 2026. With lookarounds the problem is PSPACE-hard, and
  PSPACE-complete under the preprint's conditions on counted quantifiers
  ([Deng et al. 2026](https://arxiv.org/abs/2603.26139)).
- **Is-match should ignore priority when no backreference exists.** "The
  existence of a match ... is independent of backtracking semantics", proved
  for .NET's class without lookarounds or backreferences
  ([Moseley et al., §3.3](https://doi.org/10.1145/3591262)). For ECMAScript,
  the empty check, the capture reset and lookaround atomicity change which
  match is found first, not whether one exists, as long as the pattern has
  no backreference. With one, they decide the answer: the order inside a
  lookahead (`^(?=(a|ab))\1b$` matches `ab`, `^(?=(ab|a))\1b$` does not;
  worked by hand in [verified_regex.md](prior-art/verified_regex.md), §6),
  the capture reset (`^(?:(a)|b)*\1$` matches `ab`) and the empty check
  (`^(?:(b)|)*\1$` does not match `b`), both checked by hand against
  ECMA-262's RepeatMatcher for this review. No source states the
  backreference-free case as a theorem for ECMAScript; Mamouras and
  Chattopadhyay's set semantics and Linden's boolean semantics are the
  nearest ([ecmascript note, §5](prior-art/ecmascript_linear_time_and_semantics.md)).
- **Counting.** Counted repetition is the known weakness of every automaton
  engine: generated attack texts ran 100x above average on 1,016 regexes in
  Rust `regex` and 742 in RE2
  ([Turoňová et al., USENIX Security 2022](https://www.usenix.org/conference/usenixsecurity22/presentation/turonova)).
  Every surveyed linear engine caps the expanded size at compile time (RE2 refuses
  counts above 1,000, Rust fails at its `size_limit`, .NET refuses an
  estimated size above 10,000). Counting-set automata
  match synchronising counting in time independent of the bounds
  ([Holík et al., FoSSaCS 2023](https://arxiv.org/abs/2301.12851)), not yet
  inside derivatives (RE#, §7).

## Derivatives are a construction method, not a guarantee here

.NET's NonBacktracking engine and RE# build lazy DFAs whose states are
regex terms, simplified by similarity rules
([Owens, Reppy & Turon, JFP 2009](https://doi.org/10.1017/S0956796808007090);
[Moseley et al. 2023](https://doi.org/10.1145/3591262);
[Varatalu, Veanes & Ernits, POPL 2025](https://doi.org/10.1145/3704837)).
RE# handles intersection and complement natively, but its lookarounds are
restricted to the edges of a match, unnested; its 2026 Rust rewrite,
[resharp](https://github.com/ieviev/resharp) (MIT, with dependencies on
`regex-syntax` and `rustc-hash`), still rejects nested lookarounds and
lookarounds under a star, and its semantics is leftmost-longest with `\w`
narrowed by default. For fully anchored patterns whose lookaheads lead,
`^(?=X)(?=Y)B$` is exactly an intersection, which derivatives handle; JSON
Schema's other lookaround shapes need the oracle method. Antimirov's partial
derivatives have a linear state bound on paper, but the best mechanised size
bound found, for the bit-coded derivatives of POSIX lexing, is finite and not
polynomial ([Tan & Urban, ITP 2023](https://doi.org/10.4230/LIPIcs.ITP.2023.27)),
so derivatives do not shorten a proof of the time bound. Interning terms needs a
map; `alloc` has no `HashMap`, and an unseeded fast hash of
attacker-chosen terms invites collisions
([derivatives note, §10](prior-art/derivatives_counting_redos.md)).

## Short anchored strings reward immutable automata with no set-up

- **The fixed cost per call is a large share of the competitor's time.** In a 2026
  table, `regex` takes 22.6 to 34.6 ns per `is_match` on three anchored
  validation patterns and 18.05 ns on `^$` alone (fancy-regex 14.29, pcre2
  18.56), against 2.76 ns for resharp's `^$`
  ([resharp README](https://github.com/ieviev/resharp), Ryzen 7 5800X,
  inputs unstated, self-reported). Replacing `regex`'s cache-pool mutex with a
  spin lock once cut a short anchored match from 77 to 56 ns
  ([rust-lang/regex#188](https://github.com/rust-lang/regex/issues/188), 2016).
  A fully built DFA needs no mutable cache at search time
  ([Gallant, "Regex engine internals as a library", 2023](https://burntsushi.net/regex-internals/)).
- **`regex` is tuned for long haystacks.** It skips literal extraction for
  start-anchored patterns, keeps its full DFA off by default and capped at 30
  NFA states and 40 KiB, gives up its lazy DFA after 3 cache clears below 10
  bytes per state, and uses `unsafe` for bounds-check elision in its DFA
  loops, "consistent 5-10%" on some workloads (regex-automata sources and
  README, in the [automata note, §1](prior-art/automata_engineering.md)).
  Its literal optimisations returned non-leftmost matches until 1.13.1
  (2026-07-15; [rust-lang/regex#1354](https://github.com/rust-lang/regex/pull/1354)).
- **Hyperscan runs a DFA whenever one fits** (up to 16,384 states) and falls
  back to a bit-parallel Glushkov NFA of at most 512 states, stepped by shift
  masks plus per-state exceptions
  ([Wang et al., NSDI 2019](https://www.usenix.org/system/files/nsdi19-wang-xiang.pdf)).
- **Small DFAs run fastest as shift-based DFAs:** each byte selects a 64-bit
  row and the next state is a shift of it, up to 10 states, about one byte a
  cycle on Zen 3 and 4-5x a table DFA
  ([Vognsen, gist](https://gist.github.com/pervognsen/218ea17743e1442e59bb60d29b1aa725),
  self-reported, no licence). Shift-And costs a load, a shift, an OR and an
  AND per character, and its 2024 extensions cover self-loops and bounded
  optional runs ([Le Glaunec, Kong & Mamouras, OOPSLA 2024](https://doi.org/10.1145/3689771)).
  No source measures a `u64` position automaton against a small DFA on 5 to
  60 bytes.
- **Bitstreams.** Parabix advances markers through a run of a class with one
  addition ([Cameron et al., PACT 2014](https://doi.org/10.1145/2628071.2628079));
  for a string of at most 64 characters, a whole bitstream is one `u64`, and a
  lookaround's per-position truth values are one `u64` too.
- **SWAR, not SIMD, on stable safe Rust.** `std::simd` is nightly; the
  fastest short-string tricks read past the end of a zero-padded buffer,
  which a safe `&str` API cannot, and without over-reading Lemire measured
  about 7 ns against 1 to 3 ns
  ([Lemire 2022](https://lemire.me/blog/2022/12/30/quickly-checking-that-a-string-belongs-to-a-small-set/)).

## What JSON schemas use: regular patterns, anchored, short strings

The census ([pattern_census.md](prior-art/pattern_census.md), measured on
SchemaStore at `5decc3e`): of 1,267 distinct patterns in 490 schemas,
**96.4% need only a regular engine with `u` syntax and no Unicode data**
(99.1% of the 8,200 uses); **44 use lookahead**, always anchored, mostly a
leading `(?!...)`, their bodies free of backreferences (some nest a further
lookahead); **none uses lookbehind, a
backreference, or syntax that `u` refuses**; 13 use `\p{...}`. 80% are
anchored at both ends, 88.6% have 64 positions or fewer, and the largest are
case-insensitive literal alternations spelled `[Mm][Ii]...`. Object keys in
the validator's instances are 8 bytes at the median, string values 14; over
99.6% are ASCII. 28 SchemaStore schemas were left out of the validator's
benchmark at the time because it refused their lookaheads.

JSON Schema 2020-12 asks that patterns "SHOULD be built with the "u" flag",
says implementations "MUST NOT take regular expressions to be anchored", and
cites the 11th edition of ECMA-262 (June 2020) normatively
([2020-12 core, §6.4 and §15.1](https://json-schema.org/draft/2020-12/json-schema-core)).
Validators differ widely: `jsonschema` translates to `fancy-regex` with a
1,000,000-step backtrack limit and decides `^prefix`, `^exact$`, `^(a|b)$`
and `^\S*$` without an engine; boon uses `regex`; Blaze matches with
Boost.Regex (its 2025 paper), and its library added a PCRE2-based ECMA-262
check in 2026; ajv,
Hyperjump and check-jsonschema (through regress) use `u`-mode engines;
json-everything sets a 5-second timeout
([engines note, §4](prior-art/engines_and_json_schema.md)). I-Regexp
([RFC 9485](https://www.rfc-editor.org/rfc/rfc9485)) has no anchors, `\d`,
`\w` or `\s`, so it is no boundary for a fast subset.

## Proofs: a blueprint in Rocq, none in Rust

[Warblre](https://arxiv.org/html/2403.11919) (ICFP 2024, BSD-3-Clause)
transcribes ECMA-262's regex chapter (ES2023) into Rocq and passes 495 of
498 core test262 tests through its extracted engine. Linden (POPL 2026, MIT)
proves its semantics equivalent to Warblre's and its PikeVM correct, and its
repository adds step bounds, `1 + 4·codesize + |inp|·(2 + 4·codesize)` for
the PikeVM, sound literal-prefix extraction and a verified dispatcher; all of
it is a model, without lookarounds, backreferences or a DFA
([verified note, §2](prior-art/verified_regex.md)). No machine-checked path
leads from Verus to Rocq; the practical link is a Verus transcription of a
set semantics, audited and tested against Warblre's engine. Verus suits the
first rungs: smalti-json proved panic-freedom, termination and in-bounds
reads of its reader with it, in place, at about 1.7 lines of specification
and proof per line of code on its pieces (smalti-json's
`docs/PROOF-FEASIBILITY.md`).

## Unicode: 18.0 is current, test262 is generated for 17.0

Unicode 18.0.0 was released 2026-09-16
([Unicode 18.0.0](http://www.unicode.org/versions/Unicode18.0.0/)); ECMA-262
pins no version, asking for the latest; test262's generated property-escape
tests state Unicode 17.0.0 on the date read. ECMAScript `u` and `v` modes
fold case by CaseFolding.txt's C and S entries; the property set is the
spec's closed list with every UCD alias (`\p{digit}`, which the
JSON-Schema-Test-Suite uses, is General_Category Nd by alias). Compact tables
exist in quantity (Rust `core`: about 1.3 to 2.3 bytes per range; sorted
range slices in `regex-syntax`); the data's licence is Unicode License v3,
whose notice travels with the tables, which unicode-ident expresses as
`(MIT OR Apache-2.0) AND Unicode-3.0`
([related-fields note, §4](prior-art/related_fields_unicode.md)).

## Testing: the oracles are V8 and the specification, not other dialects

15% of regexes behave differently across languages
([Davis et al., ESEC/FSE 2019](https://arxiv.org/abs/2105.04397)); of 1,007
engine bugs surveyed, 35% were semantic, and only 6% were found by fuzzing
and 5% by differential testing
([Çakar, Lee & Davis, arXiv 2603.00311, 2026](https://arxiv.org/html/2603.00311v1)).
Rust's regex generators speak Rust's dialect, so they never produce
lookarounds or backreferences. perex harvests the patterns test262 writes
(4,872 pattern and flag pairs from 2,117 files), runs them against V8 and
itself, and catalogues each disagreement
([perex conformance](https://raw.githubusercontent.com/PerryTS/perex/main/docs/conformance.md),
self-reported). test262 (BSD) cannot be run without a JavaScript host, but
its generated property and `v`-class tests, its early-error tests and its
match assertions reduced to "matches or not" can be extracted mechanically
([ecmascript note, §8](prior-art/ecmascript_linear_time_and_semantics.md)).

## Claims es-regex can make

*Revised 2026-12-04, for publication (`PLAN.md`, "Publication"). The
tables of 2026-11-07 were written before any engine code, as "claims
es-regex could make, once built and measured"; since then the bound is
built and tested, each matcher's share of it is proven, the proof track
has reached P4's second round (`docs/VERIFICATION.md`), and the speed is
measured on three cores (`METRICS.md`, round 2, 2026-12-05). Each row
below states the wording as it stands now and, where it changed, what it
said before. A public
statement (the README, a release note, a crates.io description) uses only
these wordings, with their scope in the same paragraph.*

| Claim | Required wording, and what it rests on |
|---|---|
| Bounded by construction | "Every pattern it accepts is matched in at most 4·(k + 1)·(E + 1)·(n + 1) steps on a string of n code points, E the pattern's expanded size (for a pattern with backreferences, the expanded size of the regular pattern it is rewritten into), k its lookarounds, with no step budget or timeout; a pattern outside that bound or over a limit is refused when it is compiled, with the reason". Always with the caps (E at most `max_expanded_size`, 100,000 by default; k at most `max_lookarounds`, 64) and with how it is known: no matcher backtracks (`ARCHITECTURE.md`, "The worst-case guarantee"); each matcher's own bound is proven (P2); the sum over a lookaround plan's k + 1 passes is argued from the code, not proven (`docs/VERIFICATION.md`, "What it does not prove"); the step-bound tests and the fuzz target `bound` check the count. Compile time is bounded by the limits by design and by tests, not by a proof. Nearest: perex bounds work by a budget; corvus claims linear time for backreference-free patterns by memoisation, with dependencies, `unsafe` and timeouts; RegElk is an OCaml prototype; V8's linear engine lacks `u`, `i` and default lookaheads. (2026-11-07: "O(E·(k+1)·n) time", "once proven or at least tested to the stated bound".) |
| Immutable matcher | "A compiled pattern is immutable, `Send` and `Sync`, and matching uses no shared cache and no lock" (a design property, checkable in the source; a unit test checks the auto traits). Nearest: `regex`'s small full DFA (off by default); perex's caller-owned cache |
| Safe, dependency-free, `no_std` | "No `unsafe` code in any build but the verifier's (`#![forbid(unsafe_code)]`, relaxed only under the cfg that Verus alone sets, for the proof's trusted specifications), no dependencies, `no_std` with `alloc`", only together with the bound above: perex already holds these three properties on its own |
| Machine-checked, scoped | "Verus proves, on a stated trust list, that compiling any pattern with any `Options` and matching any string cannot panic, overflow or run forever; that each matcher stays within its step bound; and that where the engine answers with its DFA or its NFA simulation, the answer is whether the pattern's NFA matches somewhere in the string, by a specification of the NFA's language". Always with what it does not cover, in the same paragraph or one link away: that the NFA means what the pattern means (agreement with ECMA-262 rests on the tests), the literal shapes' and the lookaround plans' answers, the parser's verdicts, the Unicode tables' contents, the whole call's bound, and allocation, which vstd models as always succeeding (`docs/VERIFICATION.md`). Nearest: Warblre and Linden prove ECMAScript's semantics and a PikeVM against it in Rocq, of a model, without lookarounds, backreferences or a DFA in the PikeVM; smalti-json's Verus proof of a JSON reader. (2026-11-07: "Machine-checked matcher *(if done)*", the matching loops only.) |
| Conformance, scoped | "At test262 commit `e4fbf57` (its generated tests stating Unicode 17.0.0), every RegExp test that can be decided without a JavaScript host and lies in the scope passes: 4,514 of 4,520 syntax cases (6 refused by a limit), the 448 property-escape files, and 769 match assertions (48 more refused: 40 backreferences outside the class, 8 by a limit)", with the tests out of scope counted beside it (`PLAN.md`, E7). Likewise the JSON-Schema-Test-Suite at `245a45a`: every pattern compiles and every verdict of the `pattern` keyword agrees. Never "passes test262" |
| Differential agreement | "Agrees with V8 (Node.js 22.22.2: V8 12.4, ICU 78.2, Unicode 17.0) on generated patterns and test262's, but for listed cases where V8 departs from the specification" (`tests/node/`), and with a transcription of ECMA-262's pattern semantics (§22.2.2) on short strings |
| Measured, scoped | (2026-12-05) Round 2 (`METRICS.md`): es-regex at `a887603` (the compiled library of the release), rustc 1.98.1 (fat LTO, one codegen unit, no `target-cpu`), against `regex` 1.13.1, regex-lite 0.1.9 (on patterns translated to its syntax), fancy-regex 0.19.2, regress 0.12.0 and perex 0.1.18 in the same binary, on 37,704 pairs of a pattern and a string from a JSON Schema validator's tuning and held-out sets and SchemaStore's lookahead patterns, on Zen 3 (Ryzen 9 5950X) and the Odroid N2's Cortex-A73 and Cortex-A53, 12 interleaved processes per binary. Any figure from it carries all of that in the same paragraph, both weightings (per source schema, per pattern), the held-out set beside the tuning set, the A/A noise, and the cells where es-regex is slower beside the mean. Round 1 (Zen 3 alone, at `8356aea`, before backreferences and the proof rounds) is superseded for public statements. (2026-12-04: only round 1 existed.) |
| Pattern census | "A count of the ECMA-262 features in SchemaStore's 1,267 distinct patterns, at a pinned commit" (a statement of fact about one corpus) |

## Claims es-regex cannot make

*Kept from 2026-11-07; the reasons revised and rows added on 2026-12-04,
each so marked.*

| Claim to avoid | Why |
|---|---|
| "The first safe (or `no_std`, or zero-dependency) ECMAScript regex engine in Rust" | perex (2026-09) is all three |
| "Linear-time ECMAScript matching" as a new result | Mamouras & Chattopadhyay 2024; Barrière & Pit-Claudel 2024; V8; corvus |
| "Linear for every ECMAScript pattern" | Backreferences are NP-hard, PSPACE-hard with lookarounds; es-regex refuses those outside its bounded class |
| "Faster than `regex`" (or any engine), unqualified | (2026-12-05) Round 2 measures three cores on one workload. Any figure needs its patterns, strings, machines, commit and versions in the same paragraph, and the cells where es-regex is slower (on Zen 3, 71 of 742 tuning and 37 of 235 held-out patterns beyond noise against `regex`; the worst, a pattern over the DFA's budget, 700 to 1,040 times its time across the three cores). (2026-12-04: round 1 alone, 76 of 742, the worst 749 times. 2026-11-07: nothing was measured.) |
| "ReDoS-proof" | A bound in E·n with a large cap on E still allows slow matches; the guarantee is a bound, stated with its caps |
| "Verified" or "proven correct", unscoped | (2026-12-04) The proofs cover termination and freedom from panics and overflow in construction and matching, each matcher's step bound, and the DFA's and the NFA simulation's answers against the NFA's specified language; not the literal shapes' or the lookaround plans' answers, not the NFA against the pattern, not agreement with ECMA-262, not the parser's verdicts or the Unicode tables, and all of it on a trust list. (2026-11-07: even a full proof of the loops would not cover the parser, the Unicode tables or agreement with ECMA-262.) |
| "Implements ECMA-262" without the scope | The `u`-mode subset, the edition, the backreference policy and the Unicode version must be named (`PLAN.md`, "Semantics") |
| "Proven to match as ECMAScript does", "the first verified ECMAScript regex engine" | (added 2026-12-04) The proof reaches the NFA's language, not ECMA-262's; Warblre and Linden prove ECMAScript's semantics and a matcher against it, in Rocq, of a model |
| "Never panics" or "proven panic-free", without the trust list | (added 2026-12-04) The proof rests on its trust list and on vstd's model of allocation, which sees neither an allocation that fails (an abort) nor a vector's capacity passing `isize::MAX` bytes (a panic, which `docs/VERIFICATION.md` shows could be reached on a 32-bit target) |
| "Memory bounded by the limits, proven" | (added 2026-12-04) The limits bound construction's memory by design, and the tests check it; the proof does not, and some allocations are bounded by no limit directly (`METRICS.md`, P3b, "Limits") |
| "The bound is proven", unscoped | (added 2026-12-04) Each matcher's bound is proven; their sum over a lookaround plan's passes is argued from the code, and the counter's placement beside each step is read, not proven; the compile-time bound is by design and tests |

## Closed leads

Do not reopen without new evidence:
1. **One polynomial bound for all of ECMAScript.** NP-hard with
   backreferences (Aho 1990), PSPACE-hard with lookarounds
   ([Deng et al. 2026](https://arxiv.org/abs/2603.26139), a preprint; NP-hardness
   alone already closes it).
2. **A step budget or a timeout as the guarantee for backreference-free
   patterns.** A real linear bound exists there, and engine defences built
   that way do not always reach linear time
   ([Bhuiyan et al., SoK, ASIA CCS 2025](https://arxiv.org/html/2406.11618v4)).
3. **Lookarounds compiled into one DFA.** Doubly exponential in the worst
   case (Mamouras & Chattopadhyay 2024).
4. **An unbounded eager DFA for untrusted patterns.** `.*a.{k}` needs more
   than 2^k states. A DFA built up to a fixed budget, with an automaton
   behind it, is a different design and is the one chosen.
5. **A lazy DFA with a shared cache as the default engine.** In safe
   `no_std` Rust a shared cache cannot use a lock, grow or be lazily
   initialised; what remains is a fixed-capacity table filled by atomic
   compare-and-swap, which some targets lack, and access to a shared cache
   is the cost that shows on short strings (rust-lang/regex#188). The
   matcher is kept immutable by choice. A caller-owned cache for long strings
   stays open.
6. **Memoised backtracking as the main engine for the regular subset.** Its
   O(|r|·n) memo table per call buys the bound an automaton has without it
   (Fujinami & Hasuo, [ESOP 2024](https://arxiv.org/abs/2401.12639); Ruby's
   documentation warns of the memory). It stays a candidate for
   backreferences.
7. **Derivatives as the proof-carrying engine.** The best mechanised size
   bound found, for bit-coded POSIX derivatives, is non-polynomial (Tan &
   Urban 2023); Antimirov's linear bound is on paper. As a DFA construction
   method they stay open.
8. **General Glushkov simulation with split follow tables as the main
   engine.** It needs m/k lookups a character where a fitting DFA needs one
   (Navarro, TR/DCC-2002-6; Cameron et al. 2014). The shift-based forms stay
   open.
9. **JIT or native code.** It needs executable memory, so `unsafe`.
10. **Teddy, FDR or `PSHUFB` literal search in the default build**, and
    **prefilters in front of start-anchored patterns**, and **reverse-suffix
    and reverse-inner optimisations** for short yes-or-no matching:
    throughput tools that `regex` and RE2 themselves skip for anchored
    patterns, with a 2026 correctness bug in the last.
11. **Wrapping or translating to another engine** (`regex`, regress,
    fancy-regex, libregexp): dependencies, `unsafe`, and the translation
    problems every translating validator lists.
12. **I-Regexp as the subset boundary**: no anchors, `\d`, `\w` or `\s`.
13. **Cross-dialect engines as correctness oracles**, and **Rust-dialect
    generators as the only fuzz input**: the differences drown the bugs,
    and the risky features are never generated.
14. **Taking code** from any engine or proof: ideas only. EGRET is GPL-3.0;
    lregex states no licence.
15. **Stable tail calls or `loop_match` for the matching loop**: nightly,
    with stabilisation aimed at 2027 or later.
16. **Over-reading word loads**: impossible on a safe `&str` without a copy.
17. **Full or Turkic case folding**: ECMAScript folds by C and S entries.
18. **Static ReDoS detectors as an accept-or-refuse gate**: they disagree
    ([Mahassadi et al., arXiv 2609.10294, 2026](https://arxiv.org/abs/2609.10294)),
    and a linear engine does not need one.
19. **A first-class non-`u` (UTF-16 code unit) mode**: Rust strings are
    code points, and JSON Schema asks for `u`.
20. **SMT, packrat and parsing-with-derivatives machinery**: built for other
    problems (satisfiability, context-free parsing).

## What the review changes

The plan's first framing, "a regular-subset engine first, a backtracking or
other path for lookaround and backreferences", was half right. Lookaround
needs no backtracking: it is a second linear pass per lookaround, and the
census says it is the only non-regular feature JSON schemas use. Only
backreferences need another path, and none of SchemaStore's patterns has
one, so the engine can keep one guarantee for everything it accepts and
leave general backreferences to a later, separately bounded opt-in. The
second change is to the target: by the one published table found, a large
share of the competitor's time on short strings is fixed cost per call
(still to be measured here), so the first lever is an immutable matcher with
no set-up, before any per-byte cleverness. The third is honesty about
neighbours: perex and corvus appeared in the two months before this review
and resharp's Rust rewrite earlier in 2026, so every outward statement names
them.

## Technical leads, in order

| Priority | Lead | Evidence | First step |
|---|---|---|---|
| 1 | Literal and shape matchers chosen at compile time | `regex`'s `Pre` "latency optimization"; `jsonschema`'s shortcuts; the census's 82 plain literals, and 3,084 uses of 97 start-anchored patterns such as `^x-` | Port the validator's shapes into the analysis, tested against the general path |
| 2 | A DFA built at compile time under a state budget, over a code-point class alphabet, minimised | Hyperscan's DFA-first rule; no per-call cache; 88.6% of patterns at 64 positions or fewer | Measure state counts over the tuning set's 738 patterns (never the held-out set's) before setting the budget |
| 3 | A shift-based DFA for at most 10 states | about 1 byte a cycle, 4-5x a table DFA (self-reported) | A/B against the table DFA on the tuning set's small patterns |
| 4 | A bit-parallel position automaton in `u64`/`u128` behind the DFA | Hyperscan's 512-state NFA; Shift-And extensions | Only for patterns over the DFA budget |
| 5 | Lookaround by per-position oracle passes; leading lookaheads of anchored patterns as an intersection | POPL 2024, PLDI 2024; the census's 44 patterns | After the regular core |
| 6 | Strings of at most 64 characters as `u64` bitstreams, lookaround truth values as `u64` masks | Cameron et al. 2014; no source combines them with lookaround | A research lead, prototyped after 2 and 5 exist |
| 7 | A census-driven case-insensitive literal set (`[Mm][Ii]...`) as a trie or DFA | the five longest SchemaStore patterns | With lead 1 |
