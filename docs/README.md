# docs

Start with the [README](../README.md). The documents of this repository,
here and at its top level, are of two kinds: documents for people using
the library, and the project's working record.

## Using the library

- The crate documentation (`cargo doc --open`, from `src/lib.rs`), for
  anyone using the library: the API, an example, the worst-case bound, the
  scope, and what is proven.
- [`VERIFICATION.md`](VERIFICATION.md), for anyone relying on the proof:
  what Verus proves of the parser, compilation and the matchers, what it
  does not prove, what it trusts, its controls, and how to run it.
- [`../ARCHITECTURE.md`](../ARCHITECTURE.md), for readers of the code and
  anyone weighing the bound: the design, the worst-case guarantee and its
  limits, how lookarounds and backreferences are matched, and the
  alternatives set aside. Mixed: it was written before the code and is
  updated as stages are built, with "As built" notes where the two differ.
- [`../SECURITY.md`](../SECURITY.md) and
  [`../THIRD-PARTY-NOTICES.md`](../THIRD-PARTY-NOTICES.md): what counts as a
  vulnerability and how to report one; what comes from other projects.
- [`../fuzz/README.md`](../fuzz/README.md) and
  [`../bench/README.md`](../bench/README.md), for anyone running the
  fuzzing or the benchmark: each needs crates fetched and vendored first.

## The record

AI agents (Anthropic's Claude) wrote these files for the maintainer while
building the engine, as an engineering record rather than for outside
readers. They hold the plan, the measurements, the proof rounds, the
decisions and their reasons, negative results included. They are kept
because the claims in the documents above rest on them and cite them.
Entries are dated, and a later one can supersede an earlier one; for how
the engine works now, read the documents above.

The repository starts from a snapshot of the development history, which is
not published. Commit hashes and branch names cited in these files refer to
that history; the reasoning and the measurements behind them are in the
entries that cite them.

- [`../PLAN.md`](../PLAN.md), for the maintainer and the agents working on
  the code: the goal, where things stand, the semantics and scope with
  their reasons, the testing, the measurement design, the stages and their
  sequence, the downloads, and the decisions in force.
- [`../METRICS.md`](../METRICS.md), for anyone tracing a measurement or a
  proof to its source: the first measured table (round 1) and its
  protocol, the integration note, and every proof round (P1 to P4) with
  what it changed in the code and how it was checked.
- [`../AGENTS.md`](../AGENTS.md), for anyone contributing, human or agent:
  the project's goals in order, its rules, and how a change is judged.
- [`PRIOR-ART.md`](PRIOR-ART.md), for checking the design's sources and
  the project's public statements: the literature review of 2026-11-07,
  with its closed leads, and the claims es-regex can and cannot make
  (revised 2026-12-04). Mixed: its survey of other engines and validators
  may interest anyone comparing them, but it is dated.
- [`prior-art/`](prior-art/), for checking that review: its six sourced
  research notes and the pattern census, dated working notes, not
  maintained. They use the project's working name, ecma-regex.
