# Security policy

## Supported versions

Only the latest released version (0.1.0 at present) and the main branch
receive security fixes.

## Reporting a vulnerability

Please report it privately, with GitHub's **Report a vulnerability**
button on the repository's [Security tab](https://github.com/quectosecond/es-regex/security),
not in a public issue or pull request.

## What counts

es-regex treats patterns and strings as untrusted input and states a
bound for every pattern it accepts ([`README.md`](README.md#the-worst-case),
[`ARCHITECTURE.md`](ARCHITECTURE.md), "The worst-case guarantee"), so each
of these is in scope:

- **Matching beyond the bound.** `Regex::is_match` taking more than
  4·(k + 1)·(E + 1)·(n + 1) steps on a string of n code points, for a
  pattern of expanded size E (for a pattern with backreferences, that of
  the regular pattern it is rewritten into) with k lookarounds, or time out
  of proportion to that count; or a call allocating more than
  `Regex::is_match`'s documentation says.
- **Compilation beyond the limits.** `Regex::new` or `Regex::with_options`
  taking time or memory out of proportion to the limits of the `Options`
  it was given, or accepting a pattern past one of them. The limits bound
  compilation by design; the proof covers its termination, not its memory
  ([`docs/VERIFICATION.md`](docs/VERIFICATION.md)).
- **A panic, an arithmetic overflow, unbounded recursion or a hang,** on
  any pattern, any `Options` and any string. The library returns an
  `Error` instead, for an invalid pattern and at each limit.
- **A wrong verdict within the scope:** a match or a non-match that
  differs from ECMA-262 2026 with the `u` flag and Unicode 17.0.0, or a
  refusal of a pattern that the scope accepts
  ([`README.md`](README.md#scope); `PLAN.md`, "Semantics"). Validators
  rely on these verdicts. The disagreements with V8 listed in
  [`tests/node/`](tests/node/), where es-regex follows the specification
  and V8 does not, need no report; nor does a refusal by a limit, or of a
  backreference outside the bounded class, which are by design.
- **A gap in the proof or in what it trusts:** a proven claim that does
  not hold of the code, or an item of the trust list that says more than
  the documentation it rests on ([`docs/VERIFICATION.md`](docs/VERIFICATION.md),
  "What it trusts").
- **Memory unsafety.** The library compiles no `unsafe` code
  outside the verifier's build, so a report here would concern Rust's
  `core` or `alloc`, or the compiler, and belongs to the Rust project as
  well.

Out of scope:
- builds with `--cfg es_regex_reference` or `--cfg es_regex_fuzzing`,
  which compile the reference matcher (exponential by design, with a step
  budget) and the fuzzing oracles for the test tooling, never for use;
- the crates and scripts that only test, measure or generate: `bench/`,
  `fuzz/`, `tools/` (`tools/ucd-gen` included; the tables it generates
  are in scope, as part of the library).

## What to expect

es-regex is maintained by one person, on a best-effort basis, with no
promised response time. A fix is released first, then a security advisory
is published, crediting the reporter if they wish.
