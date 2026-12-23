//! An ECMA-262 regular-expression engine in safe Rust, written for JSON
//! Schema's `pattern` and `patternProperties`.
//!
//! [`Regex::is_match`] says whether a pattern matches somewhere in a string
//! (unanchored, as JSON Schema asks), with ECMAScript's `u`-flag syntax and
//! semantics at the 2026 edition (ECMA-262 §22.2) and Unicode 17.0.0: what
//! `RegExp.prototype.test` answers for a fresh pattern with the `u` flag.
//! Every pattern it accepts is matched within a stated worst-case bound,
//! with no step budget or timeout; a pattern that bound cannot cover, or
//! one over a limit of [`Options`], is refused when it is compiled, with
//! the reason.
//!
//! # Example
//!
//! ```
//! use es_regex::{Backreference, ErrorKind, Options, Regex};
//!
//! # fn main() -> Result<(), es_regex::Error> {
//! // A JSON Schema `pattern`: matched anywhere in the string, in `u` mode.
//! let id = Regex::new(r"^[a-z][a-z0-9_]*$")?;
//! assert!(id.is_match("user_id"));
//! assert!(!id.is_match("User-Id"));
//!
//! // Lookarounds and Unicode property escapes.
//! let password = Regex::new(r"^(?=.*\d)(?=.*\p{Lu})\S{8,}$")?;
//! assert!(password.is_match("Passw0rd!"));
//! assert!(!password.is_match("password1"));
//!
//! // A backreference of the bounded class.
//! let quoted = Regex::new(r#"^(['"])[^'"]*\1$"#)?;
//! assert!(quoted.is_match("'single'"));
//! assert!(!quoted.is_match("'mixed\""));
//!
//! // ECMAScript's `i`, `m` and `s` flags, for callers other than JSON Schema.
//! let mut options = Options::new();
//! options.ignore_case = true;
//! let k = Regex::with_options("^k$", &options)?;
//! assert!(k.is_match("K") && k.is_match("\u{212A}")); // KELVIN SIGN
//!
//! // A refusal names the rule broken, and where.
//! let e = Regex::new("a{").unwrap_err(); // a lone `{`: valid only without `u`
//! assert!(e.kind().is_annex_b());
//! assert_eq!(e.span(), 1..2);
//! let e = Regex::new(r"^(?:(a)|b)*\1$").unwrap_err();
//! assert_eq!(
//!     e.kind(),
//!     ErrorKind::Backreference(Backreference::GroupInQuantifier)
//! );
//! # Ok(())
//! # }
//! ```
//!
//! # The worst-case bound
//!
//! On a string of n code points, [`Regex::is_match`] takes at most
//! 4·(k + 1)·(E + 1)·(n + 1) steps, and at most (k + 1)·(n + 1) table steps
//! when every pass runs on a DFA, where:
//! - E is the pattern's expanded size: every node counted, each counted
//!   repetition's body as many times as its largest finite bound, through
//!   every level of nesting; at most [`Options::max_expanded_size`]
//!   (100,000 by default). For a pattern with backreferences, E is the
//!   expanded size of the regular pattern it is rewritten into, at most
//!   [`Options::max_backref_product`] as well.
//! - k is the number of lookarounds, counted before repetitions are
//!   expanded; at most [`Options::max_lookarounds`] (64 by default).
//!
//! No matcher backtracks, so the bound comes from construction, not from a
//! budget or a timeout. Each matcher's share of it is machine-checked
//! (below); that the shares add up over a pattern's lookaround passes is
//! argued from the code, and the tests and fuzzing count the steps of the
//! whole call. It is a bound, not a promise of speed: near the caps, E·n
//! can be large. [`Regex::is_match`] says what a call allocates.
//!
//! Compilation is bounded by the limits of [`Options`], each checked as the
//! running count it bounds passes it; a pattern over one is refused with an
//! [`ErrorKind`] naming it ([`ErrorKind::is_limit`]), but for the DFA's
//! budgets, over which it is matched by the NFA simulation (below). The
//! defaults suit untrusted patterns; a caller with trusted patterns can
//! raise them.
//!
//! # How it matches
//!
//! A pattern is parsed, lowered, and given the cheapest matcher that
//! applies, once, when it is compiled: string operations for a literal
//! shape; else a DFA built within [`Options::max_dfa_states`] and
//! [`Options::max_dfa_bytes`], one table step per code point; else a
//! simulation of the pattern's NFA. Each lookaround is one more linear pass
//! over the string, innermost first, recording its truth at every boundary
//! for the passes that read it. A pattern with backreferences of the
//! bounded class is rewritten into a regular pattern that spells out each
//! group's values where a backreference reads them, and matched as above.
//! A compiled [`Regex`] is immutable, `Send` and `Sync`, with no cache and
//! no lock. The repository's `ARCHITECTURE.md` sets out the design.
//!
//! # Scope
//!
//! - ECMA-262 2026's pattern grammar in `u` mode, with its early errors.
//!   Syntax that Annex B allows only without `u` is refused with an error
//!   that says so ([`ErrorKind::is_annex_b`]).
//! - `\p{...}` and `\P{...}` with every property, value and alias that
//!   ECMA-262 accepts, from Unicode 17.0.0; case-insensitive matching by
//!   simple case folding, as `u` mode specifies.
//! - The flags `i`, `m` and `s`, through [`Options`] and through modifiers
//!   such as `(?i:...)` and `(?-m:...)`; lookarounds of all four kinds,
//!   nested to any depth; named groups, with duplicate names in different
//!   alternatives.
//! - Backreferences, `\1` and `\k<name>`, in a bounded class: one that can
//!   read a group is accepted when it is inside no lookaround and every
//!   group it can read is inside no lookaround and no quantifier but `?`,
//!   `{0,1}`, `{0}` and `{1}`, and matches finitely many strings, at most
//!   [`Options::max_backref_values`]. One that can read no group (a forward
//!   reference, one inside its own group, one from another alternative)
//!   matches the empty string and is accepted anywhere. Any other is
//!   refused with the condition it fails ([`Backreference`]).
//! - A lone surrogate escape such as `\uD800` is accepted and matches
//!   nothing, since a `&str` holds no surrogate.
//! - Not supported: the mode without `u`, over UTF-16 code units; the `v`
//!   flag; captures and match positions.
//!
//! # Safety and proof
//!
//! No build but the verifier's compiles `unsafe` code
//! (`#![forbid(unsafe_code)]`); the crate has no dependency and no `std`,
//! needing only `alloc`. Patterns and strings are treated as untrusted input.
//! The Verus verifier proves, on a stated trust list, that
//! [`Regex::new`] and [`Regex::with_options`] return on every pattern and
//! every [`Options`], and [`Regex::is_match`] on every string, without a
//! panic or an arithmetic overflow (allocation modelled as always
//! succeeding); that each matcher stays within its share of the bound; and
//! that where `is_match` answers with the DFA or the NFA simulation, its
//! answer is whether the pattern's NFA matches somewhere in the string, by
//! a specification of that NFA's language. That the NFA means what the
//! pattern means, and so agreement with ECMA-262, rests on testing:
//! test262, the JSON-Schema-Test-Suite, a transcription of the
//! specification's pattern semantics, V8, and coverage-guided fuzzing. The
//! repository's `docs/VERIFICATION.md` states what is proven, what is not,
//! and what the proof trusts.

// No `unsafe`, on any target, in every build: `forbid`, which nothing in the
// crate can lift (AGENTS.md, goal 2). Verus only (the proof track,
// `docs/VERIFICATION.md`): its trusted specifications expand to `unsafe`
// items, allowed in `trusted` alone, so under the verifier, which sets
// `verus_keep_ghost` as plain rustc never does, `forbid` becomes `deny`.
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]
#![no_std]
#![warn(missing_debug_implementations, missing_docs)]
// Verus only: its attributes on loops and closures, the `Allocator` and
// `Pattern` traits its trusted specifications name (`trusted.rs`), and the
// derived `Clone` impls it does not specify, which the proof never calls.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene, allocator_api, pattern))]
#![cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]

extern crate alloc;
// Verus only: erased by plain rustc.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;
// The tests use `std` (threads, files, processes); the crate does not.
#[cfg(test)]
extern crate std;
// The test harness shared with the integration tests (`tests/common/`)
// names the crate `es_regex`, as they do.
#[cfg(test)]
extern crate self as es_regex;

mod analysis;
mod ast;
mod backref;
mod dfa;
mod error;
#[cfg(es_regex_fuzzing)]
mod fuzzing;
mod ir;
mod literal;
mod look;
mod nfa;
mod options;
mod parse;
mod pikevm;
#[cfg(any(test, es_regex_reference))]
mod reference;
mod set;
mod unicode;
// Verus only (P4): the NFA's language, the specification the DFA is
// proven against.
#[cfg(verus_keep_ghost)]
mod lang;
// Verus only: the trusted specifications of `core` and `alloc`.
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
mod trusted;

// The tests that need the reference matcher, which is compiled for this
// crate's own tests only: Cargo builds the integration tests in `tests/`
// against the library without `cfg(test)`, so they cannot reach it.
#[cfg(test)]
#[path = "../tests/common/mod.rs"]
mod common;
#[cfg(test)]
mod differential;
#[cfg(test)]
mod node_differential;
#[cfg(test)]
mod plan_census;
#[cfg(test)]
mod property_escapes;
#[cfg(test)]
mod schemastore;

use alloc::string::String;
use core::fmt;

pub use error::{AnnexB, Backreference, Error, ErrorKind};
/// Every rung of a compiled pattern, with its step counter: the fuzz
/// crate's oracles (`src/fuzzing.rs`); compiled only under
/// `--cfg es_regex_fuzzing`, never in a default build. Not part of the
/// API: no semver promise covers it.
#[cfg(es_regex_fuzzing)]
#[doc(hidden)]
pub use fuzzing::Rungs;
pub use options::Options;
/// The reference matcher (ECMA-262 §22.2.2 transcribed, exponential), the
/// fuzz crate's oracle; compiled only under `--cfg es_regex_reference`,
/// never in a default build. Not part of the API: no semver promise
/// covers it.
#[cfg(es_regex_reference)]
#[doc(hidden)]
pub use reference::{Reference, MAX_DEPTH as REFERENCE_MAX_DEPTH};

/// A compiled ECMA-262 pattern, as JSON Schema's `pattern` means it: the
/// `u` flag, matched anywhere in the string (unanchored).
///
/// Immutable once built, so it is `Send + Sync` and can be shared freely.
#[derive(Clone)]
// Verus (P1): its derived `Clone` is not verified (this Verus does not
// support the `Clone` of its tuple field).
#[cfg_attr(verus_keep_ghost, verus_verify, verifier::external_derive(Clone))]
pub struct Regex {
    pattern: String,
    /// The IR the matchers are built from: the pattern's own, or for a
    /// pattern with backreferences its finite-memory product
    /// (`backref.rs`), a regular IR.
    ir: ir::Ir,
    /// For a pattern with backreferences, what its product did.
    backrefs: Option<backref::Summary>,
    nfa: nfa::Nfa,
    /// Whether every match begins at the input's start, and ends at its end
    /// (`analysis.rs`).
    anchored: (bool, bool),
    plan: Plan,
}

/// The matcher a pattern runs on (`ARCHITECTURE.md`, "Analysis and the
/// plan"): the cheapest rung that applies.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Plan {
    /// L0: a literal shape, decided by string operations.
    Literal(literal::Literal),
    /// L1: the DFA, built within the budget.
    Dfa(dfa::Dfa),
    /// L3: the NFA simulation, with the reason L1 was not built.
    Nfa(dfa::Refusal),
    /// A pattern with lookarounds: their passes, then the main pass, each
    /// on L1 where it fits the budget, else on L3.
    Look(look::Looks),
}

impl Plan {
    /// The cheapest matcher for a regular pattern, from its analysis: L0 if
    /// a shape applies, else L1 if its DFA fits the budget, else L3.
    // Verus (P3b): proven: a DFA it plans passed its validator, and it
    // plans no lookarounds. The marker lets this Verus find an associated
    // function without a receiver that has a postcondition.
    // (P4): a DFA it plans for an NFA that passed its validator decides
    // that NFA's search on every string (`Dfa::recognises`).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Plan::Dfa(d) ==> d.wf(),
            !(r is Look),
            r matches Plan::Dfa(d) ==> (nfa.wf() ==> d.recognises(*nfa)),
    ))]
    fn new(analysis: analysis::Analysis, nfa: &nfa::Nfa, options: &Options) -> Self {
        if let Some(shape) = analysis.shape {
            return Self::Literal(shape);
        }
        match dfa::Dfa::new(nfa, options) {
            Ok(d) => Self::Dfa(d),
            Err(why) => Self::Nfa(why),
        }
    }
}

impl Regex {
    /// Compiles `pattern` with the default [`Options`].
    ///
    /// # Errors
    ///
    /// An [`Error`] if the pattern is not valid ECMA-262 `u`-mode syntax,
    /// exceeds a default limit, or holds a backreference outside the
    /// bounded class ([`ErrorKind::Backreference`]).
    ///
    /// # Panics
    ///
    /// As [`Regex::with_options`].
    // Verus (P3b): proven: a compiled pattern has `wf`, what `is_match`
    // requires (the marker as on `Plan::new`).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(x) ==> x.wf(),
    ))]
    pub fn new(pattern: &str) -> Result<Self, Error> {
        Self::with_options(pattern, &Options::default())
    }

    /// Compiles `pattern` with the given limits and flags.
    ///
    /// # Errors
    ///
    /// As [`Regex::new`], with the limits and flags of `options`. A
    /// backreference outside the bounded class is refused as
    /// [`ErrorKind::Backreference`], with the condition it fails, once the
    /// whole pattern has been found valid, so that kind says the pattern
    /// is valid.
    ///
    /// # Panics
    ///
    /// Verus proves, on its trust list, that compiling cannot panic on any
    /// pattern and any `options` (the repository's `docs/VERIFICATION.md`,
    /// P3 and P3b), but its model of allocation does not see a vector's
    /// capacity passing `isize::MAX` bytes, which panics ("capacity
    /// overflow"). The limits bound most of compilation's vectors, not all;
    /// a 32-bit target is the one where a pattern could come near. A failed
    /// allocation aborts.
    // Verus (P3b): proven as `new` is.
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(x) ==> x.wf(),
    ))]
    pub fn with_options(pattern: &str, options: &Options) -> Result<Self, Error> {
        Self::build(pattern, options, backref::Readers::Read)
    }

    // Verus (P3b): proven to return, without a panic or an overflow, a
    // `Regex` every automaton of whose plan passed its validator (`wf`),
    // through the contracts of the stages it calls (the marker as on
    // `Plan::new`).
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(x) ==> x.wf(),
    ))]
    fn build(pattern: &str, options: &Options, readers: backref::Readers) -> Result<Self, Error> {
        let ast = parse::parse(pattern, options)?;
        let ir = ir::lower(&ast, options)?;
        let (ir, backrefs) = if ir.class == ir::PatternClass::Backreference {
            let p = backref::product(&ir, options, readers)?;
            (p.ir, Some(p.summary))
        } else {
            (ir, None)
        };
        // An IR that lowering accepted and classified as regular, or as
        // having lookarounds, or a backreference product, always builds (at
        // most 2·E instructions, and each body within its own E) unless E
        // is near `u32::MAX`; the errors are kept, not panics, each as what
        // it is.
        let too_large = |e: nfa::BuildError| {
            let kind = match e {
                nfa::BuildError::TooLarge => ErrorKind::AutomatonTooLarge { max: u32::MAX },
                nfa::BuildError::NotRegular | nfa::BuildError::Malformed => ErrorKind::Internal,
            };
            Error::new(kind, 0..pattern.len())
        };
        let nfa = nfa::Nfa::new(&ir).map_err(too_large)?;
        let analysis = analysis::analyse(&ir);
        let anchored = (analysis.anchored_start, analysis.anchored_end);
        let plan = if ir.class == ir::PatternClass::Lookaround {
            Plan::Look(look::Looks::new(&ir, &nfa, options).map_err(too_large)?)
        } else {
            Plan::new(analysis, &nfa, options)
        };
        Ok(Self {
            pattern: pattern.into(),
            ir,
            backrefs,
            nfa,
            anchored,
            plan,
        })
    }

    /// The pattern compiled as if every backreference read nothing, each
    /// matching the empty string: the tests' measure of whether a
    /// backreference decides a verdict (its removal changes it).
    #[cfg(test)]
    pub(crate) fn without_backreferences(pattern: &str, options: &Options) -> Result<Self, Error> {
        Self::build(pattern, options, backref::Readers::Empty)
    }

    /// Whether the pattern matches somewhere in `haystack`: ECMAScript's
    /// `RegExp.prototype.test` with the `u` flag, and the flags of the
    /// [`Options`] it was compiled with, on a fresh pattern.
    ///
    /// It takes at most 4·(k + 1)·(E + 1)·(n + 1) steps on a string of n
    /// code points, for the pattern's expanded size E (for a pattern with
    /// backreferences, its product's, at most
    /// [`Options::max_backref_product`]) and its k lookarounds, with
    /// per-call scratch of O(E) words and k·(n + 1) bits;
    /// it never backtracks. A pattern of a literal shape (L0) takes string
    /// operations, and one without lookarounds whose DFA was built (L1) at
    /// most n + 1 table steps; neither allocates. L3, the NFA simulation,
    /// allocates its scratch, O(E) words, on every call. A pattern with
    /// lookarounds takes at most (k + 1)·(n + 1) table steps when every
    /// pass (a shortcut's search included) and its main pass run on L1. It
    /// allocates the scratch of each of them that runs on L3, and puts its
    /// rows, k·(⌊n / 64⌋ + 1) words, on the heap when they are more than 64
    /// words: from 64 code points with 64 lookarounds, from 4,096 with one.
    /// With all of them on L1 and the rows within 64 words, it allocates
    /// nothing.
    #[must_use]
    // Verus (P1): proven not to panic, overflow or run forever, on any
    // haystack, for every pattern whose automata passed their validators
    // (`wf`), as `Regex::build` makes them (`docs/VERIFICATION.md`).
    // (P4): where the plan is the DFA (L1), the answer is whether the
    // pattern's NFA matches somewhere in the string (`Nfa::matches`,
    // `lang.rs`): the DFA against its NFA (`docs/VERIFICATION.md`, P4). So it
    // is where the plan is the NFA simulation (L3): L3 against its NFA.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            self.on_dfa() ==> r == self.nfa_matches(haystack@),
            self.on_l3() ==> r == self.nfa_matches(haystack@),
    ))]
    pub fn is_match(&self, haystack: &str) -> bool {
        match &self.plan {
            Plan::Literal(l) => l.is_match(haystack),
            Plan::Dfa(d) => d.is_match(haystack),
            Plan::Nfa(_) => pikevm::is_match(&self.nfa, haystack),
            Plan::Look(l) => l.is_match(&self.nfa, haystack),
        }
    }

    /// L3 alone, whatever the plan: the NFA simulation, after the
    /// lookarounds' passes on L3 for a pattern with lookarounds, with its
    /// steps counted. The oracle the other rungs are tested against.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn run_l3<C: pikevm::Counter>(&self, haystack: &str, count: &mut C) -> bool {
        match &self.plan {
            Plan::Look(l) => l.run_l3(&self.nfa, haystack, count),
            _ => pikevm::run(&self.nfa, haystack, count),
        }
    }

    /// For a pattern with lookarounds, its plan's run (each pass and the
    /// main pass on L1 where built) with its steps counted, and whether
    /// every one of them runs on L1; `None` for other patterns.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn run_looks<C: pikevm::Counter>(
        &self,
        haystack: &str,
        count: &mut C,
    ) -> Option<(bool, bool)> {
        match &self.plan {
            Plan::Look(l) => Some((
                l.run(&self.nfa, haystack, count),
                l.main.is_ok() && l.passes_on_l1() == l.len(),
            )),
            _ => None,
        }
    }

    /// For a pattern with lookarounds, the plan's rows, every pass and the
    /// main pass on L1 against L3 (`look.rs`, `Looks::compare_rungs`): the
    /// differences, and what was compared; nothing for other patterns.
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn compare_look_rungs(&self, haystack: &str) -> look::Comparison {
        match &self.plan {
            Plan::Look(l) => l.compare_rungs(&self.nfa, haystack),
            _ => look::Comparison::default(),
        }
    }

    /// For a pattern with lookarounds, which of them decide the verdict on
    /// `haystack`, by index, their removal changing it (`look.rs`,
    /// `Looks::deciding`); none for other patterns.
    #[cfg(test)]
    pub(crate) fn look_deciding(&self, haystack: &str) -> alloc::vec::Vec<bool> {
        match &self.plan {
            Plan::Look(l) => l.deciding(&self.nfa, haystack),
            _ => alloc::vec::Vec::new(),
        }
    }

    /// The bytes the compiled pattern holds on the heap, but an L0 shape's
    /// (the tests' measure of its size).
    #[cfg(test)]
    pub(crate) fn heap_bytes(&self) -> usize {
        self.pattern.capacity()
            + self.ir.heap_bytes()
            + self.nfa.heap_bytes()
            + match &self.plan {
                Plan::Literal(_) | Plan::Nfa(_) => 0,
                Plan::Dfa(d) => d.heap_bytes(),
                Plan::Look(l) => l.heap_bytes(),
            }
    }

    /// The bound on [`Regex::run_l3`]'s steps on a string of n code
    /// points: 4·(k + 1)·(E + 1)·(n + 1).
    #[cfg(any(test, es_regex_fuzzing))]
    pub(crate) fn l3_bound(&self, n: u64) -> u64 {
        let k = u64::from(self.ir.lookarounds);
        let e = u64::from(self.ir.expanded_size);
        4u64.saturating_mul(k + 1)
            .saturating_mul(e + 1)
            .saturating_mul(n + 1)
    }
}

// Verus only (P1): what `is_match` requires, erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Regex {
    /// Every automaton of the plan passed its validator (`Dfa::check`); an
    /// NFA and an L0 shape need none for the matching loops' safety.
    // (P4): and the plan's DFA decides the NFA's search (`Dfa::recognises`);
    // and where the plan is L3, the NFA passed its validator (`Nfa::wf`),
    // which L3's agreement with it rests on.
    pub closed spec fn wf(&self) -> bool {
        match self.plan {
            Plan::Dfa(d) => d.wf() && d.recognises(self.nfa),
            Plan::Nfa(_) => self.nfa.wf(),
            Plan::Look(l) => l.wf(),
            _ => true,
        }
    }

    /// Whether the plan is the DFA (L1).
    pub closed spec fn on_dfa(&self) -> bool {
        self.plan is Dfa
    }

    /// Whether the plan is the NFA simulation (L3), for a pattern without
    /// lookarounds.
    pub closed spec fn on_l3(&self) -> bool {
        self.plan is Nfa
    }

    /// Whether the pattern's NFA matches somewhere in `text`
    /// (`Nfa::matches`, `lang.rs`), for a pattern without lookarounds.
    pub closed spec fn nfa_matches(&self, text: Seq<char>) -> bool {
        self.nfa.matches(text, crate::lang::no_rows())
    }
}
} // verus!

impl fmt::Debug for Regex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut d = f.debug_struct("Regex");
        d.field("pattern", &self.pattern)
            .field("expanded_size", &self.ir.expanded_size)
            .field("lookarounds", &self.ir.lookarounds)
            .field("anchored_start", &self.anchored.0)
            .field("anchored_end", &self.anchored.1);
        if let Some(b) = &self.backrefs {
            d.field(
                "backreferences",
                &format_args!(
                    "{} ({} always empty), {} groups carried with {} values, the product's \
                     expanded size {} from {}",
                    b.readers, b.unset, b.groups, b.values, self.ir.expanded_size, b.expanded_size
                ),
            );
        }
        match &self.plan {
            Plan::Literal(l) => d.field("matcher", &format_args!("L0, {}", l.name())),
            Plan::Dfa(x) => d.field(
                "matcher",
                &format_args!(
                    "L1, {} states, {} classes, {} bytes",
                    x.states(),
                    x.classes(),
                    x.bytes()
                ),
            ),
            Plan::Nfa(why) => d.field("matcher", &format_args!("L3, L1 refused: {why:?}")),
            Plan::Look(l) => {
                let main = match &l.main {
                    Ok(x) => alloc::format!(
                        "L1 main pass, {} states, {} lookaround bits, {} bytes",
                        x.states(),
                        x.look_bits(),
                        x.bytes()
                    ),
                    Err(why) => alloc::format!("L3 main pass, L1 refused: {why:?}"),
                };
                d.field(
                    "matcher",
                    &format_args!(
                        "{main}, after {} lookaround passes ({} on L1, {} by the boundary-0 \
                         shortcut)",
                        l.len(),
                        l.passes_on_l1(),
                        l.shortcuts()
                    ),
                )
            }
        };
        d.finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;

    /// The compiled pattern's auto traits are part of the API: a
    /// validator's compiled schemas hold patterns and are shared across
    /// threads (`ARCHITECTURE.md`, "Constraints"); unwind safety is checked
    /// too, since a cell or a cache added later would lose it silently.
    #[test]
    fn regex_is_send_sync_clone_debug() {
        use core::panic::{RefUnwindSafe, UnwindSafe};
        const fn check<T: Send + Sync + UnwindSafe + RefUnwindSafe + Clone + fmt::Debug>() {}
        check::<Regex>();
        check::<Error>();
        check::<ErrorKind>();
        check::<Options>();
    }

    #[test]
    fn new_and_with_options() {
        let r = Regex::new("^a+(?:b|c)$").unwrap();
        let d = format!("{r:?}");
        assert!(
            d.contains("^a+(?:b|c)$") && d.contains("expanded_size"),
            "{d}"
        );
        let r2 = r.clone();
        assert_eq!(r2.ir.expanded_size, r.ir.expanded_size);
        let mut o = Options::new();
        o.max_pattern_len = 3;
        let e = Regex::with_options("abcd", &o).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::PatternTooLong { max: 3 });
        assert!(Regex::with_options("abc", &o).is_ok());
    }

    #[test]
    fn error_display_names_the_rule_and_span() {
        let e = Regex::new("a{").unwrap_err();
        let s = format!("{e}");
        assert!(s.contains("lone `{`"), "{s}");
        assert!(s.contains("only without the u flag"), "{s}");
        assert!(s.contains("pattern bytes 1..2"), "{s}");
        let e = Regex::new(r"(a*)\1").unwrap_err();
        assert!(e.kind().is_backreference());
        let s = format!("{e}");
        assert!(s.contains("infinitely many strings"), "{s}");
        assert!(s.contains("pattern bytes 4..6"), "{s}");
        // `core::error::Error` is implemented.
        let _: &dyn core::error::Error = &e;
    }

    #[test]
    fn is_match() {
        let r = Regex::new("^a+(?:b|c)$").unwrap();
        assert!(r.is_match("aab"));
        assert!(r.is_match("ac"));
        assert!(!r.is_match("b"));
        assert!(!r.is_match("aabc"));
        assert!(Regex::new("b").unwrap().is_match("abc"));
        let mut o = Options::new();
        o.multiline = true;
        assert!(Regex::with_options("^b$", &o).unwrap().is_match("a\nb\nc"));
        assert!(!Regex::new("^b$").unwrap().is_match("a\nb\nc"));
        o.dot_all = true;
        assert!(Regex::with_options("a.b", &o).unwrap().is_match("a\nb"));
        // Captures are transparent.
        assert!(Regex::new("^(a)(?<n>b)$").unwrap().is_match("ab"));
    }

    /// Backreferences in the bounded class are matched, through the
    /// product; outside it they are refused, after the pattern has been
    /// found valid, with the condition and the backreference's span;
    /// lookarounds are matched beside them.
    #[test]
    fn backreferences() {
        let r = Regex::new("ab(?=c)(?<!d)").unwrap();
        assert!(r.is_match("xabc"));
        assert!(!r.is_match("xab"));
        assert!(format!("{r:?}").contains("2 lookaround passes"));
        let r = Regex::new(r"^(['\x22])[a-z]*\1$").unwrap();
        assert!(r.is_match("'abc'") && r.is_match("\"x\""));
        assert!(!r.is_match("'abc\"") && !r.is_match("'"));
        let d = format!("{r:?}");
        assert!(d.contains("1 groups carried with 2 values"), "{d}");
        let r = Regex::new(r"(a)(?=b)\1").unwrap();
        assert!(!r.is_match("aba") && !r.is_match("aa"));
        let r = Regex::new(r"(?<n>a)\k<n>").unwrap();
        assert!(r.is_match("xaa") && !r.is_match("aba"));
        let refused = |p: &str, why: Backreference, span: core::ops::Range<usize>| {
            let e = Regex::new(p).unwrap_err();
            assert_eq!(e.kind(), ErrorKind::Backreference(why), "{p:?}");
            assert_eq!(e.span(), span, "{p:?}");
        };
        refused(r"^(?:(a)|b)*\1$", Backreference::GroupInQuantifier, 11..13);
        refused(r"^(?=(a|ab))\1b$", Backreference::GroupInLookaround, 11..13);
        refused(r"^(a|b)(?=\1)", Backreference::InLookaround, 9..11);
        refused(r"(?<n>a+)\k<n>", Backreference::GroupNotFinite, 8..13);
        // Syntax errors and the limits come first.
        assert_eq!(
            Regex::new(r"((a)\1").unwrap_err().kind(),
            ErrorKind::UnclosedGroup
        );
        assert_eq!(
            Regex::new(r"(?=\p{Nope})").unwrap_err().kind(),
            ErrorKind::UnknownPropertyValue
        );
    }

    /// `\p{...}` and `i` through the public API, on the rung the plan
    /// picks, which must agree with L3.
    #[test]
    fn properties_and_ignore_case() {
        let check = |p: &str, o: &Options, yes: &[&str], no: &[&str]| {
            let r = Regex::with_options(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}"));
            for (s, want) in yes
                .iter()
                .map(|s| (s, true))
                .chain(no.iter().map(|s| (s, false)))
            {
                assert_eq!(r.is_match(s), want, "{p:?} on {s:?}");
                assert_eq!(pikevm::is_match(&r.nfa, s), want, "{p:?} on {s:?}: L3");
            }
        };
        let d = Options::new();
        let mut i = Options::new();
        i.ignore_case = true;
        // The JSON-Schema-Test-Suite's two.
        check(
            r"^\p{Letter}+$",
            &d,
            &["élan", "Ωμέγα", "日本"],
            &["", "a1", "a b"],
        );
        check(r"^\p{digit}+$", &d, &["42", "٤٢", "४२"], &["", "4a", "²"]);
        check(r"^\P{L}*$", &d, &["", "1 2", "😀"], &["a"]);
        check(r"\p{Script=Greek}", &d, &["abc β"], &["abc"]);
        check(
            r"^[\p{Lu}_]\p{Ll}*$",
            &d,
            &["Hello", "_x", "Ωμ"],
            &["hello", "HeLlo"],
        );
        check(r"^\p{Emoji_Presentation}$", &d, &["😀"], &["a", "©"]);
        // `[^k]` under `i` refuses K and U+212A; `k` accepts all three.
        check(
            "^[^k]$",
            &i,
            &["a", "j", "\u{1D24}"],
            &["k", "K", "\u{212A}"],
        );
        check("^k$", &i, &["k", "K", "\u{212A}"], &["x", "kk"]);
        check("^(?i:k)$", &d, &["k", "K", "\u{212A}"], &["x"]);
        check("^(?i:a)b$", &d, &["ab", "Ab"], &["aB", "AB"]);
        check("^(?-i:a)b$", &i, &["ab", "aB"], &["Ab", "AB"]);
        // \w and \b read WordCharacters, with U+017F and U+212A under `i`.
        check(r"^\w$", &i, &["\u{17F}", "\u{212A}", "S"], &["\u{E9}", " "]);
        check(r"^\W$", &i, &["\u{E9}", " "], &["\u{17F}", "\u{212A}", "s"]);
        check(r"^\w$", &d, &["s"], &["\u{17F}", "\u{212A}"]);
        check(r"\b", &i, &["\u{17F}", "a"], &["", " ", "\u{E9}"]);
        check(r"\b", &d, &["a"], &["\u{17F}", "\u{212A}", " "]);
        check(r"x\B\u{17F}", &i, &["x\u{17F}"], &["x"]);
        check(r"x\B\u{17F}", &d, &[], &["x\u{17F}"]);
        // Simple folding only: no "ss" for ß, but U+1E9E for it.
        check("^\u{DF}$", &i, &["\u{DF}", "\u{1E9E}"], &["ss", "SS"]);
        // Properties close too: \p{Lu} under `i` holds the lower case.
        check(r"^\p{Lu}+$", &i, &["abc", "ABC"], &["1"]);
        check(r"^[^\p{Lu}]$", &i, &["1"], &["a", "A"]);
        // Non-ASCII group names.
        check(r"^(?<π>a)(?<日本>b)$", &d, &["ab"], &["a"]);
    }

    #[test]
    fn options_defaults_match_the_architecture() {
        let o = Options::default();
        assert_eq!(o, Options::new());
        assert_eq!(o.max_pattern_len, 1 << 20);
        assert_eq!(o.max_nesting_depth, 1_000);
        assert_eq!(o.max_expanded_size, 100_000);
        assert_eq!(o.max_lookarounds, 64);
        assert_eq!(o.max_groups, 65_535);
        assert_eq!(o.max_set_ranges, 1 << 20);
        assert_eq!(o.max_dfa_states, 2_048);
        assert_eq!(o.max_dfa_bytes, 256 * 1024);
        assert_eq!(o.max_backref_values, 1_024);
        assert_eq!(o.max_backref_work, 1 << 22);
        assert_eq!(o.max_backref_product, o.max_expanded_size);
        assert!(!o.ignore_case && !o.multiline && !o.dot_all);
    }

    /// The plan picks the cheapest rung that applies, and every rung gives
    /// L3's verdict.
    #[test]
    fn the_plan_picks_a_rung() {
        let rung = |p: &str| match Regex::new(p).unwrap().plan {
            Plan::Literal(_) => "L0",
            Plan::Dfa(_) => "L1",
            Plan::Nfa(_) => "L3",
            Plan::Look(_) => "look",
        };
        assert_eq!(rung("^x-"), "L0");
        assert_eq!(rung("^[a-z0-9_-]+$"), "L0");
        assert_eq!(rung("^(?:get|put|post)$"), "L0");
        assert_eq!(rung("^[a-z]+\\.[a-z]+$"), "L1");
        assert_eq!(rung("\\bfoo\\b"), "L1");
        assert_eq!(rung("(?:a|b)*a(?:a|b){11}"), "L3");
        assert_eq!(rung("^(?!x-)"), "look");
        let mut o = Options::new();
        o.max_dfa_states = 2;
        let r = Regex::with_options("^[a-z]+\\.[a-z]+$", &o).unwrap();
        assert!(matches!(r.plan, Plan::Nfa(dfa::Refusal::States)));
        let d = format!("{r:?}");
        assert!(d.contains("L3") && d.contains("States"), "{d}");
        for p in ["^x-", "^[a-z]+\\.[a-z]+$", "(?:a|b)*a(?:a|b){11}"] {
            let r = Regex::new(p).unwrap();
            for s in ["", "x-1", "ab.cd", "ab.", &["a", &"b".repeat(11)].concat()] {
                assert_eq!(r.is_match(s), pikevm::is_match(&r.nfa, s), "{p:?} {s:?}");
            }
        }
        let d = format!("{:?}", Regex::new("^a.*b$").unwrap());
        assert!(
            d.contains("anchored_start: true") && d.contains("L1, "),
            "{d}"
        );
    }
}
