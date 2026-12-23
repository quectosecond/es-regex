//! The rungs of a compiled pattern one by one, with their step counters,
//! for the fuzz crate's oracles (`fuzz/`; `PLAN.md`, "Testing"). Compiled
//! only under `--cfg es_regex_fuzzing`, which `tools/fuzz.sh` sets, never in
//! a default build, and re-exported doc-hidden: it is not part of the API.
//!
//! [`Rungs::new`] takes a compiled [`Regex`] and builds, beside the plan it
//! picked, every rung that applies to it: L0 if the analysis finds a shape,
//! L1 if the DFA fits the budget of the given [`Options`], and L3 always
//! (after the lookarounds' passes on L3, for a pattern with lookarounds),
//! as `src/differential.rs` does for the crate's own tests. Each run
//! reports its verdict and, for L3 and L1, the steps it took, counted as
//! the tests count them: L3's at most 4·(k + 1)·(E + 1)·(n + 1) on n code
//! points with k lookarounds, L1's at most n + 1 (`pikevm.rs`, `look.rs`,
//! `dfa.rs`).

use alloc::string::String;
use alloc::vec::Vec;

use crate::dfa::{Dfa, Refusal};
use crate::literal::Literal;
use crate::pikevm::Steps;
use crate::{analysis, Options, Regex};

/// Every rung of one compiled pattern.
#[derive(Debug)]
pub struct Rungs<'r> {
    regex: &'r Regex,
    shape: Option<Literal>,
    dfa: Result<Dfa, Refusal>,
}

impl<'r> Rungs<'r> {
    /// The rungs of `regex`, its DFA built within the budget of `options`
    /// (which must be the options it was compiled with): the plan's DFA, or
    /// the plan's reason for L3, where the plan has one, since building
    /// them again gives the same (construction is deterministic) at the
    /// same cost, the larger part of a fuzzing run's time; else built here
    /// (a pattern of an L0 shape).
    #[must_use]
    pub fn new(regex: &'r Regex, options: &Options) -> Self {
        let dfa = match &regex.plan {
            crate::Plan::Dfa(d) => Ok(d.clone()),
            crate::Plan::Nfa(why) => Err(*why),
            _ => Dfa::new(&regex.nfa, options),
        };
        Self {
            regex,
            shape: analysis::shape(&regex.ir),
            dfa,
        }
    }

    /// The pattern's expanded size E.
    #[must_use]
    pub fn expanded_size(&self) -> u64 {
        u64::from(self.regex.ir.expanded_size)
    }

    /// The pattern's lookarounds, k (distinct nodes).
    #[must_use]
    pub fn lookarounds(&self) -> u64 {
        u64::from(self.regex.ir.lookarounds)
    }

    /// The bound on [`Rungs::l3`]'s steps on n code points:
    /// 4·(k + 1)·(E + 1)·(n + 1).
    #[must_use]
    pub fn l3_bound(&self, n: u64) -> u64 {
        self.regex.l3_bound(n)
    }

    /// The NFA's instructions: at most 2·E (`nfa.rs`).
    #[must_use]
    pub fn nfa_len(&self) -> usize {
        self.regex.nfa.len()
    }

    /// The rung the plan picked for [`Regex::is_match`]: `"L0"`, `"L1"`,
    /// `"L3"`, or `"look"` for the lookarounds' passes and main pass.
    #[must_use]
    pub fn plan(&self) -> &'static str {
        match self.regex.plan {
            crate::Plan::Literal(_) => "L0",
            crate::Plan::Dfa(_) => "L1",
            crate::Plan::Nfa(_) => "L3",
            crate::Plan::Look(_) => "look",
        }
    }

    /// L3's verdict on `haystack` and the steps it took (every
    /// lookaround's pass and the main pass, for a pattern with
    /// lookarounds).
    #[must_use]
    pub fn l3(&self, haystack: &str) -> (bool, u64) {
        let mut steps = Steps::default();
        let v = self.regex.run_l3(haystack, &mut steps);
        (v, steps.0)
    }

    /// L0's verdict, if the pattern has a literal shape.
    #[must_use]
    pub fn l0(&self, haystack: &str) -> Option<bool> {
        self.shape.as_ref().map(|l| l.is_match(haystack))
    }

    /// L1's verdict and table steps, if the DFA was built.
    #[must_use]
    pub fn l1(&self, haystack: &str) -> Option<(bool, u64)> {
        let d = self.dfa.as_ref().ok()?;
        let mut steps = Steps::default();
        let v = d.run(haystack, &mut steps);
        Some((v, steps.0))
    }

    /// The DFA's states and table bytes, if it was built: within
    /// [`Options::max_dfa_states`] and [`Options::max_dfa_bytes`].
    #[must_use]
    pub fn dfa_size(&self) -> Option<(usize, usize)> {
        self.dfa.as_ref().ok().map(|d| (d.states(), d.bytes()))
    }

    /// Why the DFA was not built, if it was not: `"Invalid"` is a bug (the
    /// validator refused the tables), every other reason a budget or a
    /// pattern L1 does not take.
    #[must_use]
    pub fn dfa_refusal(&self) -> Option<&'static str> {
        match self.dfa {
            Ok(_) => None,
            Err(Refusal::Classes) => Some("Classes"),
            Err(Refusal::States) => Some("States"),
            Err(Refusal::Bytes) => Some("Bytes"),
            Err(Refusal::Work) => Some("Work"),
            Err(Refusal::Lookarounds) => Some("Lookarounds"),
            Err(Refusal::Invalid) => Some("Invalid"),
        }
    }
}

impl Rungs<'_> {
    /// For a pattern with lookarounds, the plan's run (each pass and the
    /// main pass on L1 where built): its verdict, its steps, and whether
    /// every pass and the main pass ran on L1 (then at most
    /// (k + 1)·(n + 1) table steps).
    #[must_use]
    pub fn looks(&self, haystack: &str) -> Option<(bool, u64, bool)> {
        let mut steps = Steps::default();
        let (v, all_l1) = self.regex.run_looks(haystack, &mut steps)?;
        Some((v, steps.0, all_l1))
    }

    /// For a pattern with lookarounds, the plan's rows (a shortcut's at
    /// boundary 0) and each pass on L1 against the full passes on L3, row
    /// by row, and the main pass on both rungs from both sets of rows
    /// (`look.rs`, `Looks::compare_rungs`): the differences, described
    /// (none if they agree).
    #[must_use]
    pub fn look_differences(&self, haystack: &str) -> Vec<String> {
        self.regex.compare_look_rungs(haystack).differences
    }

    /// For a pattern with lookarounds, the states and bytes of each DFA
    /// built for its passes and main pass, and whether any was refused by
    /// the validator (a bug): within [`Options::max_dfa_states`] each, and
    /// [`Options::max_dfa_bytes`] in all.
    #[must_use]
    pub fn look_dfas(&self) -> (Vec<(usize, usize)>, bool) {
        let crate::Plan::Look(l) = &self.regex.plan else {
            return (Vec::new(), false);
        };
        // Each pass's DFA, or its boundary-0 shortcut's, and the main
        // pass's.
        let all = l.passes.iter().map(crate::look::Pass::dfa).chain([&l.main]);
        let mut sizes = Vec::new();
        let mut invalid = false;
        for d in all {
            match d {
                Ok(d) => sizes.push((d.states(), d.bytes())),
                Err(Refusal::Invalid) => invalid = true,
                Err(_) => {}
            }
        }
        (sizes, invalid)
    }
}
