//! Limits and flags for compiling a pattern.

// Verus only (P3): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How a pattern is compiled: the limits that bound compilation and
/// matching (`ARCHITECTURE.md`, "Limits"), and the flags of callers other
/// than JSON Schema, which has none.
///
/// Each limit is checked before the structure it bounds is built, and a
/// pattern over a limit is refused with an [`ErrorKind`](crate::ErrorKind)
/// naming it ([`ErrorKind::is_limit`](crate::ErrorKind::is_limit)), but for
/// the DFA's two budgets, [`Options::max_dfa_states`] and
/// [`Options::max_dfa_bytes`], over which a pattern is matched by the NFA
/// simulation instead. The defaults are starting values, to be tuned by
/// measurement; a caller with trusted patterns can raise them. New fields
/// may be added in any release, so build a value from [`Options::default`]
/// and set fields on it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[non_exhaustive]
pub struct Options {
    /// The longest pattern accepted, in bytes. Default 1 MiB (SchemaStore's
    /// longest pattern is 46,277 characters). Patterns over `u32::MAX`
    /// bytes are refused whatever this says.
    pub max_pattern_len: usize,
    /// The deepest nesting of groups (capturing or not, modifier groups and
    /// lookarounds alike) accepted. Default 1,000; it bounds the parser's
    /// group stack.
    pub max_nesting_depth: u32,
    /// The most capturing groups accepted. Default 65,535. Every group is at
    /// least one node of the expanded size, so the default
    /// `max_expanded_size` refuses far fewer already; this limit stops the
    /// parser early and bounds its group tables.
    pub max_groups: u32,
    /// The largest expanded size E accepted: every node of the pattern
    /// counted, empty ones included, with each counted repetition's body
    /// counted as many times as the repetition's largest finite bound (once
    /// for an unbounded `{n,}` with n of 0 or 1, n times otherwise), through
    /// every level of nesting. Default 100,000 (SchemaStore's largest
    /// pattern has 11,831 positions). Matching takes
    /// O((k+1)·E·n) steps on a string of n characters. It caps the
    /// backreference product's expanded size E' too, with
    /// `max_backref_product`: E' is at most the smaller of the two.
    pub max_expanded_size: u32,
    /// The most lookaround nodes accepted, k, counted before repetitions
    /// are expanded (the copies `{n}` makes of one lookaround share its
    /// pass). Default 64.
    pub max_lookarounds: u32,
    /// The most intervals accepted in all the pattern's character sets
    /// together, as the IR holds them (sorted, disjoint, merged; a literal
    /// is one, `.` five, a class as many as it has after merging). Default
    /// 1,048,576. The expanded size counts a set as one node however many
    /// intervals it has, so this limit is what bounds the sets, which every
    /// later stage reads. A counted repetition does not copy its sets, so
    /// `(?:[a-z]){1000}` counts one interval; set nodes written alike share
    /// one copy, but each counts its intervals, since the later stages read
    /// a set once per node. The work of building the sets counts too, so
    /// that the same number bounds it: the intervals decoded from the
    /// Unicode tables for a `\p{...}` (once per value per pattern) or copied
    /// from its set into a class, and, under `i`, the case-folding entries
    /// each distinct set's closure visits (about 3,000 for a wide set such
    /// as `.` or `\W`, a handful for a literal).
    pub max_set_ranges: u32,
    /// The most states of the DFA built at compile time (L1,
    /// `ARCHITECTURE.md`), its dead and accept states included, per
    /// automaton. Default 2,048. A pattern whose DFA would need more is
    /// matched by the NFA simulation (L3) instead: never refused, only
    /// slower. At most 65,536 states are built whatever this says (state
    /// ids are 16 bits), and the construction's work is bounded in
    /// proportion to this limit.
    pub max_dfa_states: u32,
    /// The most bytes of the DFA's tables (L1): its transitions (two bytes
    /// each, one per state and character class), its end-of-input flags
    /// (a byte per state) and its alphabet's lookup tables. Default 256 KiB
    /// per pattern, since a schema holds hundreds of patterns. Over it, as
    /// over `max_dfa_states`, the pattern is matched by L3.
    pub max_dfa_bytes: u32,
    /// The most strings a group that a backreference reads may match, as
    /// counted before anything is built: an upper bound, the sum over the
    /// group's paths of the product of the sizes of the sets on each (a
    /// set under `i` counts its case-closed code points, as the pattern
    /// holds it; a zero-width path counts one). A backreference inside the
    /// group counts one plus what it can read, and when it is under `i`,
    /// each set of what it reads counts 4·n for n code points, the most
    /// the case closures of n code points can hold. A group that every
    /// backreference able to read it reads under `i` is counted by the case
    /// classes of its strings instead (strings equal under Canonicalize
    /// count once, as such a backreference compares them): a set by its
    /// code points less those that fold to another member, so `[a-z]`
    /// under `i` counts 26, not 54. Default 1,024. The
    /// bounded class (`ARCHITECTURE.md`, "Backreferences") asks for a
    /// small finite language, since the matcher's state carries the
    /// group's value.
    pub max_backref_values: u32,
    /// The most work spent building a pattern's backreference product:
    /// each backreference related to each group it may read (a step per
    /// level of nesting walked), and every path, string and atom
    /// enumerated for the groups whose values the product carries.
    /// Default 4,194,304; refused as soon as the running count passes it.
    pub max_backref_work: u32,
    /// The largest backreference product accepted: the regular pattern a
    /// pattern with backreferences is rewritten into, in which each
    /// group's value is spelled out, as an expanded size E' counted as E
    /// is, and every node built while making it. Default 100,000, as
    /// `max_expanded_size`, which caps E' as well: E' is at most the
    /// smaller of the two. Matching takes O((k+1)·E'·n) steps on a string
    /// of n characters.
    pub max_backref_product: u32,
    /// ECMAScript's `i` flag: case-insensitive matching, as the `u` flag
    /// defines it (Canonicalize is simple case folding, CaseFolding.txt's C
    /// and S mappings, Unicode 17.0.0). Default `false`.
    pub ignore_case: bool,
    /// ECMAScript's `m` flag: `^` and `$` also match at line terminators.
    /// Default `false`.
    pub multiline: bool,
    /// ECMAScript's `s` flag: `.` also matches line terminators. Default
    /// `false`.
    pub dot_all: bool,
}

impl Options {
    /// The defaults, as a `const`.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            max_pattern_len: 1 << 20,
            max_nesting_depth: 1_000,
            max_groups: 65_535,
            max_expanded_size: 100_000,
            max_lookarounds: 64,
            max_set_ranges: 1 << 20,
            max_dfa_states: 2_048,
            max_dfa_bytes: 256 << 10,
            max_backref_values: 1_024,
            max_backref_work: 1 << 22,
            max_backref_product: 100_000,
            ignore_case: false,
            multiline: false,
            dot_all: false,
        }
    }
}

impl Default for Options {
    fn default() -> Self {
        Self::new()
    }
}
