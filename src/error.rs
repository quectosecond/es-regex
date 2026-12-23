//! Why a pattern was refused, and where.
//!
//! Every refusal is an [`Error`]: an [`ErrorKind`] naming the rule broken (a
//! grammar production or early-error rule of ECMA-262 2026 §22.2.1, a limit
//! of [`Options`](crate::Options), or the condition of the bounded
//! backreference class that a valid backreference fails) and the byte span
//! of the offending text in the pattern. The kinds fall into four groups,
//! which the methods [`ErrorKind::is_limit`], [`ErrorKind::is_annex_b`] and
//! [`ErrorKind::is_backreference`] tell apart: limits, syntax errors,
//! syntax valid only without the `u` flag (Annex B), and valid patterns
//! whose backreference lies outside the class this engine matches within
//! its bound.

use core::fmt;
use core::ops::Range;

// Verus only (P3): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A pattern refused by [`Regex::new`](crate::Regex::new) or
/// [`Regex::with_options`](crate::Regex::with_options).
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Error {
    kind: ErrorKind,
    span: Range<usize>,
}

impl Error {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const fn new(kind: ErrorKind, span: Range<usize>) -> Self {
        Self { kind, span }
    }

    /// The rule broken.
    #[must_use]
    pub const fn kind(&self) -> ErrorKind {
        self.kind
    }

    /// The byte range of the offending text in the pattern. It lies within
    /// the pattern, on character boundaries; it is empty when the error is
    /// at a position rather than at some text (the end of the pattern), and
    /// `0..0` for a pattern longer than
    /// [`Options::max_pattern_len`](crate::Options::max_pattern_len). An
    /// error about the whole pattern ([`ErrorKind::AutomatonTooLarge`],
    /// [`ErrorKind::Internal`]) spans all of it.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn span(&self) -> Range<usize> {
        self.span.clone()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (pattern bytes {}..{})",
            self.kind, self.span.start, self.span.end
        )
    }
}

impl core::error::Error for Error {}

/// The rule a refused pattern broke.
///
/// Section numbers are ECMA-262 2026's. New kinds may be added in any
/// release, so a `match` needs a wildcard arm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[non_exhaustive]
pub enum ErrorKind {
    // Limits of `Options`.
    /// The pattern is longer than [`Options::max_pattern_len`](crate::Options::max_pattern_len)
    /// bytes (or than `u32::MAX`, which no option lifts: spans are kept as
    /// `u32`).
    PatternTooLong {
        /// The limit in force, in bytes.
        max: usize,
    },
    /// Groups (of any kind, lookarounds included) nest deeper than
    /// [`Options::max_nesting_depth`](crate::Options::max_nesting_depth).
    NestingTooDeep {
        /// The limit in force.
        max: u32,
    },
    /// More capturing groups than [`Options::max_groups`](crate::Options::max_groups).
    TooManyGroups {
        /// The limit in force.
        max: u32,
    },
    /// The expanded size E (every node counted, counted repetitions
    /// multiplied through their nesting) exceeds
    /// [`Options::max_expanded_size`](crate::Options::max_expanded_size).
    ExpandedSizeTooLarge {
        /// The limit in force.
        max: u32,
    },
    /// More lookaround nodes than [`Options::max_lookarounds`](crate::Options::max_lookarounds).
    TooManyLookarounds {
        /// The limit in force.
        max: u32,
    },
    /// More intervals in the pattern's character sets, all together and
    /// with the work of building them (intervals decoded from the Unicode
    /// tables, case-folding entries visited under `i`), than
    /// [`Options::max_set_ranges`](crate::Options::max_set_ranges).
    TooManySetRanges {
        /// The limit in force.
        max: u32,
    },
    /// More syntax nodes than the parser can number: node ids are `u32`,
    /// one value reserved. No option lifts this; only a pattern of
    /// gigabytes, with every other limit raised, can reach it.
    TooManyNodes {
        /// The limit: `u32::MAX` nodes, numbered 0 to `u32::MAX - 1`.
        max: u32,
    },
    /// A group that a backreference reads can match more strings than
    /// [`Options::max_backref_values`](crate::Options::max_backref_values),
    /// counted as an upper bound before anything is built (`ARCHITECTURE.md`,
    /// "Backreferences"): the bounded class asks for a small finite
    /// language.
    TooManyBackrefValues {
        /// The limit in force.
        max: u32,
    },
    /// The work of building the finite-memory product of a pattern with
    /// backreferences (relating each backreference to the groups it reads,
    /// enumerating the paths and strings of each group it reads) exceeds
    /// [`Options::max_backref_work`](crate::Options::max_backref_work).
    BackrefWorkTooLarge {
        /// The limit in force.
        max: u32,
    },
    /// The finite-memory product of a pattern with backreferences, the
    /// regular pattern its matchers run, exceeds
    /// [`Options::max_backref_product`](crate::Options::max_backref_product):
    /// its expanded size, or the nodes built while making it. (Its expanded
    /// size is capped by [`Options::max_expanded_size`](crate::Options::max_expanded_size)
    /// too; past that one, the error is [`ErrorKind::ExpandedSizeTooLarge`].)
    BackrefProductTooLarge {
        /// The limit in force.
        max: u32,
    },
    /// The pattern's automaton would hold more instructions than its `u32`
    /// indices number: possible only with
    /// [`Options::max_expanded_size`](crate::Options::max_expanded_size)
    /// raised near `u32::MAX`, since an NFA holds at most 2·E.
    AutomatonTooLarge {
        /// The most instructions an automaton holds.
        max: u32,
    },
    /// The engine found its own state inconsistent while compiling (an
    /// automaton built from a malformed IR): a bug, reported as an error
    /// rather than a panic. Not a limit, and no verdict on the pattern.
    Internal,

    // The grammar (§22.2.1).
    /// A `\` at the end of the pattern.
    TrailingBackslash,
    /// A `(` with no matching `)`.
    UnclosedGroup,
    /// A `)` with no matching `(`.
    UnmatchedCloseParen,
    /// A `[` with no matching `]`.
    UnclosedClass,
    /// A quantifier with nothing to repeat: at the start of an alternative,
    /// or after another quantifier (`a**`, `a{2}{3}`) (Term :: Atom
    /// Quantifier).
    NothingToRepeat,
    /// A quantifier after `^`, `$`, `\b`, `\B` or a lookbehind, which are
    /// assertions and never quantifiable (Term :: Assertion).
    QuantifiedAssertion,
    /// `(?` followed by none of `:`, `=`, `!`, `<=`, `<!`, `<name>` or a
    /// modifier list `ims-ims:` (Atom, Assertion, GroupSpecifier).
    InvalidGroup,
    /// A group name that is empty, unterminated, or holds a character or
    /// escape that GroupName does not allow (RegExpIdentifierName).
    InvalidGroupName,
    /// `\p{...}` or `\P{...}` whose contents are not
    /// UnicodePropertyValueExpression (`name=value` or a lone name of ASCII
    /// letters, digits and `_`).
    InvalidPropertyEscape,

    // Early errors (§22.2.1.1).
    /// `{n,m}` with n > m.
    QuantifierOutOfOrder,
    /// A class range `[x-y]` with x > y.
    RangeOutOfOrder,
    /// A modifier (`i`, `m`, `s`) named twice on one side of `(?ims-ims:`.
    ModifierRepeated,
    /// A modifier named on both sides of `(?ims-ims:`.
    ModifierAddedAndRemoved,
    /// `(?-:`: both modifier lists empty.
    ModifiersEmpty,
    /// Two groups with the same name that might both participate in a match
    /// (MightBothParticipate, §22.2.1.4): names may repeat only in
    /// different alternatives.
    DuplicateGroupName,
    /// `\k<name>` with no group of that name, in a pattern that has some
    /// named group (in one with none it is [`AnnexB::BareK`]).
    UndefinedGroupName,
    /// `\k` not followed by `<name>`, or `\k` in a class, in a pattern that
    /// has a named group. Annex B parses such a pattern with
    /// NamedCaptureGroups (B.1.2.9), where `\k` is no identity escape, so
    /// this is an error with or without the `u` flag (in a pattern with no
    /// named group it is [`AnnexB::BareK`] or [`AnnexB::IdentityEscape`]).
    KWithoutGroupName,
    /// `\p{name=value}` whose name is none of the six of Table 64:
    /// General_Category, gc, Script, sc, Script_Extensions, scx.
    UnknownPropertyName,
    /// `\p{name=value}` whose value is not a value or alias that
    /// `PropertyValueAliases.txt` lists for the property, or a lone
    /// `\p{name}` that is neither a General_Category value or alias nor a
    /// binary property or alias of Table 65. Names match exactly, as
    /// spelled there (§22.2.2.9.8: no loose matching), in the Unicode
    /// version of the tables (17.0.0).
    UnknownPropertyValue,
    /// `\p{...}` naming a binary property of strings (Table 66: Basic_Emoji,
    /// Emoji_Keycap_Sequence, RGI_Emoji_Modifier_Sequence,
    /// RGI_Emoji_Flag_Sequence, RGI_Emoji_Tag_Sequence,
    /// RGI_Emoji_ZWJ_Sequence, RGI_Emoji), which only the `v` flag allows.
    PropertyOfStrings,

    /// Syntax that Annex B (B.1.2) allows only without the `u` flag; under
    /// `u` it is an error, and this engine always parses with `u`.
    AnnexB(AnnexB),

    /// A valid backreference outside the class this engine matches within
    /// its worst-case bound (`ARCHITECTURE.md`, "Backreferences"), with
    /// the condition it fails. The pattern is valid: this kind is raised
    /// only after the whole pattern has been parsed and lowered.
    Backreference(Backreference),
}

/// A form valid only without the `u` flag (ECMA-262 Annex B.1.2), each a
/// syntax error under `u`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[non_exhaustive]
pub enum AnnexB {
    /// `\` before a character that is not a syntax character, `/`, or (in a
    /// class) `-`: `\a`, `\-` outside a class, `\M`, `\k` in a class of a
    /// pattern with no named group (IdentityEscape).
    IdentityEscape,
    /// `\c` not followed by an ASCII letter (`\c0`, `[\c_]`).
    ControlEscape,
    /// A legacy octal escape: `\0` followed by a digit, or `\1` to `\7` in a
    /// class.
    LegacyOctal,
    /// `\n` for a number n larger than the number of capturing groups
    /// (`\8`, or `\2` in a pattern with one group).
    BackreferenceBeyondGroups,
    /// `\u` not followed by four hex digits or by `{` hex digits `}` naming
    /// a code point up to 10FFFF.
    UnicodeEscape,
    /// `\x` not followed by two hex digits.
    HexEscape,
    /// `\k` outside a class in a pattern with no named group: `\k`, `\ka`,
    /// `\k<a>`, `\k<>`. Without the `u` flag such a pattern is parsed
    /// without NamedCaptureGroups (B.1.2.9), where `\k` is an identity
    /// escape; in a pattern with a named group the same text is an error
    /// either way ([`ErrorKind::KWithoutGroupName`],
    /// [`ErrorKind::UndefinedGroupName`], [`ErrorKind::InvalidGroupName`]).
    BareK,
    /// `\p` or `\P` not followed by `{`.
    PropertyEscapeWithoutBraces,
    /// A `{` that does not begin a quantifier `{n}`, `{n,}` or `{n,m}`.
    LoneBrace,
    /// A `}` outside a quantifier.
    LoneCloseBrace,
    /// A `]` outside a class.
    LoneCloseBracket,
    /// A quantifier after a lookahead (QuantifiableAssertion).
    QuantifiedLookahead,
    /// A class escape (`\d`, `\s`, `\w`, `\p{...}` and their complements)
    /// as an end of a class range: `[\d-z]`.
    ClassEscapeInRange,
}

/// Why a valid backreference, `\n` or `\k<name>`, is outside the bounded
/// class. The class's conditions apply to the groups a backreference can
/// read: those whose lowest common node with it is a concatenation that
/// matches the group first, with no negative lookaround and no `{0}`
/// between the group and it. A backreference that can read none (a forward
/// reference, one inside its own group, one from another alternative, one
/// after a negative lookaround that holds the group)
/// always matches the empty string and is accepted wherever it is. One
/// that can read a group is accepted when it is inside no lookaround and
/// every group it can read is inside no lookaround and no quantifier but
/// `?`, `{0,1}`, `{0}` and `{1}`, and matches finitely many strings (and
/// few: [`ErrorKind::TooManyBackrefValues`]). Each condition keeps
/// ECMA-262's answer computable by a finite automaton; outside it the
/// capture reset of a quantifier, its empty check, or the atomicity of a
/// lookaround decide the answer (`ARCHITECTURE.md`, "Backreferences",
/// says how for each). The error's span is the backreference's; a
/// `\k<name>` names every group of its name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[non_exhaustive]
pub enum Backreference {
    /// The backreference is inside a lookaround and can read a group
    /// (`^(a|b)(?=\1)`): the lookaround's truth would depend on the
    /// group's value, not only on the position.
    InLookaround,
    /// A group it can read is inside a lookaround (`^(?=(a|ab))\1b$`): the
    /// group keeps the capture of the lookaround's first success.
    GroupInLookaround,
    /// A group it can read is inside a quantifier that may iterate more
    /// than once (`^(?:(a)|b)*\1$`): each iteration resets the group, and
    /// an empty iteration past the minimum is rejected.
    GroupInQuantifier,
    /// A group it can read can match infinitely many strings (`(a*)\1`).
    GroupNotFinite,
}

impl Backreference {
    /// The condition, as the error message states it.
    pub(crate) const fn reason(self) -> &'static str {
        match self {
            Self::InLookaround => "the backreference is inside a lookaround and can read a group",
            Self::GroupInLookaround => "a group it can read is inside a lookaround",
            Self::GroupInQuantifier => {
                "a group it can read is inside a quantifier other than ?, {0,1}, {0} or {1}"
            }
            Self::GroupNotFinite => "a group it can read matches infinitely many strings",
        }
    }
}

impl ErrorKind {
    /// Whether the pattern exceeded a limit rather than broke a rule of the
    /// grammar: a limit of [`Options`](crate::Options), or one of the
    /// engine's `u32` indices, which no option lifts
    /// ([`ErrorKind::TooManyNodes`], [`ErrorKind::AutomatonTooLarge`], and
    /// [`ErrorKind::PatternTooLong`] past `u32::MAX` bytes).
    #[must_use]
    pub const fn is_limit(self) -> bool {
        matches!(
            self,
            Self::PatternTooLong { .. }
                | Self::NestingTooDeep { .. }
                | Self::TooManyGroups { .. }
                | Self::ExpandedSizeTooLarge { .. }
                | Self::TooManyLookarounds { .. }
                | Self::TooManySetRanges { .. }
                | Self::TooManyNodes { .. }
                | Self::TooManyBackrefValues { .. }
                | Self::BackrefWorkTooLarge { .. }
                | Self::BackrefProductTooLarge { .. }
                | Self::AutomatonTooLarge { .. }
        )
    }

    /// Whether the syntax is valid only without the `u` flag (Annex B).
    #[must_use]
    pub const fn is_annex_b(self) -> bool {
        matches!(self, Self::AnnexB(_))
    }

    /// Whether the pattern is valid but holds a backreference outside the
    /// bounded class ([`ErrorKind::Backreference`]), a refusal that comes
    /// only once the whole pattern has been parsed and lowered.
    #[must_use]
    pub const fn is_backreference(self) -> bool {
        matches!(self, Self::Backreference(_))
    }
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::PatternTooLong { max } => write!(
                f,
                "the pattern is longer than the limit of {max} bytes (Options::max_pattern_len)"
            ),
            Self::NestingTooDeep { max } => write!(
                f,
                "groups nest deeper than the limit of {max} (Options::max_nesting_depth)"
            ),
            Self::TooManyGroups { max } => write!(
                f,
                "more capturing groups than the limit of {max} (Options::max_groups)"
            ),
            Self::ExpandedSizeTooLarge { max } => write!(
                f,
                "the pattern's expanded size, its counted repetitions multiplied out, \
                 exceeds the limit of {max} (Options::max_expanded_size)"
            ),
            Self::TooManyLookarounds { max } => write!(
                f,
                "more lookarounds than the limit of {max} (Options::max_lookarounds)"
            ),
            Self::TooManySetRanges { max } => write!(
                f,
                "the pattern's character sets hold, or take to build, more intervals than \
                 the limit of {max} (Options::max_set_ranges)"
            ),
            Self::TooManyNodes { max } => write!(
                f,
                "the pattern has more syntax nodes than the parser can number ({max})"
            ),
            Self::TooManyBackrefValues { max } => write!(
                f,
                "a group a backreference reads can match more strings than the limit of {max} \
                 (Options::max_backref_values)"
            ),
            Self::BackrefWorkTooLarge { max } => write!(
                f,
                "building the backreference product takes more work than the limit of {max} \
                 (Options::max_backref_work)"
            ),
            Self::BackrefProductTooLarge { max } => write!(
                f,
                "the backreference product exceeds the limit of {max} \
                 (Options::max_backref_product)"
            ),
            Self::AutomatonTooLarge { max } => write!(
                f,
                "the pattern's automaton would hold more than {max} instructions"
            ),
            Self::Internal => f.write_str(
                "the engine failed an internal consistency check while compiling the pattern \
                 (a bug, reported rather than a panic)",
            ),
            Self::TrailingBackslash => f.write_str("`\\` at the end of the pattern"),
            Self::UnclosedGroup => f.write_str("unterminated group: `(` without `)`"),
            Self::UnmatchedCloseParen => f.write_str("unmatched `)`"),
            Self::UnclosedClass => {
                f.write_str("unterminated character class: `[` without `]`")
            }
            Self::NothingToRepeat => f.write_str(
                "nothing to repeat: a quantifier must follow an atom, \
                 not the start of an alternative or another quantifier (ECMA-262 §22.2.1, Term)",
            ),
            Self::QuantifiedAssertion => f.write_str(
                "an assertion (`^`, `$`, `\\b`, `\\B` or a lookbehind) cannot be quantified \
                 (ECMA-262 §22.2.1, Term)",
            ),
            Self::InvalidGroup => f.write_str(
                "invalid group: `(?` must be followed by `:`, `=`, `!`, `<=`, `<!`, `<name>` \
                 or modifiers such as `i-m:` (ECMA-262 §22.2.1, Atom)",
            ),
            Self::InvalidGroupName => f.write_str(
                "invalid group name: a name is `<` identifier `>`, starting with a letter, \
                 `$` or `_` (ECMA-262 §22.2.1, GroupName)",
            ),
            Self::InvalidPropertyEscape => f.write_str(
                "invalid property escape: `\\p{...}` holds `name=value` or a lone name, \
                 of ASCII letters, digits and `_` (ECMA-262 §22.2.1, UnicodePropertyValueExpression)",
            ),
            Self::QuantifierOutOfOrder => f.write_str(
                "numbers out of order in `{n,m}`: n must not exceed m (ECMA-262 §22.2.1.1)",
            ),
            Self::RangeOutOfOrder => f.write_str(
                "range out of order in character class: the first end must not exceed the second \
                 (ECMA-262 §22.2.1.1)",
            ),
            Self::ModifierRepeated => f.write_str(
                "a modifier is named twice on one side of `(?...:` (ECMA-262 §22.2.1.1)",
            ),
            Self::ModifierAddedAndRemoved => f.write_str(
                "a modifier is both added and removed in `(?...-...:` (ECMA-262 §22.2.1.1)",
            ),
            Self::ModifiersEmpty => f.write_str(
                "`(?-:` names no modifier on either side (ECMA-262 §22.2.1.1)",
            ),
            Self::DuplicateGroupName => f.write_str(
                "duplicate group name: two groups of one name may both participate in a match; \
                 a name may repeat only in different alternatives (ECMA-262 §22.2.1.1, \
                 MightBothParticipate)",
            ),
            Self::UndefinedGroupName => f.write_str(
                "`\\k<name>` names no group of the pattern (ECMA-262 §22.2.1.1)",
            ),
            Self::KWithoutGroupName => f.write_str(
                "invalid escape: `\\k` must be followed by `<name>`, and cannot appear in a \
                 class, in a pattern with a named group, with or without the u flag \
                 (ECMA-262 §22.2.1 AtomEscape, Annex B.1.2.9)",
            ),
            Self::UnknownPropertyName => f.write_str(
                "unknown property in `\\p{name=value}`: the name must be General_Category, gc, \
                 Script, sc, Script_Extensions or scx (ECMA-262 §22.2.1.1, Table 64)",
            ),
            Self::UnknownPropertyValue => f.write_str(
                "unknown property value in `\\p{...}`: `name=value` needs a value listed for \
                 the property in PropertyValueAliases.txt, and a lone name must be a \
                 General_Category value or a binary property of Table 65, spelled exactly \
                 (ECMA-262 §22.2.1.1, Unicode 17.0.0)",
            ),
            Self::PropertyOfStrings => f.write_str(
                "a property of strings such as `\\p{RGI_Emoji}` is valid only with the v flag \
                 (ECMA-262 §22.2.1.1, Table 66)",
            ),
            Self::AnnexB(form) => {
                let what = match form {
                    AnnexB::IdentityEscape => {
                        "invalid escape: under the u flag only syntax characters, `/` \
                         and (in a class) `-` may be escaped"
                    }
                    AnnexB::ControlEscape => "invalid escape: `\\c` must be followed by a letter",
                    AnnexB::LegacyOctal => "legacy octal escape",
                    AnnexB::BackreferenceBeyondGroups => {
                        "backreference `\\n` to a group number larger than the number \
                         of capturing groups"
                    }
                    AnnexB::UnicodeEscape => {
                        "invalid Unicode escape: `\\u` must be followed by four hex digits \
                         or by `{` hex digits `}` up to 10FFFF"
                    }
                    AnnexB::HexEscape => {
                        "invalid escape: `\\x` must be followed by two hex digits"
                    }
                    AnnexB::BareK => {
                        "invalid escape: `\\k` must be followed by `<name>` naming a group \
                         of the pattern"
                    }
                    AnnexB::PropertyEscapeWithoutBraces => {
                        "invalid escape: `\\p` and `\\P` must be followed by `{`"
                    }
                    AnnexB::LoneBrace => {
                        "lone `{`: a quantifier is `{n}`, `{n,}` or `{n,m}`, and a literal \
                         `{` must be escaped"
                    }
                    AnnexB::LoneCloseBrace => "lone `}`: a literal `}` must be escaped",
                    AnnexB::LoneCloseBracket => "lone `]`: a literal `]` must be escaped",
                    AnnexB::QuantifiedLookahead => "a lookahead cannot be quantified",
                    AnnexB::ClassEscapeInRange => {
                        "a class escape such as `\\d` cannot be an end of a range"
                    }
                };
                write!(
                    f,
                    "{what}; this syntax is valid only without the u flag \
                     (ECMA-262 Annex B.1.2), and patterns are parsed with it"
                )
            }
            Self::Backreference(why) => write!(
                f,
                "a backreference outside the class matched with a bound: {}; a backreference \
                 is accepted when it can read no group, or when it is inside no lookaround and \
                 the groups it can read are inside no lookaround and no quantifier but ?, \
                 {{0,1}}, {{0}} and {{1}}, and match finitely many strings",
                why.reason()
            ),
        }
    }
}
