// This file includes material copied from or derived from ECMAScript® 2026
// Language Specification https://tc39.es/ecma262/. Copyright © Ecma
// International. The steps of §22.2.2 and of RegExpBuiltinExec quoted in
// its comments are reproduced under Ecma's alternative copyright notice
// and copyright licence, whose full text is in THIRD-PARTY-NOTICES.md.

//! The reference matcher: ECMA-262 2026 §22.2.2 (Pattern Semantics),
//! transcribed step by step, as the oracle of the tests (`PLAN.md`,
//! "Testing").
//!
//! Compiled only for the tests and under `--cfg es_regex_reference` (for the
//! fuzz crate), never into the engine. It is the specification's own
//! algorithm: CompilePattern turns the pattern into Matchers, closures that
//! take a MatchState and a MatcherContinuation and backtrack by returning
//! failure. It is exponential, so it runs on short inputs under a step
//! budget ("fuel"), and [`Reference::is_match`] says `None`, undecided, when
//! the budget runs out.
//!
//! What it shares with the engine, and what it does not:
//! - It reads the parser's AST (`ast.rs`), so a parser bug is shared; the
//!   differential tests against V8 are what catch those. The parser
//!   resolves `\p{...}` names against the Unicode tables, so that lookup is
//!   shared too, and checked against test262 and V8.
//! - It does **not** read the IR or `set.rs`: CompileToCharSet is
//!   transcribed here as membership tests on character values, from the
//!   definitions of `\d`, `\s` (WhiteSpace and LineTerminator), `\w`
//!   (WordCharacters), AllCharacters and the property values, so that a set
//!   bug cannot be shared by the engine and its oracle. A property value's
//!   code points are the generated tables' (`unicode/`), decoded by the
//!   decoder the generator checks every table with, and combined here as
//!   the definitions say (a General_Category group as the union of its
//!   categories, Script_Extensions from Script and `ScriptExtensions.txt`).
//! - Canonicalize under `i` is CaseFolding.txt's simple and common
//!   mappings, read from the generated table by binary search; the
//!   characters a CharacterSetMatcher compares with are found from those
//!   mappings inverted here, not from the engine's case closure.
//! - It matches everything the parser accepts: lookarounds with their
//!   atomicity, backreferences, duplicate named groups, modifiers, property
//!   escapes and `i`.
//!
//! The input is the subject's code points (StringToCodePoints, as
//! RegExpBuiltinExec does for a `u` pattern), so a "character" is a `char`
//! and an index counts code points. The steps are numbered as in the
//! specification's HTML edition. A Disjunction's alternatives and an
//! Alternative's terms are lists in the AST, so the productions' recursion
//! becomes a fold: from the right for Disjunction, from the left (from the
//! empty Alternative) for Alternative.
//!
//! The recursion is the specification's, continuation-passing: every
//! character matched nests a few calls. A run gives up as undecided past
//! [`MAX_DEPTH`] nested Matcher calls or when its fuel is spent, whichever
//! comes first; callers run it on a thread with a large stack (the tests
//! use 256 MiB) and keep the subjects short.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::Cell;

use crate::ast::{
    self, Assertion, Ast, ClassItem, Node, NodeId, NodeKind, Perl, FLAG_I, FLAG_M, FLAG_S,
};
use crate::error::Error;
use crate::options::Options;
use crate::parse::parse;
use crate::unicode::{self, codec};

/// The deepest nesting of Matcher calls a run reaches before it gives up as
/// undecided.
pub const MAX_DEPTH: u32 = 20_000;

/// A pattern compiled for the reference matcher: its AST and its RegExp
/// Record.
#[derive(Clone, Debug)]
pub struct Reference {
    ast: Ast,
    rer: RegExpRecord,
    /// The spans of the capturing groups, `(start, end, index)`, for
    /// CountLeftCapturingParensBefore and CountLeftCapturingParensWithin.
    groups: Vec<(u32, u32, u32)>,
    /// CaseFolding.txt's simple and common mappings inverted: for each
    /// code point mapped to, the code points mapped to it.
    preimages: BTreeMap<u32, Vec<u32>>,
}

impl Reference {
    /// Parses `pattern` (ECMA-262 `u` mode, the flags of `options`) for the
    /// reference matcher.
    ///
    /// # Errors
    ///
    /// The parser's errors.
    pub fn new(pattern: &str, options: &Options) -> Result<Self, Error> {
        let ast = parse(pattern, options)?;
        let mut groups = Vec::new();
        // The nodes reachable from the root, by an explicit stack.
        let mut stack = vec![ast.root];
        while let Some(id) = stack.pop() {
            let Some(n) = ast.nodes.get(id as usize) else {
                continue;
            };
            match n.kind {
                NodeKind::Modified { body, .. } => stack.push(body),
                NodeKind::Concat { first, len } | NodeKind::Alt { first, len } => {
                    stack.extend_from_slice(ast.list(first, len));
                }
                NodeKind::Group { capture, body } => {
                    if let Some(index) = capture {
                        groups.push((n.start, n.end, index));
                    }
                    stack.push(body);
                }
                NodeKind::Look { body, .. } | NodeKind::Repeat { body, .. } => stack.push(body),
                _ => {}
            }
        }
        let (fold, deltas) = unicode::fold_tables();
        let mut preimages: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
        for &e in fold {
            if let Some(to) = codec::other(e, deltas, false) {
                preimages.entry(to).or_default().push(codec::key(e));
            }
        }
        let rer = RegExpRecord {
            ignore_case: options.ignore_case,
            multiline: options.multiline,
            dot_all: options.dot_all,
            unicode: true,
            unicode_sets: false,
            capturing_groups_count: ast.group_count as usize,
        };
        Ok(Self {
            ast,
            rer,
            groups,
            preimages,
        })
    }

    /// Whether the pattern matches somewhere in `haystack`, as
    /// RegExpBuiltinExec decides it without the `g` and `y` flags: some start
    /// index matches. `None` if the run spent `fuel` Matcher calls or nested
    /// deeper than [`MAX_DEPTH`] first: undecided.
    #[must_use]
    pub fn is_match(&self, haystack: &str, fuel: u64) -> Option<bool> {
        let input: Vec<char> = haystack.chars().collect();
        let run = Run {
            ast: &self.ast,
            groups: &self.groups,
            preimages: &self.preimages,
            input: &input,
            fuel: Cell::new(fuel),
            depth: Cell::new(0),
            gave_up: Cell::new(false),
        };
        let matcher = run.compile_pattern(self.rer);
        // RegExpBuiltinExec (§22.2.7.2), with global and sticky false:
        // 1. Let length be the length of S.
        // 7. If global is false and sticky is false, set lastIndex to 0.
        // 11. If fullUnicode is true, let input be StringToCodePoints(S).
        // `length` and `lastIndex` count UTF-16 code units in the
        // specification, and AdvanceStringIndex moves lastIndex by one code
        // point; here both count the code points of `input`, which visits
        // the same start positions.
        let length = input.len();
        let mut last_index = 0;
        // 13. Repeat, while matchSucceeded is false,
        loop {
            // a. If lastIndex > length, then ... ii. Return null.
            if last_index > length {
                return Some(false);
            }
            // b. Let inputIndex be the index into input of the character
            //    that was obtained from element lastIndex of S.
            // c. Let r be matcher(input, inputIndex).
            let r = matcher(last_index);
            if run.gave_up.get() {
                return None;
            }
            match r {
                // d. If r is failure, then ... ii. Set lastIndex to
                //    AdvanceStringIndex(S, lastIndex, fullUnicode).
                None => last_index += 1,
                // e. Else, ... ii. Set matchSucceeded to true.
                Some(_) => return Some(true),
            }
        }
    }
}

/// A RegExp Record (§22.2.2.1.1, Table 63). [[Unicode]] is always true and
/// [[UnicodeSets]] always false: every pattern is a `u` pattern.
#[derive(Clone, Copy, Debug)]
struct RegExpRecord {
    ignore_case: bool,
    multiline: bool,
    dot_all: bool,
    unicode: bool,
    unicode_sets: bool,
    capturing_groups_count: usize,
}

/// The direction argument of CompileSubpattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Direction {
    Forward,
    Backward,
}

/// A CaptureRange (§22.2.2.1): indices into Input, start <= end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CaptureRange {
    start_index: usize,
    end_index: usize,
}

/// A MatchState (§22.2.2.1). Its [[Input]] is the run's, the same for
/// every state, so it is kept in [`Run`]. [[Captures]] is indexed 1 through
/// [[CapturingGroupsCount]]; element 0 is unused. `None` is undefined.
#[derive(Clone, Debug)]
struct MatchState {
    end_index: usize,
    captures: Vec<Option<CaptureRange>>,
}

/// A MatchState, or `None` for failure.
type Res = Option<MatchState>;

/// A MatcherContinuation: takes a MatchState, returns a MatchState or
/// failure.
type Cont<'c> = &'c dyn Fn(&MatchState) -> Res;

/// A Matcher: takes a MatchState and a MatcherContinuation, returns a
/// MatchState or failure.
type Matcher<'r> = Box<dyn for<'c> Fn(&MatchState, Cont<'c>) -> Res + 'r>;

/// A CharSet (§22.2.2.1) as a membership test on character values. Without
/// [[UnicodeSets]] every CharSetElement is a single character.
#[derive(Clone, Debug)]
enum CharSet {
    /// The CharSet containing one character, by its character value (a lone
    /// surrogate from `\uD800` included, which no input holds).
    One(u32),
    /// CharacterRange (§22.2.2.9.1): every character with a character value
    /// in the inclusive interval.
    Range(u32, u32),
    /// The ten-element CharSet of `\d`.
    DecimalDigits,
    /// The characters on the right-hand side of the WhiteSpace or
    /// LineTerminator productions (`\s`).
    WhiteSpaceOrLineTerminator,
    /// The characters on the right-hand side of LineTerminator.
    LineTerminator,
    /// WordCharacters(rer) (§22.2.2.9.3), with rer's [[IgnoreCase]], on
    /// which extraWordChars depends.
    WordCharacters { ignore_case: bool },
    /// AllCharacters(rer) (§22.2.2.9.4) with HasEitherUnicodeFlag: every
    /// code point value.
    AllCodePoints,
    /// The code points of one of the generated Unicode tables, as decoded:
    /// intervals sorted by their starts, for a binary search.
    Table(Vec<(u32, u32)>),
    /// The union of its members; with none, the empty CharSet. A list
    /// rather than a pair, so that a class of many items is one flat union
    /// (the specification's left-nested unions of NonemptyClassRanges would
    /// nest as deep as the class is long, and `contains` would recurse that
    /// deep).
    Union(Vec<CharSet>),
    /// The CharSetElements of the first which are not also CharSetElements
    /// of the second.
    Difference(Box<CharSet>, Box<CharSet>),
}

impl CharSet {
    fn contains(&self, cv: u32) -> bool {
        match self {
            Self::One(c) => cv == *c,
            Self::Range(i, j) => *i <= cv && cv <= *j,
            Self::DecimalDigits => (u32::from('0')..=u32::from('9')).contains(&cv),
            Self::WhiteSpaceOrLineTerminator => is_white_space(cv) || is_line_terminator(cv),
            Self::LineTerminator => is_line_terminator(cv),
            // basicWordChars, and extraWordChars: "all characters c such
            // that c is not in basicWordChars but Canonicalize(rer, c) is in
            // basicWordChars".
            Self::WordCharacters { ignore_case } => {
                is_ascii_word_character(cv)
                    || (*ignore_case && is_ascii_word_character(simple_case_folding(cv)))
            }
            Self::AllCodePoints => cv <= 0x10_FFFF,
            Self::Table(r) => {
                let i = r.partition_point(|&(lo, _)| lo <= cv);
                i > 0 && r.get(i - 1).is_some_and(|&(_, hi)| cv <= hi)
            }
            Self::Union(members) => members.iter().any(|s| s.contains(cv)),
            Self::Difference(a, b) => a.contains(cv) && !b.contains(cv),
        }
    }
}

/// The code points of a generated table (`unicode/codec.rs`), as a CharSet.
fn table(bytes: &[u8]) -> CharSet {
    let mut r = Vec::new();
    assert!(codec::decode(bytes, &mut r).is_some(), "a table decodes");
    r.sort_unstable();
    CharSet::Table(r)
}

/// "The CharSet containing all Unicode code points whose character database
/// definition includes the property p with value v" (§22.2.2.9,
/// UnicodePropertyValueExpression), for the value the parser resolved:
/// General_Category, Script and the binary properties from their tables (a
/// General_Category group, such as L, is its categories' union, as
/// `PropertyValueAliases.txt` defines it); Script_Extensions, from
/// `ScriptExtensions.txt` where it lists the code point and from Script
/// where it does not.
fn property_char_set(p: unicode::Property) -> CharSet {
    match unicode::raw(p) {
        unicode::Raw::Union(tables) => CharSet::Union(tables.into_iter().map(table).collect()),
        unicode::Raw::ScriptExtensions {
            script,
            listed,
            added,
        } => CharSet::Union(vec![
            CharSet::Difference(Box::new(table(script)), Box::new(table(listed))),
            table(added),
        ]),
    }
}

/// WhiteSpace (ECMA-262 §12.2, Table 35): <TAB> U+0009, <VT> U+000B, <FF>
/// U+000C, <ZWNBSP> U+FEFF, and <USP>, any code point in general category
/// Space_Separator (Zs). Zs in Unicode 17.0.0, from
/// `extracted/DerivedGeneralCategory.txt`: U+0020, U+00A0, U+1680,
/// U+2000..U+200A, U+202F, U+205F, U+3000.
fn is_white_space(cv: u32) -> bool {
    matches!(cv, 0x0009 | 0x000B | 0x000C | 0xFEFF)
        || matches!(
            cv,
            0x0020 | 0x00A0 | 0x1680 | 0x2000..=0x200A | 0x202F | 0x205F | 0x3000
        )
}

/// LineTerminator (ECMA-262 §12.3, Table 36): <LF> U+000A, <CR> U+000D,
/// <LS> U+2028, <PS> U+2029.
fn is_line_terminator(cv: u32) -> bool {
    matches!(cv, 0x000A | 0x000D | 0x2028 | 0x2029)
}

/// The ASCII word characters (ECMA-262 §6.1.4): the letters a to z and A to
/// Z, the digits 0 to 9, and U+005F (LOW LINE).
fn is_ascii_word_character(cv: u32) -> bool {
    matches!(
        char::from_u32(cv),
        Some('a'..='z' | 'A'..='Z' | '0'..='9' | '_')
    )
}

/// "The simple or common case folding mapping" CaseFolding.txt provides
/// for `ch` (its S or C line) applied to it, or `ch` if it provides none.
fn simple_case_folding(ch: u32) -> u32 {
    let (fold, deltas) = unicode::fold_tables();
    codec::fold(fold, deltas, ch)
}

/// Canonicalize (§22.2.2.7.3).
fn canonicalize(rer: RegExpRecord, ch: u32) -> u32 {
    // 1. If HasEitherUnicodeFlag(rer) is true and rer.[[IgnoreCase]] is
    //    true, then
    if has_either_unicode_flag(rer) && rer.ignore_case {
        // a. If the file CaseFolding.txt of the Unicode Character Database
        //    provides a simple or common case folding mapping for ch,
        //    return the result of applying that mapping to ch.
        // b. Return ch.
        return simple_case_folding(ch);
    }
    // 2. If rer.[[IgnoreCase]] is false, return ch.
    // 3.-9. (Without either Unicode flag: never here, every pattern is a
    //    `u` pattern.)
    assert!(!rer.ignore_case);
    ch
}

/// HasEitherUnicodeFlag (§22.2.2.9.2).
fn has_either_unicode_flag(rer: RegExpRecord) -> bool {
    // 1. If rer.[[Unicode]] is true or rer.[[UnicodeSets]] is true, return
    //    true.
    // 2. Return false.
    rer.unicode || rer.unicode_sets
}

/// WordCharacters (§22.2.2.9.3).
fn word_characters(rer: RegExpRecord) -> CharSet {
    // 1. Let basicWordChars be the CharSet containing every character in
    //    the ASCII word characters.
    // 2. Let extraWordChars be the CharSet containing all characters c such
    //    that c is not in basicWordChars but Canonicalize(rer, c) is in
    //    basicWordChars.
    // 3. Assert: extraWordChars is empty unless HasEitherUnicodeFlag(rer)
    //    is true and rer.[[IgnoreCase]] is true.
    // 4. Return the union of basicWordChars and extraWordChars.
    // Canonicalize is simple case folding exactly when [[IgnoreCase]] is
    // true (every pattern is a `u` pattern), which CharSet::contains reads.
    assert!(has_either_unicode_flag(rer));
    CharSet::WordCharacters {
        ignore_case: rer.ignore_case,
    }
}

/// AllCharacters (§22.2.2.9.4).
fn all_characters(rer: RegExpRecord) -> CharSet {
    // 1. If rer.[[UnicodeSets]] is true and rer.[[IgnoreCase]] is true,
    //    then ... (never: no `v`).
    // 2. If HasEitherUnicodeFlag(rer) is true, then
    //    a. Return the CharSet containing all code point values.
    assert!(has_either_unicode_flag(rer));
    CharSet::AllCodePoints
}

/// MaybeSimpleCaseFolding (§22.2.2.9.5).
fn maybe_simple_case_folding(rer: RegExpRecord, a: CharSet) -> CharSet {
    // 1. If rer.[[UnicodeSets]] is false or rer.[[IgnoreCase]] is false,
    //    return A.
    assert!(!rer.unicode_sets);
    a
}

/// CharacterComplement (§22.2.2.9.6).
fn character_complement(rer: RegExpRecord, s: CharSet) -> CharSet {
    // 1. Let A be AllCharacters(rer).
    // 2. Return the CharSet containing the CharSetElements of A which are
    //    not also CharSetElements of S.
    CharSet::Difference(Box::new(all_characters(rer)), Box::new(s))
}

/// CompileToCharSet (§22.2.2.9) of a CharacterClassEscape other than `\p`.
fn character_class_escape(rer: RegExpRecord, p: Perl) -> CharSet {
    match p {
        // CharacterClassEscape :: d
        // 1. Return the ten-element CharSet containing the characters 0, 1,
        //    2, 3, 4, 5, 6, 7, 8, and 9.
        Perl::Digit => CharSet::DecimalDigits,
        // CharacterClassEscape :: D
        // 1. Let S be the CharSet returned by CharacterClassEscape :: d.
        // 2. Return CharacterComplement(rer, S).
        Perl::NotDigit => character_complement(rer, CharSet::DecimalDigits),
        // CharacterClassEscape :: s
        // 1. Return the CharSet containing all characters corresponding to
        //    a code point on the right-hand side of the WhiteSpace or
        //    LineTerminator productions.
        Perl::Space => CharSet::WhiteSpaceOrLineTerminator,
        // CharacterClassEscape :: S
        // 1. Let S be the CharSet returned by CharacterClassEscape :: s.
        // 2. Return CharacterComplement(rer, S).
        Perl::NotSpace => character_complement(rer, CharSet::WhiteSpaceOrLineTerminator),
        // CharacterClassEscape :: w
        // 1. Return MaybeSimpleCaseFolding(rer, WordCharacters(rer)).
        Perl::Word => maybe_simple_case_folding(rer, word_characters(rer)),
        // CharacterClassEscape :: W
        // 1. Let S be the CharSet returned by CharacterClassEscape :: w.
        // 2. Return CharacterComplement(rer, S).
        Perl::NotWord => {
            character_complement(rer, maybe_simple_case_folding(rer, word_characters(rer)))
        }
    }
}

/// CompileToCharSet (§22.2.2.9) of CharacterClassEscape :: `p{`
/// UnicodePropertyValueExpression `}` and `P{` ... `}`.
fn property_class_escape(rer: RegExpRecord, p: ast::Property) -> CharSet {
    // CharacterClassEscape :: p{ UnicodePropertyValueExpression }
    // 1. Return CompileToCharSet of UnicodePropertyValueExpression with
    //    argument rer.
    // UnicodePropertyValueExpression, both forms: the property p (or
    // General_Category) and the value v (or s) the parser resolved
    // (UnicodeMatchProperty, UnicodeMatchPropertyValue); "Let A be the
    // CharSet containing all Unicode code points whose character database
    // definition includes the property p with value v" (with value "True"
    // for a binary property). "Return MaybeSimpleCaseFolding(rer, A)."
    let s = maybe_simple_case_folding(rer, property_char_set(p.value));
    if p.negated {
        // CharacterClassEscape :: P{ UnicodePropertyValueExpression }
        // 1. Let S be CompileToCharSet of UnicodePropertyValueExpression
        //    with argument rer.
        // 2. Assert: S contains only single code points.
        // 3. Return CharacterComplement(rer, S).
        character_complement(rer, s)
    } else {
        s
    }
}

/// UpdateModifiers (§22.2.2.7.4), with `add` and `remove` as the parser's
/// bits ([`FLAG_I`], [`FLAG_M`], [`FLAG_S`]) for the letters of each String.
fn update_modifiers(rer: RegExpRecord, add: u8, remove: u8) -> RegExpRecord {
    // 1. Assert: add and remove have no elements in common.
    assert_eq!(add & remove, 0);
    // 2.-7. Let ignoreCase, multiline, dotAll, unicode, unicodeSets and
    //    capturingGroupsCount be rer's fields.
    let mut ignore_case = rer.ignore_case;
    let mut multiline = rer.multiline;
    let mut dot_all = rer.dot_all;
    // 8. If remove contains "i", set ignoreCase to false.
    // 9. Else if add contains "i", set ignoreCase to true.
    if remove & FLAG_I != 0 {
        ignore_case = false;
    } else if add & FLAG_I != 0 {
        ignore_case = true;
    }
    // 10. If remove contains "m", set multiline to false.
    // 11. Else if add contains "m", set multiline to true.
    if remove & FLAG_M != 0 {
        multiline = false;
    } else if add & FLAG_M != 0 {
        multiline = true;
    }
    // 12. If remove contains "s", set dotAll to false.
    // 13. Else if add contains "s", set dotAll to true.
    if remove & FLAG_S != 0 {
        dot_all = false;
    } else if add & FLAG_S != 0 {
        dot_all = true;
    }
    // 14. Return the RegExp Record { ... }.
    RegExpRecord {
        ignore_case,
        multiline,
        dot_all,
        ..rer
    }
}

/// One run of the matcher on one input: the AST, the input, and the budget.
struct Run<'a> {
    ast: &'a Ast,
    groups: &'a [(u32, u32, u32)],
    preimages: &'a BTreeMap<u32, Vec<u32>>,
    /// [[Input]] of every MatchState of the run.
    input: &'a [char],
    fuel: Cell<u64>,
    depth: Cell<u32>,
    gave_up: Cell<bool>,
}

/// An index as the specification's integers, which may go below 0.
fn int(i: usize) -> i64 {
    i64::try_from(i).unwrap_or(i64::MAX)
}

impl<'a> Run<'a> {
    fn node(&self, id: NodeId) -> Node {
        self.ast.nodes[id as usize]
    }

    /// Spends one unit of fuel and enters one level of nesting, or gives
    /// the run up.
    fn enter(&self) -> bool {
        if self.gave_up.get() {
            return false;
        }
        let fuel = self.fuel.get();
        let depth = self.depth.get();
        if fuel == 0 || depth >= MAX_DEPTH {
            self.gave_up.set(true);
            return false;
        }
        self.fuel.set(fuel - 1);
        self.depth.set(depth + 1);
        true
    }

    /// A Matcher with the steps `f`, which counts against the budget.
    fn new_matcher<'r, F>(&'r self, f: F) -> Matcher<'r>
    where
        F: for<'c> Fn(&MatchState, Cont<'c>) -> Res + 'r,
    {
        Box::new(move |x: &MatchState, c: Cont<'_>| {
            if !self.enter() {
                return None;
            }
            let r = f(x, c);
            self.depth.set(self.depth.get().saturating_sub(1));
            r
        })
    }

    /// CountLeftCapturingParensBefore (§22.2.1.3) of a parse node starting
    /// at byte `start`: the capturing groups (Atom :: `(` GroupSpecifier opt
    /// Disjunction `)`) that occur before the node or contain it, which are
    /// the groups whose `(` comes before the node's first character (the
    /// parser's spans nest as the parse nodes do).
    fn count_left_capturing_parens_before(&self, start: u32) -> usize {
        self.groups.iter().filter(|g| g.0 < start).count()
    }

    /// CountLeftCapturingParensWithin (§22.2.1.2): the capturing groups
    /// contained in the node.
    fn count_left_capturing_parens_within(&self, node: &Node) -> usize {
        self.groups
            .iter()
            .filter(|g| node.start <= g.0 && g.1 <= node.end)
            .count()
    }

    // ---- 22.2.2.2 CompilePattern ----

    /// CompilePattern (§22.2.2.2), Pattern :: Disjunction. The closure
    /// takes the start index; Input is the run's.
    fn compile_pattern<'r>(&'r self, rer: RegExpRecord) -> impl Fn(usize) -> Res + 'r {
        // 1. Let m be CompileSubpattern of Disjunction with arguments rer and
        //    forward.
        let m = self.compile_subpattern(self.ast.root, rer, Direction::Forward);
        // 2. Return a new Abstract Closure with parameters (Input, index)
        //    that captures rer and m and performs the following steps when
        //    called:
        move |index: usize| {
            // a. Assert: Input is a List of characters.
            // b. Assert: 0 ≤ index ≤ the number of elements in Input.
            assert!(index <= self.input.len());
            // c. Let c be a new MatcherContinuation with parameters (y) that
            //    captures nothing and performs the following steps when
            //    called:
            //    i. Assert: y is a MatchState.
            //    ii. Return y.
            let c = |y: &MatchState| -> Res { Some(y.clone()) };
            // d. Let cap be a List of rer.[[CapturingGroupsCount]] undefined
            //    values, indexed 1 through rer.[[CapturingGroupsCount]].
            let cap = vec![None; rer.capturing_groups_count + 1];
            // e. Let x be the MatchState { [[Input]]: Input, [[EndIndex]]:
            //    index, [[Captures]]: cap }.
            let x = MatchState {
                end_index: index,
                captures: cap,
            };
            // f. Return m(x, c).
            m(&x, &c)
        }
    }

    // ---- 22.2.2.3 CompileSubpattern ----

    /// CompileSubpattern (§22.2.2.3) of the Disjunction, Alternative or Term
    /// at `id`, and CompileAtom for an atom.
    fn compile_subpattern<'r>(
        &'r self,
        id: NodeId,
        rer: RegExpRecord,
        direction: Direction,
    ) -> Matcher<'r> {
        let node = self.node(id);
        match node.kind {
            NodeKind::Alt { first, len } => {
                // Disjunction :: Alternative | Disjunction
                // The fold from the right: m2 is the Disjunction of the
                // alternatives after m1's.
                let alts = self.ast.list(first, len);
                let (&last, init) = alts.split_last().expect("an Alt has alternatives");
                let mut m2 = self.compile_subpattern(last, rer, direction);
                for &alt in init.iter().rev() {
                    // 1. Let m1 be CompileSubpattern of Alternative with
                    //    arguments rer and direction.
                    let m1 = self.compile_subpattern(alt, rer, direction);
                    // 2. Let m2 be CompileSubpattern of Disjunction with
                    //    arguments rer and direction.
                    // 3. Return MatchTwoAlternatives(m1, m2).
                    m2 = self.match_two_alternatives(m1, m2);
                }
                m2
            }
            // Alternative :: [empty]
            // 1. Return EmptyMatcher().
            NodeKind::Empty => self.empty_matcher(),
            NodeKind::Concat { first, len } => {
                // Alternative :: Alternative Term
                // The fold from the left, from Alternative :: [empty].
                let mut m1 = self.empty_matcher();
                for &term in self.ast.list(first, len) {
                    // 1. Let m1 be CompileSubpattern of Alternative with
                    //    arguments rer and direction.
                    // 2. Let m2 be CompileSubpattern of Term with arguments
                    //    rer and direction.
                    let m2 = self.compile_subpattern(term, rer, direction);
                    // 3. Return MatchSequence(m1, m2, direction).
                    m1 = self.match_sequence(m1, m2, direction);
                }
                m1
            }
            // Term :: Assertion
            // 1. Return CompileAssertion of Assertion with argument rer.
            NodeKind::Assert(_) | NodeKind::Look { .. } => self.compile_assertion(id, rer),
            NodeKind::Repeat {
                min,
                max,
                greedy,
                body,
            } => {
                // Term :: Atom Quantifier
                // 1. Let m be CompileAtom of Atom with arguments rer and
                //    direction.
                let m = self.compile_atom(body, rer, direction);
                // 2. Let q be CompileQuantifier of Quantifier: the parser
                //    computed [[Min]], [[Max]] (None for +∞) and [[Greedy]]
                //    (CompileQuantifier, CompileQuantifierPrefix).
                // 3. Assert: q.[[Min]] ≤ q.[[Max]].
                assert!(max.is_none_or(|m| min <= m));
                // 4. Let parenIndex be CountLeftCapturingParensBefore(Term).
                let paren_index = self.count_left_capturing_parens_before(node.start);
                // 5. Let parenCount be CountLeftCapturingParensWithin(Atom).
                let paren_count = self.count_left_capturing_parens_within(&self.node(body));
                // 6. Return a new Matcher with parameters (x, c) that captures
                //    m, q, parenIndex, and parenCount and performs the
                //    following steps when called:
                self.new_matcher(move |x, c| {
                    // a. Assert: x is a MatchState.
                    // b. Assert: c is a MatcherContinuation.
                    // c. Return RepeatMatcher(m, q.[[Min]], q.[[Max]],
                    //    q.[[Greedy]], x, c, parenIndex, parenCount).
                    self.repeat_matcher(&m, min, max, greedy, x, c, paren_index, paren_count)
                })
            }
            // Term :: Atom
            // 1. Return CompileAtom of Atom with arguments rer and direction.
            _ => self.compile_atom(id, rer, direction),
        }
    }

    /// RepeatMatcher (§22.2.2.3.1); `max` is `None` for +∞.
    #[allow(clippy::too_many_arguments, reason = "the specification's parameters")]
    fn repeat_matcher(
        &self,
        m: &Matcher<'_>,
        min: u64,
        max: Option<u64>,
        greedy: bool,
        x: &MatchState,
        c: Cont<'_>,
        paren_index: usize,
        paren_count: usize,
    ) -> Res {
        // 1. If max = 0, return c(x).
        if max == Some(0) {
            return c(x);
        }
        // 2. Let d be a new MatcherContinuation with parameters (y) that
        //    captures m, min, max, greedy, x, c, parenIndex, and parenCount
        //    and performs the following steps when called:
        let d = |y: &MatchState| -> Res {
            // a. Assert: y is a MatchState.
            // b. If min = 0 and y.[[EndIndex]] = x.[[EndIndex]], return
            //    failure.
            if min == 0 && y.end_index == x.end_index {
                return None;
            }
            // c. If min = 0, let min2 be 0; else let min2 be min - 1.
            let min2 = if min == 0 { 0 } else { min - 1 };
            // d. If max = +∞, let max2 be +∞; else let max2 be max - 1.
            let max2 = max.map(|max| max - 1);
            // e. Return RepeatMatcher(m, min2, max2, greedy, y, c,
            //    parenIndex, parenCount).
            self.repeat_matcher(m, min2, max2, greedy, y, c, paren_index, paren_count)
        };
        // 3. Let cap be a copy of x.[[Captures]].
        let mut cap = x.captures.clone();
        // 4. For each integer k in the inclusive interval from parenIndex + 1
        //    to parenIndex + parenCount, set cap[k] to undefined.
        for k in &mut cap[paren_index + 1..=paren_index + paren_count] {
            *k = None;
        }
        // 5. Let Input be x.[[Input]].
        // 6. Let e be x.[[EndIndex]].
        let e = x.end_index;
        // 7. Let xr be the MatchState { [[Input]]: Input, [[EndIndex]]: e,
        //    [[Captures]]: cap }.
        let xr = MatchState {
            end_index: e,
            captures: cap,
        };
        // 8. If min ≠ 0, return m(xr, d).
        if min != 0 {
            return m(&xr, &d);
        }
        // 9. If greedy is false, then
        if !greedy {
            // a. Let z be c(x).
            let z = c(x);
            // b. If z is not failure, return z.
            if z.is_some() {
                return z;
            }
            // c. Return m(xr, d).
            return m(&xr, &d);
        }
        // 10. Let z be m(xr, d).
        let z = m(&xr, &d);
        // 11. If z is not failure, return z.
        if z.is_some() {
            return z;
        }
        // 12. Return c(x).
        c(x)
    }

    /// EmptyMatcher (§22.2.2.3.2).
    fn empty_matcher<'r>(&'r self) -> Matcher<'r> {
        // 1. Return a new Matcher with parameters (x, c) that captures
        //    nothing and performs the following steps when called:
        self.new_matcher(|x, c| {
            // a. Assert: x is a MatchState.
            // b. Assert: c is a MatcherContinuation.
            // c. Return c(x).
            c(x)
        })
    }

    /// MatchTwoAlternatives (§22.2.2.3.3).
    fn match_two_alternatives<'r>(&'r self, m1: Matcher<'r>, m2: Matcher<'r>) -> Matcher<'r> {
        // 1. Return a new Matcher with parameters (x, c) that captures m1 and
        //    m2 and performs the following steps when called:
        self.new_matcher(move |x, c| {
            // a. Assert: x is a MatchState.
            // b. Assert: c is a MatcherContinuation.
            // c. Let r be m1(x, c).
            let r = m1(x, c);
            // d. If r is not failure, return r.
            if r.is_some() {
                return r;
            }
            // e. Return m2(x, c).
            m2(x, c)
        })
    }

    /// MatchSequence (§22.2.2.3.4).
    fn match_sequence<'r>(
        &'r self,
        m1: Matcher<'r>,
        m2: Matcher<'r>,
        direction: Direction,
    ) -> Matcher<'r> {
        // 1. If direction is forward, then
        if direction == Direction::Forward {
            // a. Return a new Matcher with parameters (x, c) that captures m1
            //    and m2 and performs the following steps when called:
            return self.new_matcher(move |x, c| {
                // i. Assert: x is a MatchState.
                // ii. Assert: c is a MatcherContinuation.
                // iii. Let d be a new MatcherContinuation with parameters (y)
                //      that captures c and m2 and performs the following
                //      steps when called:
                //      1. Assert: y is a MatchState.
                //      2. Return m2(y, c).
                let d = |y: &MatchState| -> Res { m2(y, c) };
                // iv. Return m1(x, d).
                m1(x, &d)
            });
        }
        // 2. Assert: direction is backward.
        assert_eq!(direction, Direction::Backward);
        // 3. Return a new Matcher with parameters (x, c) that captures m1 and
        //    m2 and performs the following steps when called:
        self.new_matcher(move |x, c| {
            // a. Assert: x is a MatchState.
            // b. Assert: c is a MatcherContinuation.
            // c. Let d be a new MatcherContinuation with parameters (y) that
            //    captures c and m1 and performs the following steps when
            //    called:
            //    i. Assert: y is a MatchState.
            //    ii. Return m1(y, c).
            let d = |y: &MatchState| -> Res { m1(y, c) };
            // d. Return m2(x, d).
            m2(x, &d)
        })
    }

    // ---- 22.2.2.4 CompileAssertion ----

    /// CompileAssertion (§22.2.2.4) of the Assertion at `id`.
    fn compile_assertion<'r>(&'r self, id: NodeId, rer: RegExpRecord) -> Matcher<'r> {
        let input = self.input;
        match self.node(id).kind {
            // Assertion :: ^
            // 1. Return a new Matcher with parameters (x, c) that captures
            //    rer and performs the following steps when called:
            NodeKind::Assert(Assertion::Start) => self.new_matcher(move |x, c| {
                // a. Assert: x is a MatchState.
                // b. Assert: c is a MatcherContinuation.
                // c. Let Input be x.[[Input]].
                // d. Let e be x.[[EndIndex]].
                let e = x.end_index;
                // e. If e = 0, or if rer.[[Multiline]] is true and the
                //    character Input[e - 1] is matched by LineTerminator,
                //    then
                if e == 0 || (rer.multiline && is_line_terminator(u32::from(input[e - 1]))) {
                    // i. Return c(x).
                    return c(x);
                }
                // f. Return failure.
                None
            }),
            // Assertion :: $
            // 1. Return a new Matcher with parameters (x, c) that captures
            //    rer and performs the following steps when called:
            NodeKind::Assert(Assertion::End) => self.new_matcher(move |x, c| {
                // a. Assert: x is a MatchState.
                // b. Assert: c is a MatcherContinuation.
                // c. Let Input be x.[[Input]].
                // d. Let e be x.[[EndIndex]].
                let e = x.end_index;
                // e. Let InputLength be the number of elements in Input.
                let input_length = input.len();
                // f. If e = InputLength, or if rer.[[Multiline]] is true and
                //    the character Input[e] is matched by LineTerminator,
                //    then
                if e == input_length || (rer.multiline && is_line_terminator(u32::from(input[e]))) {
                    // i. Return c(x).
                    return c(x);
                }
                // g. Return failure.
                None
            }),
            // Assertion :: \b
            // 1. Return a new Matcher with parameters (x, c) that captures
            //    rer and performs the following steps when called:
            NodeKind::Assert(Assertion::WordBoundary) => self.new_matcher(move |x, c| {
                // a. Assert: x is a MatchState.
                // b. Assert: c is a MatcherContinuation.
                // c. Let Input be x.[[Input]].
                // d. Let e be x.[[EndIndex]].
                let e = int(x.end_index);
                // e. Let a be IsWordChar(rer, Input, e - 1).
                let a = self.is_word_char(rer, e - 1);
                // f. Let b be IsWordChar(rer, Input, e).
                let b = self.is_word_char(rer, e);
                // g. If a is true and b is false, or if a is false and b is
                //    true, return c(x).
                if (a && !b) || (!a && b) {
                    return c(x);
                }
                // h. Return failure.
                None
            }),
            // Assertion :: \B
            // 1. Return a new Matcher with parameters (x, c) that captures
            //    rer and performs the following steps when called:
            NodeKind::Assert(Assertion::NotWordBoundary) => self.new_matcher(move |x, c| {
                // a. Assert: x is a MatchState.
                // b. Assert: c is a MatcherContinuation.
                // c. Let Input be x.[[Input]].
                // d. Let e be x.[[EndIndex]].
                let e = int(x.end_index);
                // e. Let a be IsWordChar(rer, Input, e - 1).
                let a = self.is_word_char(rer, e - 1);
                // f. Let b be IsWordChar(rer, Input, e).
                let b = self.is_word_char(rer, e);
                // g. If a is true and b is true, or if a is false and b is
                //    false, return c(x).
                if (a && b) || (!a && !b) {
                    return c(x);
                }
                // h. Return failure.
                None
            }),
            NodeKind::Look {
                behind,
                negative,
                body,
            } => {
                // Assertion :: (?= Disjunction ), (?! Disjunction ):
                // 1. Let m be CompileSubpattern of Disjunction with arguments
                //    rer and forward.
                // Assertion :: (?<= Disjunction ), (?<! Disjunction ):
                // 1. Let m be CompileSubpattern of Disjunction with arguments
                //    rer and backward.
                let direction = if behind {
                    Direction::Backward
                } else {
                    Direction::Forward
                };
                let m = self.compile_subpattern(body, rer, direction);
                if !negative {
                    // (?= Disjunction ) and (?<= Disjunction ):
                    // 2. Return a new Matcher with parameters (x, c) that
                    //    captures m and performs the following steps when
                    //    called:
                    self.new_matcher(move |x, c| {
                        // a. Assert: x is a MatchState.
                        // b. Assert: c is a MatcherContinuation.
                        // c. Let d be a new MatcherContinuation with
                        //    parameters (y) that captures nothing and
                        //    performs the following steps when called:
                        //    i. Assert: y is a MatchState.
                        //    ii. Return y.
                        let d = |y: &MatchState| -> Res { Some(y.clone()) };
                        // d. Let r be m(x, d).
                        let r = m(x, &d);
                        // e. If r is failure, return failure.
                        // f. Assert: r is a MatchState.
                        let r = r?;
                        // g. Let cap be r.[[Captures]].
                        let cap = r.captures;
                        // h. Let Input be x.[[Input]].
                        // i. Let xe be x.[[EndIndex]].
                        let xe = x.end_index;
                        // j. Let z be the MatchState { [[Input]]: Input,
                        //    [[EndIndex]]: xe, [[Captures]]: cap }.
                        let z = MatchState {
                            end_index: xe,
                            captures: cap,
                        };
                        // k. Return c(z).
                        c(&z)
                    })
                } else {
                    // (?! Disjunction ) and (?<! Disjunction ):
                    // 2. Return a new Matcher with parameters (x, c) that
                    //    captures m and performs the following steps when
                    //    called:
                    self.new_matcher(move |x, c| {
                        // a. Assert: x is a MatchState.
                        // b. Assert: c is a MatcherContinuation.
                        // c. Let d be a new MatcherContinuation with
                        //    parameters (y) that captures nothing and
                        //    performs the following steps when called:
                        //    i. Assert: y is a MatchState.
                        //    ii. Return y.
                        let d = |y: &MatchState| -> Res { Some(y.clone()) };
                        // d. Let r be m(x, d).
                        let r = m(x, &d);
                        // e. If r is not failure, return failure.
                        if r.is_some() {
                            return None;
                        }
                        // f. Return c(x).
                        c(x)
                    })
                }
            }
            k => unreachable!("not an assertion: {k:?}"),
        }
    }

    /// IsWordChar (§22.2.2.4.1).
    fn is_word_char(&self, rer: RegExpRecord, e: i64) -> bool {
        // 1. Let InputLength be the number of elements in Input.
        let input_length = int(self.input.len());
        // 2. If e = -1 or e = InputLength, return false.
        if e == -1 || e == input_length {
            return false;
        }
        // 3. Let c be the character Input[e].
        let c = self.input[usize::try_from(e).expect("0 <= e < InputLength")];
        // 4. If WordCharacters(rer) contains c, return true.
        if word_characters(rer).contains(u32::from(c)) {
            return true;
        }
        // 5. Return false.
        false
    }

    // ---- 22.2.2.7 CompileAtom ----

    /// CompileAtom (§22.2.2.7) of the Atom at `id`.
    fn compile_atom<'r>(
        &'r self,
        id: NodeId,
        rer: RegExpRecord,
        direction: Direction,
    ) -> Matcher<'r> {
        let node = self.node(id);
        match node.kind {
            // Atom :: PatternCharacter, and AtomEscape :: CharacterEscape
            // (the parser computed the CharacterValue):
            // 1. Let ch be the character matched by PatternCharacter (Let cv
            //    be the CharacterValue of CharacterEscape; let ch be the
            //    character whose character value is cv).
            // 2. Let A be a one-element CharSet containing the character ch.
            // 3. Return CharacterSetMatcher(rer, A, false, direction).
            NodeKind::Char(ch) => {
                self.character_set_matcher(rer, CharSet::One(ch), false, direction)
            }
            // Atom :: .
            NodeKind::Dot => {
                // 1. Let A be AllCharacters(rer).
                let mut a = all_characters(rer);
                // 2. If rer.[[DotAll]] is not true, then
                if !rer.dot_all {
                    // a. Remove from A all characters corresponding to a code
                    //    point on the right-hand side of the LineTerminator
                    //    production.
                    a = CharSet::Difference(Box::new(a), Box::new(CharSet::LineTerminator));
                }
                // 3. Return CharacterSetMatcher(rer, A, false, direction).
                self.character_set_matcher(rer, a, false, direction)
            }
            // AtomEscape :: CharacterClassEscape
            NodeKind::Perl(p) => {
                // 1. Let cs be CompileToCharSet of CharacterClassEscape with
                //    argument rer.
                let cs = character_class_escape(rer, p);
                // 2. If rer.[[UnicodeSets]] is false, or if every
                //    CharSetElement of cs consists of a single character
                //    (including if cs is empty), return
                //    CharacterSetMatcher(rer, cs, false, direction).
                assert!(!rer.unicode_sets);
                self.character_set_matcher(rer, cs, false, direction)
            }
            // AtomEscape :: CharacterClassEscape, `\p{...}` and `\P{...}`:
            // as above.
            NodeKind::Property(p) => {
                let cs = property_class_escape(rer, p);
                assert!(!rer.unicode_sets);
                self.character_set_matcher(rer, cs, false, direction)
            }
            // Atom :: CharacterClass
            NodeKind::Class {
                negated,
                first,
                len,
            } => {
                // 1. Let cc be CompileCharacterClass of CharacterClass with
                //    argument rer.
                let (cs, invert) = self.compile_character_class(rer, negated, first, len);
                // 2. Let cs be cc.[[CharSet]].
                // 3. If rer.[[UnicodeSets]] is false, or if every
                //    CharSetElement of cs consists of a single character
                //    (including if cs is empty), return
                //    CharacterSetMatcher(rer, cs, cc.[[Invert]], direction).
                assert!(!rer.unicode_sets);
                self.character_set_matcher(rer, cs, invert, direction)
            }
            // Atom :: ( GroupSpecifier opt Disjunction )
            NodeKind::Group {
                capture: Some(index),
                body,
            } => {
                // 1. Let m be CompileSubpattern of Disjunction with arguments
                //    rer and direction.
                let m = self.compile_subpattern(body, rer, direction);
                // 2. Let parenIndex be CountLeftCapturingParensBefore(Atom).
                let paren_index = self.count_left_capturing_parens_before(node.start);
                // The parser numbers groups in the same order.
                assert_eq!(paren_index + 1, index as usize);
                // 3. Return a new Matcher with parameters (x, c) that captures
                //    direction, m, and parenIndex and performs the following
                //    steps when called:
                self.new_matcher(move |x, c| {
                    // a. Assert: x is a MatchState.
                    // b. Assert: c is a MatcherContinuation.
                    // c. Let d be a new MatcherContinuation with parameters
                    //    (y) that captures x, c, direction, and parenIndex and
                    //    performs the following steps when called:
                    let d = |y: &MatchState| -> Res {
                        // i. Assert: y is a MatchState.
                        // ii. Let cap be a copy of y.[[Captures]].
                        let mut cap = y.captures.clone();
                        // iii. Let Input be x.[[Input]].
                        // iv. Let xe be x.[[EndIndex]].
                        let xe = x.end_index;
                        // v. Let ye be y.[[EndIndex]].
                        let ye = y.end_index;
                        let r = if direction == Direction::Forward {
                            // vi. If direction is forward, then
                            //     1. Assert: xe ≤ ye.
                            assert!(xe <= ye);
                            //     2. Let r be the CaptureRange
                            //        { [[StartIndex]]: xe, [[EndIndex]]: ye }.
                            CaptureRange {
                                start_index: xe,
                                end_index: ye,
                            }
                        } else {
                            // vii. Else,
                            //      1. Assert: direction is backward.
                            //      2. Assert: ye ≤ xe.
                            assert!(ye <= xe);
                            //      3. Let r be the CaptureRange
                            //         { [[StartIndex]]: ye, [[EndIndex]]: xe }.
                            CaptureRange {
                                start_index: ye,
                                end_index: xe,
                            }
                        };
                        // viii. Set cap[parenIndex + 1] to r.
                        cap[paren_index + 1] = Some(r);
                        // ix. Let z be the MatchState { [[Input]]: Input,
                        //     [[EndIndex]]: ye, [[Captures]]: cap }.
                        let z = MatchState {
                            end_index: ye,
                            captures: cap,
                        };
                        // x. Return c(z).
                        c(&z)
                    };
                    // d. Return m(x, d).
                    m(x, &d)
                })
            }
            // Atom :: (? RegularExpressionModifiers : Disjunction ), with
            // both lists empty: `(?:` Disjunction `)`.
            // 1. Let addModifiers be the source text matched by
            //    RegularExpressionModifiers.
            // 2. Let removeModifiers be the empty String.
            // 3. Let modifiedRer be UpdateModifiers(rer,
            //    CodePointsToString(addModifiers), removeModifiers).
            // 4. Return CompileSubpattern of Disjunction with arguments
            //    modifiedRer and direction.
            NodeKind::Group {
                capture: None,
                body,
            } => self.compile_subpattern(body, update_modifiers(rer, 0, 0), direction),
            // Atom :: (? RegularExpressionModifiers : Disjunction ) and
            // Atom :: (? RegularExpressionModifiers - RegularExpressionModifiers
            // : Disjunction ):
            // 1. Let addModifiers be the source text matched by the first
            //    RegularExpressionModifiers.
            // 2. Let removeModifiers be the source text matched by the
            //    second RegularExpressionModifiers (or the empty String).
            // 3. Let modifiedRer be UpdateModifiers(rer,
            //    CodePointsToString(addModifiers),
            //    CodePointsToString(removeModifiers)).
            // 4. Return CompileSubpattern of Disjunction with arguments
            //    modifiedRer and direction.
            NodeKind::Modified { add, remove, body } => {
                self.compile_subpattern(body, update_modifiers(rer, add, remove), direction)
            }
            // AtomEscape :: DecimalEscape
            NodeKind::Backref(n) => {
                // 1. Let n be the CapturingGroupNumber of DecimalEscape.
                let n = n as usize;
                // 2. Assert: n ≤ rer.[[CapturingGroupsCount]].
                assert!(n <= rer.capturing_groups_count);
                // 3. Return BackreferenceMatcher(rer, « n », direction).
                self.backreference_matcher(rer, vec![n], direction)
            }
            // AtomEscape :: k GroupName
            NodeKind::NamedBackref { first, len } => {
                // 1. Let matchingGroupSpecifiers be
                //    GroupSpecifiersThatMatch(GroupName): the groups of the
                //    name, as the parser resolved them.
                let start = first as usize;
                let matching = &self.ast.names[start..start + len as usize];
                // 2. Let parenIndices be a new empty List.
                let mut paren_indices = Vec::new();
                // 3. For each GroupSpecifier groupSpecifier of
                //    matchingGroupSpecifiers, do
                for &(_, group) in matching {
                    // a. Let parenIndex be
                    //    CountLeftCapturingParensBefore(groupSpecifier): the
                    //    GroupSpecifier `?<name>` follows its group's `(`, so
                    //    the group contains it and counts.
                    let &(group_start, _, _) = self
                        .groups
                        .iter()
                        .find(|g| g.2 == group)
                        .expect("a named group exists");
                    let paren_index = self.count_left_capturing_parens_before(group_start + 1);
                    assert_eq!(paren_index, group as usize);
                    // b. Append parenIndex to parenIndices.
                    paren_indices.push(paren_index);
                }
                // 4. Return BackreferenceMatcher(rer, parenIndices,
                //    direction).
                self.backreference_matcher(rer, paren_indices, direction)
            }
            k => unreachable!("not an atom, or refused by Reference::new: {k:?}"),
        }
    }

    /// CompileCharacterClass (§22.2.2.8): [[CharSet]] and [[Invert]].
    fn compile_character_class(
        &self,
        rer: RegExpRecord,
        negated: bool,
        first: u32,
        len: u32,
    ) -> (CharSet, bool) {
        // CharacterClass :: [ ClassContents ] and [^ ClassContents ]:
        // 1. Let A be CompileToCharSet of ClassContents with argument rer.
        //
        // CompileToCharSet of ClassContents (§22.2.2.9): ClassContents ::
        // [empty] is the empty CharSet; NonemptyClassRanges and
        // NonemptyClassRangesNoDash are the union of their ClassAtoms'
        // CharSets and of CharacterRange(A, B) for each range, which the
        // parser lists as items (its CharacterValues computed). The unions
        // are collected as one flat list of members (see CharSet::Union);
        // with no items it is empty, the empty CharSet.
        let mut members = Vec::new();
        for item in self.ast.items(first, len) {
            let set = match *item {
                // ClassAtom :: -, ClassAtomNoDash :: SourceCharacter but not
                // one of \ or ] or -, ClassEscape :: b, -, CharacterEscape:
                // 1. Return the CharSet containing the single character.
                ClassItem::Char(c) => CharSet::One(c),
                // ClassAtom - ClassAtom:
                // 4. Let D be CharacterRange(A, B).
                // CharacterRange (§22.2.2.9.1):
                // 4. Let i be the character value of character a.
                // 5. Let j be the character value of character b.
                // 6. Assert: i ≤ j.
                // 7. Return the CharSet containing all characters with a
                //    character value in the inclusive interval from i to j.
                ClassItem::Range(i, j) => {
                    assert!(i <= j);
                    CharSet::Range(i, j)
                }
                // ClassEscape :: CharacterClassEscape.
                ClassItem::Perl(p) => character_class_escape(rer, p),
                // ClassEscape :: CharacterClassEscape, `\p{...}` and `\P{...}`.
                ClassItem::Property(p) => property_class_escape(rer, p),
            };
            // Return the union of CharSets A and B.
            members.push(set);
        }
        let a = CharSet::Union(members);
        if negated {
            // CharacterClass :: [^ ClassContents ]
            // 2. If rer.[[UnicodeSets]] is true, then ... (never: no `v`).
            assert!(!rer.unicode_sets);
            // 3. Return the Record { [[CharSet]]: A, [[Invert]]: true }.
            (a, true)
        } else {
            // CharacterClass :: [ ClassContents ]
            // 2. Return the Record { [[CharSet]]: A, [[Invert]]: false }.
            (a, false)
        }
    }

    /// CharacterSetMatcher (§22.2.2.7.1).
    fn character_set_matcher<'r>(
        &'r self,
        rer: RegExpRecord,
        a: CharSet,
        invert: bool,
        direction: Direction,
    ) -> Matcher<'r> {
        // 1. If rer.[[UnicodeSets]] is true, then ... (never: no `v`).
        assert!(!rer.unicode_sets);
        let input = self.input;
        let preimages = self.preimages;
        // 2. Return a new Matcher with parameters (x, c) that captures rer,
        //    A, invert, and direction and performs the following steps when
        //    called:
        self.new_matcher(move |x, c| {
            // a. Assert: x is a MatchState.
            // b. Assert: c is a MatcherContinuation.
            // c. Let Input be x.[[Input]].
            // d. Let e be x.[[EndIndex]].
            let e = int(x.end_index);
            // e. If direction is forward, let f be e + 1.
            // f. Else, let f be e - 1.
            let f = if direction == Direction::Forward {
                e + 1
            } else {
                e - 1
            };
            // g. Let InputLength be the number of elements in Input.
            let input_length = int(input.len());
            // h. If f < 0 or f > InputLength, return failure.
            if f < 0 || f > input_length {
                return None;
            }
            // i. Let index be min(e, f).
            let index = usize::try_from(e.min(f)).expect("0 <= min(e, f)");
            // j. Let ch be the character Input[index].
            let ch = u32::from(input[index]);
            // k. Let cc be Canonicalize(rer, ch).
            let cc = canonicalize(rer, ch);
            // l. If there exists a CharSetElement in A containing exactly one
            //    character a such that Canonicalize(rer, a) is cc, let found
            //    be true; else let found be false.
            //    Without `i` Canonicalize is the identity, so a is cc. Under
            //    `i` it is simple case folding: the characters it maps to cc
            //    are cc itself (a folding has no mapping of its own, so it is
            //    its own Canonicalize; the tables' generator checks this) and
            //    the characters whose mapping is cc.
            let found = a.contains(cc)
                || (rer.ignore_case
                    && preimages
                        .get(&cc)
                        .is_some_and(|v| v.iter().any(|&x| a.contains(x))));
            debug_assert!(!rer.ignore_case || canonicalize(rer, cc) == cc);
            // m. If invert is false and found is false, return failure.
            if !invert && !found {
                return None;
            }
            // n. If invert is true and found is true, return failure.
            if invert && found {
                return None;
            }
            // o. Let cap be x.[[Captures]].
            let cap = x.captures.clone();
            // p. Let y be the MatchState { [[Input]]: Input, [[EndIndex]]: f,
            //    [[Captures]]: cap }.
            let y = MatchState {
                end_index: usize::try_from(f).expect("0 <= f"),
                captures: cap,
            };
            // q. Return c(y).
            c(&y)
        })
    }

    /// BackreferenceMatcher (§22.2.2.7.2).
    fn backreference_matcher<'r>(
        &'r self,
        rer: RegExpRecord,
        ns: Vec<usize>,
        direction: Direction,
    ) -> Matcher<'r> {
        let input = self.input;
        // 1. Return a new Matcher with parameters (x, c) that captures rer,
        //    ns, and direction and performs the following steps when called:
        self.new_matcher(move |x, c| {
            // a. Assert: x is a MatchState.
            // b. Assert: c is a MatcherContinuation.
            // c. Let Input be x.[[Input]].
            // d. Let cap be x.[[Captures]].
            let cap = &x.captures;
            // e. Let r be undefined.
            let mut r: Option<CaptureRange> = None;
            // f. For each integer n of ns, do
            for &n in &ns {
                // i. If cap[n] is not undefined, then
                if let Some(v) = cap[n] {
                    // 1. Assert: r is undefined.
                    assert!(r.is_none(), "two groups of one name participated");
                    // 2. Set r to cap[n].
                    r = Some(v);
                }
            }
            // g. If r is undefined, return c(x).
            let Some(r) = r else {
                return c(x);
            };
            // h. Let e be x.[[EndIndex]].
            let e = int(x.end_index);
            // i. Let rs be r.[[StartIndex]].
            let rs = r.start_index;
            // j. Let re be r.[[EndIndex]].
            let re = r.end_index;
            // k. Let len be re - rs.
            let len = re - rs;
            // l. If direction is forward, let f be e + len.
            // m. Else, let f be e - len.
            let f = if direction == Direction::Forward {
                e + int(len)
            } else {
                e - int(len)
            };
            // n. Let InputLength be the number of elements in Input.
            let input_length = int(input.len());
            // o. If f < 0 or f > InputLength, return failure.
            if f < 0 || f > input_length {
                return None;
            }
            // p. Let g be min(e, f).
            let g = usize::try_from(e.min(f)).expect("0 <= min(e, f)");
            // q. If there exists an integer i in the interval from 0
            //    (inclusive) to len (exclusive) such that Canonicalize(rer,
            //    Input[rs + i]) is not Canonicalize(rer, Input[g + i]),
            //    return failure.
            if (0..len).any(|i| {
                canonicalize(rer, u32::from(input[rs + i]))
                    != canonicalize(rer, u32::from(input[g + i]))
            }) {
                return None;
            }
            // r. Let y be the MatchState { [[Input]]: Input, [[EndIndex]]: f,
            //    [[Captures]]: cap }.
            let y = MatchState {
                end_index: usize::try_from(f).expect("0 <= f"),
                captures: cap.clone(),
            };
            // s. Return c(y).
            c(&y)
        })
    }
}

#[cfg(test)]
mod tests;
