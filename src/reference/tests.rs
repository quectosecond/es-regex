//! The reference matcher on the specification's corner cases: the capture
//! reset and the empty check of RepeatMatcher, the atomicity of a positive
//! lookahead, lookbehind matching backwards, backreferences to groups that
//! did not participate, duplicate named groups, modifiers, the assertions,
//! the class escapes and the step budget.

use super::*;
use alloc::string::String;
use std::thread;

/// Runs `f` on a thread with a large stack, as every caller of the
/// reference matcher must (its recursion is the specification's).
fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("join")
}

fn run(p: &str, s: &str, o: &Options) -> Option<bool> {
    let r = Reference::new(p, o).unwrap_or_else(|e| panic!("{p:?} refused: {e}"));
    let s = String::from(s);
    big_stack(move || r.is_match(&s, 1_000_000))
}

fn m(p: &str, s: &str) -> bool {
    run(p, s, &Options::default()).unwrap_or_else(|| panic!("{p:?} on {s:?}: undecided"))
}

fn with(p: &str, s: &str, multiline: bool, dot_all: bool) -> bool {
    let mut o = Options::new();
    o.multiline = multiline;
    o.dot_all = dot_all;
    run(p, s, &o).unwrap_or_else(|| panic!("{p:?} on {s:?}: undecided"))
}

/// `ARCHITECTURE.md`, "Backreferences": the cases that the set semantics
/// does not see, each checked against RepeatMatcher by hand there.
#[test]
fn backreference_corner_cases() {
    // The second iteration resets group 1 (RepeatMatcher step 4), so `\1`
    // is undefined and matches empty.
    assert!(m(r"^(?:(a)|b)*\1$", "ab"));
    // An iteration past the minimum that matches empty is refused (step
    // 2.b), so the group cannot be reset by an empty iteration and `\1`
    // must match `b` again.
    assert!(!m(r"^(?:(b)|)*\1$", "b"));
    assert!(m(r"^(?:(b)|)*\1$", "bb"));
    // A positive lookahead keeps the captures of its first success and is
    // not re-entered on backtracking.
    assert!(m(r"^(?=(a|ab))\1b$", "ab"));
    assert!(!m(r"^(?=(ab|a))\1b$", "ab"));
    // No backtracking into `(?=` (Note 3 of §22.2.2.4), on an anchored
    // variant of the note's example: the lookahead at 1 keeps its first
    // success, "aaa"; `a*b` ends after the `b` at 4, and `\1` needs "aaa" at
    // 5. A matcher that re-entered the lookahead would take "a" and match.
    assert!(!m(r"^b(?=(a+))a*b\1$", "baaaba"));
    assert!(m(r"^b(?=(a+))a*b\1$", "baaabaaa"));
    // Note 4: a backreference outside a negative lookahead to a group inside
    // it is always undefined.
    assert!(m(r"(.*?)a(?!(a+)b\2c)\2(.*)", "baaabaac"));
    // RepeatMatcher Note 4: `(a*)b\1+` on "baaaac" matches "b".
    assert!(m(r"^(a*)b\1+", "baaaac"));
}

#[test]
fn backreferences_to_groups_that_did_not_participate() {
    // A forward reference: the group is undefined when `\1` runs.
    assert!(m(r"^\1(a)$", "a"));
    assert!(!m(r"^\1(a)$", "aa"));
    // A group in the other alternative.
    assert!(m(r"^(?:(a)|b)\1$", "b"));
    assert!(m(r"^(?:(a)|b)\1$", "aa"));
    assert!(!m(r"^(?:(a)|b)\1$", "a"));
    // A group inside a negative lookahead.
    assert!(m(r"^(?!(x))\1y$", "y"));
    // A group that captured the empty string matches empty.
    assert!(m(r"^(a?)b\1$", "b"));
    assert!(m(r"^(a?)b\1$", "aba"));
    assert!(!m(r"^(a?)b\1$", "ab"));
    // A backreference inside its own group: undefined while the group runs.
    assert!(m(r"^(a\1)$", "a"));
}

#[test]
fn duplicate_named_groups() {
    let p = r"^(?:(?<x>a)|(?<x>b))\k<x>$";
    assert!(m(p, "aa"));
    assert!(m(p, "bb"));
    assert!(!m(p, "ab"));
    assert!(!m(p, "ba"));
    // `\k<x>` before either group: undefined, matches empty.
    assert!(m(r"^\k<x>(?:(?<x>a)|(?<x>b))$", "a"));
    // A numbered reference to the second group of a name.
    assert!(m(r"^(?:(?<x>a)|(?<x>b))\2$", "bb"));
    assert!(m(r"^(?:(?<x>a)|(?<x>b))\2$", "a"));
}

#[test]
fn lookbehind_matches_backwards() {
    assert!(m(r"(?<=ab)c", "abc"));
    assert!(!m(r"(?<=ab)c", "bbc"));
    assert!(!m(r"(?<=ab)c", "c"));
    assert!(m(r"(?<!ab)c", "bbc"));
    assert!(!m(r"(?<!ab)c", "abc"));
    // Backwards, the terms of a sequence run right to left: `(a)` matches
    // before `\1` does, so `\1` sees the capture.
    assert!(m(r"(?<=\1(a))b", "aab"));
    assert!(!m(r"(?<=\1(a))b", "ab"));
    // Forwards the same terms see an undefined group.
    assert!(m(r"(?=\1(a))a", "a"));
    // A greedy quantifier in a lookbehind takes as much as it can,
    // backwards: the later group gets the longer string.
    assert!(!m(r"(?<=(\d+)(\d+))$", "1"));
    assert!(m(r"(?<=(\d+)(\d+))$", "10"));
    assert!(m(r"(?<=^(\d+)(\d+))$", "1053"));
    // Backwards, the terms run right to left (Note 3 of §22.2.2.3): the
    // greedy second group takes "053" and the first "1"; the lookbehind
    // keeps that first success, so the other splits are never tried.
    assert!(m(r"^\d+(?<=(\d+)(\d+))\|\1\|\2$", "1053|1|053"));
    assert!(!m(r"^\d+(?<=(\d+)(\d+))\|\1\|\2$", "1053|105|3"));
    assert!(!m(r"^\d+(?<=(\d+)(\d+))\|\1\|\2$", "1053|10|53"));
    assert!(m(r"(?<=^(\d)(\d\d\d))$", "1053"));
    // Backwards, `\1` to the right of its group runs first and sees it
    // undefined; to the left, it runs after and reads it.
    assert!(m(r"(?<=^(\d\d)\1)$", "10"));
    assert!(!m(r"(?<=^(\d\d)\1)$", "1010"));
    assert!(m(r"(?<=^\1(\d\d))$", "1010"));
    assert!(!m(r"(?<=^\1(\d\d))$", "1053"));
    // Lookbehind at the start of the input.
    assert!(m(r"^(?<!a)b", "b"));
    assert!(!m(r"(?<=a)", ""));
    // Lookbehind over an astral character, one code point.
    assert!(m("(?<=\u{1F600})x", "\u{1F600}x"));
    assert!(m(r"(?<=^.)x", "\u{1F600}x"));
}

#[test]
fn lookahead_and_captures() {
    // Captures made in a positive lookahead are kept after it.
    assert!(m(r"^(?=(a))\1$", "a"));
    assert!(!m(r"^(?=(a))\1$", "aa"));
    assert!(m(r"^(?=(a))a\1$", "aa"));
    // A negative lookahead's captures are dropped.
    assert!(m(r"^(?!(a)b)\1a$", "a"));
    // Nested lookarounds.
    assert!(m(r"^(?=a(?!b))", "ac"));
    assert!(!m(r"^(?=a(?!b))", "ab"));
    assert!(m(r"(?<=(?<!a)b)c", "bc"));
    assert!(!m(r"(?<=(?<!a)b)c", "abc"));
}

#[test]
fn quantifiers() {
    assert!(m(r"^a{2,3}$", "aa"));
    assert!(m(r"^a{2,3}$", "aaa"));
    assert!(!m(r"^a{2,3}$", "aaaa"));
    assert!(!m(r"^a{2,3}$", "a"));
    assert!(m(r"^a{2,}$", "aaaaa"));
    assert!(m(r"^a{0}$", ""));
    assert!(m(r"^(?:a{0})*$", ""));
    assert!(m(r"^a*?$", "aaa"));
    assert!(m(r"^a+?b$", "aab"));
    assert!(m(r"^(?:a|ab)*c$", "ababac"));
    // `(a*)*` cannot loop: RepeatMatcher refuses empty iterations past the
    // minimum.
    assert!(!m(r"^(a*)*b$", "aaaa"));
    assert!(m(r"^(a*)*$", "aaaa"));
    assert!(m(r"^(?:a?){3}a{3}$", "aaa"));
    // A capture inside a quantified group is reset at each iteration (Note
    // 3 of §22.2.2.3.1): the fourth group did not take part in the last
    // iteration.
    assert!(m(r"^(z)((a+)?(b+)?(c))*\4$", "zaacbbbcac"));
    assert!(!m(r"^(z)((a+)?(b+)?(c))*\4b$", "zaacbbbcac"));
}

#[test]
fn assertions() {
    assert!(m("^a$", "a"));
    assert!(!m("^a$", "ba"));
    assert!(!m("^a", "b\na"));
    assert!(with("^a", "b\na", true, false));
    assert!(with("^a", "b\u{2028}a", true, false));
    assert!(with("a$", "a\rb", true, false));
    assert!(!m("a$", "a\rb"));
    assert!(m(r"\ba", "a"));
    assert!(m(r"\ba", "b a"));
    assert!(!m(r"\ba", "ba"));
    assert!(m(r"a\B", "ab"));
    assert!(!m(r"a\B", "a"));
    assert!(!m(r"a\B", "a-"));
    // `é` is no word character for ECMAScript: `\b` lies between it and `a`.
    assert!(m(r"\ba", "\u{E9}a"));
    assert!(m(r"\B\u{E9}", "\u{E9}"));
    assert!(!m(r"^\b$", ""));
    assert!(m(r"^\B$", ""));
    // Modifiers.
    assert!(m("(?m:^a)", "b\na"));
    assert!(!m("(?m:(?-m:^a))", "b\na"));
    assert!(with("(?-m:^a)", "a", true, false));
    assert!(!with("(?-m:^a)", "b\na", true, false));
    assert!(with("(?-m:^)a(?m:$)", "a\n", true, false));
}

#[test]
fn characters_and_classes() {
    assert!(!m("^.$", "\n"));
    assert!(with("^.$", "\n", false, true));
    assert!(m("^(?s:.)$", "\u{2029}"));
    assert!(!m("^(?s:(?-s:.))$", "\u{2029}"));
    // An astral character is one character under `u`.
    assert!(m("^.$", "\u{1F600}"));
    assert!(!m("^..$", "\u{1F600}"));
    assert!(m("^[^a]$", "\u{1F600}"));
    assert!(m("^[^]$", "\n"));
    assert!(!m("^[]$", "a"));
    assert!(m(r"^\d\D\w\W\s\S$", "1-_\u{E9}\u{FEFF}x"));
    assert!(m(
        r"^\s+$",
        " \t\u{B}\u{C}\u{A0}\u{1680}\u{2000}\u{200A}\u{202F}\u{205F}\u{3000}\u{FEFF}"
    ));
    assert!(m(r"^\s+$", "\n\r\u{2028}\u{2029}"));
    assert!(!m(r"^\s$", "\u{180E}"));
    assert!(!m(r"^\s$", "\u{200B}"));
    assert!(m(r"^[\d-]+$", "1-2"));
    assert!(m(r"^[^\d\s]$", "a"));
    assert!(!m(r"^[^\d\s]$", "1"));
    assert!(m(r"^[a-c\u{E9}-\u{EB}]+$", "b\u{EA}"));
    assert!(m(r"^[\u{1F600}-\u{1F64F}]$", "\u{1F601}"));
    assert!(m(r"^\u{1F600}$", "\u{1F600}"));
    assert!(m(r"^\cJ$", "\n"));
    assert!(m(r"^[\b]$", "\u{8}"));
    // A surrogate pair escape is one code point under `u`; a lone
    // surrogate matches nothing a `&str` holds.
    let pair = concat!("^", "\\", "uD83D", "\\", "uDE00", "$");
    assert!(m(pair, "\u{1F600}"));
    let lone = concat!("\\", "uD800");
    assert!(!m(lone, "\u{1F600}\u{D7FF}\u{E000}a"));
    assert!(m(&[lone, "|a"].concat(), "a"));
    let lone_range = concat!("[", "\\", "uD800-", "\\", "uDBFF]");
    assert!(!m(lone_range, "\u{1F600}\u{10000}"));
}

/// The engine's sets (`set.rs`, through the IR) against this module's own
/// transcription of CompileToCharSet, on every Unicode scalar value: the
/// two are written independently so that a set bug cannot hide in both.
#[test]
fn the_engines_sets_agree_with_compile_to_char_set() {
    use crate::ir::{lower, IrKind};
    use crate::nfa::set_contains;
    let rer = |dot_all| RegExpRecord {
        ignore_case: false,
        multiline: false,
        dot_all,
        unicode: true,
        unicode_sets: false,
        capturing_groups_count: 0,
    };
    let dot = |dot_all| {
        let mut a = all_characters(rer(dot_all));
        if !dot_all {
            a = CharSet::Difference(Box::new(a), Box::new(CharSet::LineTerminator));
        }
        a
    };
    let cases: [(&str, bool, CharSet); 12] = [
        (
            r"\d",
            false,
            character_class_escape(rer(false), Perl::Digit),
        ),
        (
            r"\D",
            false,
            character_class_escape(rer(false), Perl::NotDigit),
        ),
        (
            r"\s",
            false,
            character_class_escape(rer(false), Perl::Space),
        ),
        (
            r"\S",
            false,
            character_class_escape(rer(false), Perl::NotSpace),
        ),
        (r"\w", false, character_class_escape(rer(false), Perl::Word)),
        (
            r"\W",
            false,
            character_class_escape(rer(false), Perl::NotWord),
        ),
        (".", false, dot(false)),
        (".", true, dot(true)),
        ("[^]", false, all_characters(rer(false))),
        (
            r"[^\s\d]",
            false,
            character_complement(
                rer(false),
                CharSet::Union(vec![
                    CharSet::WhiteSpaceOrLineTerminator,
                    CharSet::DecimalDigits,
                ]),
            ),
        ),
        (
            r"[\W\d]",
            false,
            CharSet::Union(vec![
                character_class_escape(rer(false), Perl::NotWord),
                CharSet::DecimalDigits,
            ]),
        ),
        (
            r"[a-z\u{E000}-\u{10FFFF}]",
            false,
            CharSet::Union(vec![
                CharSet::Range(0x61, 0x7A),
                CharSet::Range(0xE000, 0x10_FFFF),
            ]),
        ),
    ];
    for (p, dot_all, want) in cases {
        let mut o = Options::new();
        o.dot_all = dot_all;
        let ir = lower(&parse(p, &o).unwrap(), &o).unwrap();
        let IrKind::Set { first, len } = ir.nodes[ir.root as usize].kind else {
            panic!("{p:?}: not a set");
        };
        let set = ir.set(first, len);
        for c in (0..=0x10_FFFFu32).filter_map(char::from_u32) {
            let cp = u32::from(c);
            assert_eq!(
                set_contains(set, cp),
                want.contains(cp),
                "{p:?} (s: {dot_all}) at U+{cp:04X}"
            );
        }
    }
}

/// The reference matcher's verdict and, the pattern being regular (no
/// lookaround, no backreference), the engine's, both against `want`.
fn both(p: &str, s: &str, multiline: bool, want: bool) {
    assert_eq!(
        with(p, s, multiline, false),
        want,
        "reference: {p:?} (m: {multiline}) on {s:?}"
    );
    let mut o = Options::new();
    o.multiline = multiline;
    let r = crate::Regex::with_options(p, &o).unwrap_or_else(|e| panic!("{p:?} refused: {e}"));
    assert_eq!(
        r.is_match(s),
        want,
        "engine: {p:?} (m: {multiline}) on {s:?}"
    );
}

/// LineTerminator is LF, CR, LS and PS (§12.3), for `^` and `$` under `m`
/// and for `.`; NEL (U+0085) is none of them.
#[test]
fn line_terminators() {
    // `^` and `$` under `m` after and before each LineTerminator.
    both("^b", "a\rb", true, true);
    both("^b", "a\u{2029}b", true, true);
    both("a$", "a\n", true, true);
    both("a$", "a\u{2028}b", true, true);
    both("a$", "a\u{2029}b", true, true);
    // NEL is not a LineTerminator.
    both("^b", "a\u{85}b", true, false);
    // Without `m`, `$` is the end of the input only.
    both("^a$", "a\n", false, false);
    // `.` leaves out exactly the LineTerminators.
    both("^.$", "\r", false, false);
    both("^.$", "\u{2028}", false, false);
    both("^.$", "\u{85}", false, true);
}

/// `\s` is WhiteSpace (§12.2: TAB, VT, FF, ZWNBSP and Zs) and
/// LineTerminator: not NEL, nor the information separators.
#[test]
fn white_space() {
    both(r"^\s$", "\u{85}", false, false);
    both(r"^\s$", "\u{2005}", false, true);
    both(r"^\s$", "\u{1C}", false, false);
}

/// IsWordChar is false past either end and on every character outside the
/// ASCII word characters, an astral one included.
#[test]
fn word_boundaries() {
    both(r"a\b", "a", false, true);
    both("\u{10400}\\b", "\u{10400}", false, false);
    // Every code-point boundary of "1", U+10400, "b" is a word boundary, so
    // `\B` holds at none of them, with or without `m` (V8 12.4 differs:
    // tests/node/disagreements.txt).
    both(r"\B", "1\u{10400}b", false, false);
    both(r"\B", "1\u{10400}b", true, false);
}

/// RepeatMatcher's capture reset and empty check, through backreferences.
#[test]
fn repeat_matcher_resets_and_empty_checks() {
    // The second of exactly two iterations has min 1, so no empty check:
    // it takes the empty alternative and resets group 1.
    assert!(m(r"^(?:(a)|){2}\1$", "a"));
    // Past the minimum, an empty iteration is refused (step 2.b), so it
    // cannot reset group 1 after "a": `\1` must match "a" again.
    assert!(!m(r"^(?:(a)|)+\1$", "a"));
    assert!(!m(r"^(?:(a)|)*\1$", "a"));
    // Nested: an outer iteration that consumes nothing (the inner loop
    // passing empty, which would reset group 1) is refused by the outer
    // empty check.
    assert!(!m(r"^(?:(?:(a)|)*)*\1$", "a"));
}

/// Lookbehind matches right to left, keeps its first success, and resets
/// captures per iteration backwards as forwards.
#[test]
fn lookbehind_first_success_and_captures() {
    // The first alternative to succeed backwards is kept: "b", then "ab".
    assert!(!m(r"^ab(?<=(b|ab))\1$", "abab"));
    assert!(m(r"^ab(?<=(ab|b))\1$", "abab"));
    // Backwards the last iteration of `+` is the leftmost character; it
    // resets group 1, which then holds only what that iteration captured.
    assert!(m(r"(?<=^(?:(a)|b)+)c\1$", "bac"));
    assert!(!m(r"(?<=^(?:(a)|b)+)c\1$", "baca"));
    assert!(m(r"(?<=^(?:(a)|b)+)c\1$", "abca"));
    // Backwards a named reference left of its groups runs after them.
    assert!(m(r"(?<=\k<x>(?:(?<x>a)|(?<x>b)))$", "bb"));
    assert!(!m(r"(?<=\k<x>(?:(?<x>a)|(?<x>b)))$", "ab"));
}

/// A lookahead keeps the first success of its body, lazy or greedy.
#[test]
fn lookahead_keeps_its_first_success() {
    assert!(!m(r"^(?=(a+?))\1b$", "aab"));
    assert!(m(r"^(?=(a+))\1b$", "aab"));
}

/// A class of many items is one flat union, so that matching it does not
/// recurse once per item: this runs on a small stack.
#[test]
fn a_class_of_many_items() {
    let p = ["^[", &"b".repeat(200_000), "]$"].concat();
    let r = Reference::new(&p, &Options::default()).unwrap();
    let verdicts = thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || (r.is_match("b", 1_000), r.is_match("a", 1_000)))
        .expect("spawn")
        .join()
        .expect("join");
    assert_eq!(verdicts, (Some(true), Some(false)));
}

#[test]
fn unanchored_search_tries_every_start() {
    assert!(m("b", "aab"));
    assert!(m("", ""));
    assert!(m("$", "abc"));
    assert!(!m("x", ""));
    assert!(m("(?<=a)b", "cab"));
    assert!(m(r"\1(a)", "xa"));
}

#[test]
fn the_budget_says_undecided() {
    let r = Reference::new("^(a|a)*b$", &Options::default()).unwrap();
    let long: String = "a".repeat(40);
    assert_eq!(big_stack(move || r.is_match(&long, 10_000)), None);
    // Deep nesting gives up rather than overflowing the stack.
    let r = Reference::new("(?:){100000}", &Options::default()).unwrap();
    assert_eq!(big_stack(move || r.is_match("", u64::MAX)), None);
    // With enough fuel the same shape is decided.
    let r = Reference::new("^(a|a)*b$", &Options::default()).unwrap();
    assert_eq!(
        big_stack(move || r.is_match("aaaa", 1_000_000)),
        Some(false)
    );
    // Inside a negative lookahead too: a spent budget is undecided, never
    // the lookahead's failure turned into a verdict.
    let p = "^(?!(?:a|a)*c|a)";
    let r = Reference::new(p, &Options::default()).unwrap();
    let long: String = "a".repeat(30);
    assert_eq!(big_stack(move || r.is_match(&long, 10_000)), None);
    let r = Reference::new(p, &Options::default()).unwrap();
    assert_eq!(
        big_stack(move || r.is_match("aaaa", 1_000_000)),
        Some(false)
    );
}

#[test]
fn properties_and_ignore_case() {
    // Property escapes, alone, negated and in classes.
    assert!(m(r"^\p{Lu}$", "A") && !m(r"^\p{Lu}$", "a"));
    assert!(m(r"^\P{Lu}$", "a") && !m(r"^\P{Lu}$", "A"));
    assert!(m(r"^[\p{Nd}x]+$", "x\u{663}1") && !m(r"^[^\p{Nd}]$", "\u{663}"));
    assert!(m(r"^\p{L}+$", "\u{E9}\u{3C9}\u{65E5}") && !m(r"^\p{L}$", "1"));
    // Script_Extensions: U+0640 is Common by Script, Arabic among others
    // by Script_Extensions.
    assert!(m(r"^\p{scx=Arab}$", "\u{640}") && !m(r"^\p{sc=Arab}$", "\u{640}"));
    assert!(m(r"^\p{sc=Zyyy}$", "\u{640}") && !m(r"^\p{scx=Zyyy}$", "\u{640}"));
    // Canonicalize is simple case folding under `i`: `[^k]` refuses K and
    // U+212A, since CharacterSetMatcher compares both sides canonicalized.
    for s in ["k", "K", "\u{212A}"] {
        assert!(m("^(?i:k)$", s) && m("^(?i:\u{212A})$", s), "{s:?}");
        assert!(!m("^(?i:[^k])$", s), "{s:?}");
    }
    assert!(m("^(?i:[^k])$", "x") && !m("^(?i:k)$", "x"));
    assert!(m("^(?i:\u{DF})$", "\u{1E9E}") && !m("^(?i:\u{DF})$", "s"));
    let mut i = Options::new();
    i.ignore_case = true;
    assert_eq!(run("^a(?-i:b)$", "Ab", &i), Some(true));
    assert_eq!(run("^a(?-i:b)$", "AB", &i), Some(false));
    // WordCharacters under `i` holds U+017F and U+212A.
    assert!(m(r"^(?i:\w)$", "\u{17F}") && !m(r"^\w$", "\u{17F}"));
    assert!(!m(r"^(?i:\W)$", "\u{212A}") && m(r"^\W$", "\u{212A}"));
    assert!(m(r"(?i:\b)", "\u{17F}") && !m(r"\b", "\u{17F}"));
    assert!(m(r"^x(?i:\B)\u{212A}$", "x\u{212A}") && !m(r"^x\B\u{212A}$", "x\u{212A}"));
    // Properties under `i`: the set is closed by the matcher, not before.
    assert!(m(r"^(?i:\p{Lu})$", "a") && m(r"^(?i:\P{Lu})$", "A"));
    assert!(!m(r"^(?i:[^\p{Lu}])$", "a"));
    // A backreference compares canonicalized characters.
    assert!(m(r"^(a)(?i:\1)$", "aA") && !m(r"^(a)\1$", "aA"));
    assert!(m("^(?i:(\u{17F})\\1)$", "\u{17F}S"));
    // Syntax errors are the parser's.
    assert!(Reference::new("a{", &Options::default()).is_err());
    assert!(Reference::new(r"\p{Nope}", &Options::default()).is_err());
}
