//! L0: patterns decided by string operations, without an automaton
//! (`ARCHITECTURE.md`, "L0").
//!
//! [`crate::analysis`] recognises the shapes from the IR of a regular
//! pattern; this module matches them on a `&str`, with no allocation and no
//! scratch per call. Each shape decides exactly as L3 decides the pattern
//! it came from, under the same reading of ECMA-262 without the `m` flag:
//! `^` is the start of the input and `$` its end, and nothing else; a set
//! holds Unicode scalar values (the IR's sets, unchanged); `.` is the set
//! of every scalar value but the four line terminators, as the IR spells
//! it. The differential tests compare every shape with L3 and with the
//! reference matcher (`src/differential.rs`).
//!
//! **Work.** Every shape takes O(n + m) steps on a string of n bytes for a
//! pattern of m literal bytes, but the unanchored fixed run, which tests
//! its a atoms at each of the n code points (O(a·n), within the
//! O((k+1)·E·n) bound of `ARCHITECTURE.md`, as a ≤ E), and the set of
//! literals, which compares each of its literals (O(E + n·t) for t
//! literals, `str::contains` and the comparisons being linear).

use alloc::string::String;
use alloc::vec::Vec;

use crate::nfa::set_contains;

// Verus only (P1): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A set of code points as L0 tests it: the ASCII members as a bitmap,
/// the rest as sorted, disjoint intervals searched by bisection.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct CharSet {
    ascii: u128,
    upper: Vec<(u32, u32)>,
}

impl CharSet {
    /// The set of the sorted, disjoint intervals `ranges` (an IR set).
    // Verus (P3b): the ASCII bits set over `lo..hi.min(127) + 1`, where it
    // was `lo..=hi.min(127)`, whose iteration this Verus's vstd specifies
    // too loosely to bound the shift; the same code points.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn new(ranges: &[(u32, u32)]) -> Self {
        let mut ascii = 0u128;
        let mut upper = Vec::new();
        for &(lo, hi) in ranges {
            if lo < 128 {
                for c in lo..hi.min(127) + 1 {
                    ascii |= 1u128 << c;
                }
            }
            if hi >= 128 {
                upper.push((lo.max(128), hi));
            }
        }
        Self { ascii, upper }
    }

    /// Whether `c` is in the set.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn contains(&self, c: char) -> bool {
        let c = u32::from(c);
        if c < 128 {
            (self.ascii >> c) & 1 != 0
        } else {
            set_contains(&self.upper, c)
        }
    }
}

/// A pattern of one of L0's shapes. `start` is a leading `^` (without
/// `m`), `end` a trailing `$` (without `m`).
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Literal {
    /// A literal: `^lit$` is equality, `^lit` a prefix, `lit$` a suffix,
    /// `lit` a substring.
    Text {
        text: String,
        start: bool,
        end: bool,
    },
    /// One of several literals, `^(?:a|bc|d)$` and the other three
    /// anchorings: equality to one of them (sorted, for a binary search),
    /// a prefix, a suffix or a substring.
    OneOf {
        texts: Vec<String>,
        start: bool,
        end: bool,
    },
    /// A fixed run of single code points, each from a set:
    /// `^[A-Za-z][0-9]{3}$`, `A[0-9]{2}Z`. `atoms` index `sets`.
    Fixed {
        atoms: Vec<u32>,
        sets: Vec<CharSet>,
        start: bool,
        end: bool,
    },
    /// One set repeated `min..=max` times (`max` `None`: unbounded):
    /// `^[a-z0-9_-]+$` (every code point in the set, the count within the
    /// bounds), `^\d{2,5}` (the first `min` in it), `[c]+$` (the last
    /// `min` in it), `[c]{3}` unanchored (`min` in a row somewhere).
    Run {
        set: CharSet,
        min: u32,
        max: Option<u32>,
        start: bool,
        end: bool,
    },
    /// `a.*b`, unanchored: `first`, then `second` after it, with only
    /// non-line-terminators between when `line` (`.` without `s`), with
    /// anything between otherwise (`[^]`, or `.` with `s`). The literals
    /// are not empty, and hold no line terminator when `line`.
    Gap {
        first: String,
        second: String,
        line: bool,
    },
}

/// LineTerminator (ECMA-262 §12.3).
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_line_terminator(c: char) -> bool {
    matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}')
}

/// Whether the code points at the start of `s` are in `atoms`' sets, one
/// each; `whole` also asks that nothing follows.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn fixed_at(atoms: &[u32], sets: &[CharSet], s: &str, whole: bool) -> bool {
    let mut it = s.chars();
    for &a in atoms {
        let Some(set) = sets.get(a as usize) else {
            return false;
        };
        match it.next() {
            Some(c) if set.contains(c) => {}
            _ => return false,
        }
    }
    !whole || it.next().is_none()
}

/// Whether `f` holds of some line of `s`: of some part between its line
/// terminators, as `str::split` gives them.
// Verus (P1): TRUSTED: `str::split` and `Iterator::any` alone, out of line
// for Verus, which cannot specify `split` (`Pattern`'s searcher is a generic
// associated type), taken to return, calling `f` on parts of `s`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body), verus_spec(r =>
    requires
        forall|x: &str| call_requires(f, (x,)),
))]
#[inline(always)]
fn any_line(s: &str, f: impl FnMut(&str) -> bool) -> bool {
    s.split(is_line_terminator).any(f)
}

impl Literal {
    /// Whether the pattern matches somewhere in `s`.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn is_match(&self, s: &str) -> bool {
        match self {
            Self::Text { text, start, end } => match (start, end) {
                (true, true) => s == text,
                (true, false) => s.starts_with(text.as_str()),
                (false, true) => s.ends_with(text.as_str()),
                (false, false) => s.contains(text.as_str()),
            },
            Self::OneOf { texts, start, end } => match (start, end) {
                (true, true) => texts.binary_search_by(|t| t.as_str().cmp(s)).is_ok(),
                (true, false) => texts.iter().any(|t| s.starts_with(t.as_str())),
                (false, true) => texts.iter().any(|t| s.ends_with(t.as_str())),
                (false, false) => texts.iter().any(|t| s.contains(t.as_str())),
            },
            Self::Fixed {
                atoms,
                sets,
                start,
                end,
            } => match (start, end) {
                (true, true) => fixed_at(atoms, sets, s, true),
                (true, false) => fixed_at(atoms, sets, s, false),
                (false, true) => match atoms.len().checked_sub(1) {
                    // No atoms: the empty string matches at the end.
                    None => true,
                    // The start of the last `atoms.len()` code points.
                    Some(back) => s
                        .char_indices()
                        .rev()
                        .nth(back)
                        .and_then(|(i, _)| s.get(i..))
                        .is_some_and(|tail| fixed_at(atoms, sets, tail, true)),
                },
                (false, false) => {
                    atoms.is_empty()
                        || s.char_indices().any(|(i, _)| {
                            s.get(i..)
                                .is_some_and(|tail| fixed_at(atoms, sets, tail, false))
                        })
                }
            },
            Self::Run {
                set,
                min,
                max,
                start,
                end,
            } => {
                let min = *min as usize;
                match (start, end) {
                    (true, true) => {
                        let mut n = 0usize;
                        #[cfg(verus_keep_ghost)]
                        proof! { crate::trusted::axiom_str_len(s); }
                        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                            invariant
                                n == it.index(),
                                it.seq() == s@,
                        ))]
                        for c in s.chars() {
                            if !set.contains(c) {
                                return false;
                            }
                            n += 1;
                        }
                        n >= min && max.is_none_or(|m| n <= m as usize)
                    }
                    // With one end free, `min` code points in the set at
                    // the anchored end decide it: the rest is the free
                    // side's, and more iterations are never needed.
                    // Verus (P1): loops, where they were `(0..min).all(..)` over
                    // a closure that advanced `it`, which this Verus does not
                    // support (a closure capturing a mutable reference), and
                    // `next_back` for `chars().rev()` (METRICS.md, P1).
                    (true, false) => {
                        let mut it = s.chars();
                        for _ in 0..min {
                            if !it.next().is_some_and(|c| set.contains(c)) {
                                return false;
                            }
                        }
                        true
                    }
                    (false, true) => {
                        let mut it = s.chars();
                        for _ in 0..min {
                            if !it.next_back().is_some_and(|c| set.contains(c)) {
                                return false;
                            }
                        }
                        true
                    }
                    (false, false) => {
                        if min == 0 {
                            return true;
                        }
                        let mut run = 0usize;
                        #[cfg(verus_keep_ghost)]
                        proof! { crate::trusted::axiom_str_len(s); }
                        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                            invariant
                                run <= it.index(),
                                it.seq() == s@,
                        ))]
                        for c in s.chars() {
                            if set.contains(c) {
                                run += 1;
                                if run >= min {
                                    return true;
                                }
                            } else {
                                run = 0;
                            }
                        }
                        false
                    }
                }
            }
            Self::Gap {
                first,
                second,
                line,
            } => {
                // The earliest occurrence of `first` ends first (they all
                // have its length), so it leaves the most room for
                // `second`.
                // (Verus, P1: `i + first.len()` cannot overflow, two lengths
                // of at most `isize::MAX` bytes.)
                let after = |part: &str| {
                    part.find(first.as_str())
                        .and_then(
                            #[cfg_attr(verus_keep_ghost, verus_spec(
                                requires
                                    i <= isize::MAX,
                            ))]
                            |i: usize| -> Option<&str> { part.get(i + first.len()..) },
                        )
                        .is_some_and(|rest| rest.contains(second.as_str()))
                };
                if *line {
                    any_line(s, after)
                } else {
                    after(s)
                }
            }
        }
    }

    /// The shape's name, for `Debug` and the reports.
    pub(crate) fn name(&self) -> &'static str {
        match self {
            Self::Text { start, end, .. } => match (start, end) {
                (true, true) => "exact",
                (true, false) => "prefix",
                (false, true) => "suffix",
                (false, false) => "contains",
            },
            Self::OneOf { .. } => "one of",
            Self::Fixed { .. } => "fixed run",
            Self::Run { .. } => "run",
            Self::Gap { .. } => "gap",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;
    use alloc::vec;

    fn text(t: &str, start: bool, end: bool) -> Literal {
        Literal::Text {
            text: t.to_string(),
            start,
            end,
        }
    }

    #[test]
    fn char_sets() {
        let s = CharSet::new(&[
            (0x30, 0x39),
            (0x61, 0x7A),
            (0x7F, 0x100),
            (0x1F600, 0x1F64F),
        ]);
        for (c, want) in [
            ('0', true),
            ('9', true),
            (':', false),
            ('a', true),
            ('{', false),
            ('\u{7F}', true),
            ('\u{80}', true),
            ('\u{100}', true),
            ('\u{101}', false),
            ('\u{1F600}', true),
            ('\u{1F650}', false),
            ('\0', false),
        ] {
            assert_eq!(s.contains(c), want, "{c:?}");
        }
        let empty = CharSet::new(&[]);
        assert!(!empty.contains('a') && !empty.contains('\u{10FFFF}'));
        let all = CharSet::new(&[(0, 0xD7FF), (0xE000, 0x10_FFFF)]);
        assert!(all.contains('\0') && all.contains('\u{10FFFF}') && all.contains('\u{D7FF}'));
    }

    #[test]
    fn texts() {
        assert!(text("ab", true, true).is_match("ab"));
        assert!(!text("ab", true, true).is_match("abc"));
        assert!(text("ab", true, false).is_match("abc"));
        assert!(!text("ab", true, false).is_match("cab"));
        assert!(text("ab", false, true).is_match("cab"));
        assert!(!text("ab", false, true).is_match("abc"));
        assert!(text("ab", false, false).is_match("cabc"));
        assert!(!text("ab", false, false).is_match("acb"));
        // The empty literal: `^$` is the empty string, the others always.
        assert!(text("", true, true).is_match(""));
        assert!(!text("", true, true).is_match("a"));
        for (s, e) in [(true, false), (false, true), (false, false)] {
            assert!(text("", s, e).is_match("") && text("", s, e).is_match("xyz"));
        }
        // Code points, not bytes: a literal never matches inside one.
        assert!(!text("\u{80}", false, false).is_match("\u{100}"));
        assert!(text("\u{1F600}", false, true).is_match("a\u{1F600}"));
    }

    #[test]
    fn one_of() {
        let mut texts = vec!["schemas".to_string(), "links".to_string(), String::new()];
        texts.sort();
        let both = Literal::OneOf {
            texts: texts.clone(),
            start: true,
            end: true,
        };
        assert!(both.is_match("links") && both.is_match("schemas") && both.is_match(""));
        assert!(!both.is_match("link") && !both.is_match("xlinks"));
        let pre = Literal::OneOf {
            texts: vec!["x-".to_string(), "y".to_string()],
            start: true,
            end: false,
        };
        assert!(pre.is_match("x-a") && pre.is_match("yy") && !pre.is_match("ax-"));
        let suf = Literal::OneOf {
            texts: vec!["x-".to_string(), "y".to_string()],
            start: false,
            end: true,
        };
        assert!(suf.is_match("ax-") && suf.is_match("y") && !suf.is_match("x-a"));
        let any = Literal::OneOf {
            texts: vec!["x-".to_string(), "y".to_string()],
            start: false,
            end: false,
        };
        assert!(any.is_match("ax-b") && any.is_match("aya") && !any.is_match("x"));
    }

    #[test]
    fn fixed_runs() {
        let digit = CharSet::new(&[(0x30, 0x39)]);
        let a = CharSet::new(&[(0x41, 0x41)]);
        let z = CharSet::new(&[(0x5A, 0x5A)]);
        let f = |start, end| Literal::Fixed {
            atoms: vec![1, 0, 0, 2],
            sets: vec![digit.clone(), a.clone(), z.clone()],
            start,
            end,
        };
        assert!(f(false, false).is_match("xA12Zx"));
        assert!(!f(false, false).is_match("A1Z"));
        assert!(!f(false, false).is_match("A123Z"));
        assert!(f(true, true).is_match("A12Z"));
        assert!(!f(true, true).is_match("A12Zx"));
        assert!(f(true, false).is_match("A12Zx"));
        assert!(!f(true, false).is_match("xA12Z"));
        assert!(f(false, true).is_match("xA12Z"));
        assert!(!f(false, true).is_match("A12Zx"));
        assert!(!f(false, true).is_match("12Z"));
        // Astral code points count once.
        let any = CharSet::new(&[(0, 0xD7FF), (0xE000, 0x10_FFFF)]);
        let two = |start, end| Literal::Fixed {
            atoms: vec![0, 0],
            sets: vec![any.clone()],
            start,
            end,
        };
        assert!(two(true, true).is_match("\u{1F600}\u{10400}"));
        assert!(!two(true, true).is_match("\u{1F600}"));
        assert!(two(false, true).is_match("a\u{1F600}\u{10400}"));
        // No atoms.
        let none = |start, end| Literal::Fixed {
            atoms: vec![],
            sets: vec![],
            start,
            end,
        };
        assert!(none(true, true).is_match("") && !none(true, true).is_match("a"));
        assert!(none(false, true).is_match("a") && none(false, false).is_match("a"));
    }

    #[test]
    fn runs() {
        let set = CharSet::new(&[(0x61, 0x7A)]);
        let r = |min, max, start, end| Literal::Run {
            set: set.clone(),
            min,
            max,
            start,
            end,
        };
        assert!(r(1, None, true, true).is_match("abc"));
        assert!(!r(1, None, true, true).is_match(""));
        assert!(!r(1, None, true, true).is_match("ab1"));
        assert!(r(0, None, true, true).is_match(""));
        assert!(r(2, Some(3), true, true).is_match("abc"));
        assert!(!r(2, Some(3), true, true).is_match("abcd"));
        assert!(!r(2, Some(3), true, true).is_match("a"));
        assert!(r(2, Some(3), true, false).is_match("ab1"));
        assert!(!r(2, Some(3), true, false).is_match("a1b"));
        assert!(r(1, None, false, true).is_match("1a"));
        assert!(!r(1, None, false, true).is_match("a1"));
        assert!(!r(1, None, false, true).is_match(""));
        assert!(r(3, None, false, false).is_match("1abc1"));
        assert!(!r(3, None, false, false).is_match("ab1bc"));
        assert!(r(0, None, false, false).is_match("123"));
    }

    #[test]
    fn gaps() {
        let line = Literal::Gap {
            first: "f".to_string(),
            second: "o".to_string(),
            line: true,
        };
        assert!(line.is_match("fo") && line.is_match("xfxxo") && line.is_match("o\nfo"));
        assert!(!line.is_match("of") && !line.is_match("f\no") && !line.is_match("f"));
        for lt in ["\r", "\u{2028}", "\u{2029}"] {
            assert!(!line.is_match(&["f", lt, "o"].concat()), "{lt:?}");
        }
        let all = Literal::Gap {
            first: "a".to_string(),
            second: "a".to_string(),
            line: false,
        };
        assert!(all.is_match("a\na") && all.is_match("aa") && !all.is_match("a"));
    }
}
