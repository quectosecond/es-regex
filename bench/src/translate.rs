//! ECMA-262 patterns translated for the `regex` crate and fancy-regex.
//!
//! json-schema-check's translation for regex-lite (`ecma.rs`, by the same
//! author, under the same licence, MIT OR Apache-2.0), followed closely,
//! with the changes these two engines' semantics require. Both are Unicode-aware by default, where ECMA-262's
//! `u` mode (without `i`) keeps four escapes ASCII:
//!
//! - `\d`, `\D`, `\w`, `\W` are spelled as ASCII classes (`[0-9]`,
//!   `[^0-9A-Za-z_]`, ...), and inside a class as their ranges, the negated
//!   ones as the complement's ranges (as `ecma.rs` spells `\S`), so that no
//!   nested class or engine-specific syntax is needed. `ecma.rs` passes
//!   them through, which is right for regex-lite, whose are ASCII.
//! - `\b` and `\B`: `(?-u:\b)` and `(?-u:\B)` for `regex`, its ASCII word
//!   boundary. fancy-regex cannot change Unicode mode inside a pattern, so
//!   they pass through there as its Unicode boundaries; the two differ only
//!   beside a non-ASCII letter or digit, and the verdict check leaves out
//!   any pattern where that shows.
//! - `\s`, `\S` and `.` are spelled as `ecma.rs` spells them (ECMA-262's
//!   WhiteSpace and LineTerminator; the four line terminators).
//!
//! The other changes:
//! - Lookarounds pass through to fancy-regex, which runs them itself (the
//!   reason it is a column); `regex` refuses them, as `ecma.rs` does.
//! - `\p{...}` and `\P{...}` pass through to both, which read Unicode
//!   property names themselves (more loosely than ECMA-262, and from their
//!   own Unicode version: the verdict check catches a difference).
//! - A named group becomes a plain capturing group: names do not change
//!   whether a pattern matches, and ECMA-262's group names (non-ASCII, `$`,
//!   duplicates in alternatives) are not all valid names here.
//!
//! Everything else, Annex B forms included (`{` and `]` as literals), is
//! `ecma.rs`'s; es-regex refuses those under `u`, and a pattern es-regex
//! refuses is timed on no engine.

use core::fmt::Write as _;

/// The engine a translation is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dialect {
    Regex,
    Fancy,
}

/// ECMA-262's WhiteSpace and LineTerminator code points, as ranges
/// (`ecma.rs`'s).
const WS: &[(u32, u32)] = &[
    (0x09, 0x0D),
    (0x20, 0x20),
    (0xA0, 0xA0),
    (0x1680, 0x1680),
    (0x2000, 0x200A),
    (0x2028, 0x2029),
    (0x202F, 0x202F),
    (0x205F, 0x205F),
    (0x3000, 0x3000),
    (0xFEFF, 0xFEFF),
];
const DIGIT: &[(u32, u32)] = &[(0x30, 0x39)];
const WORD: &[(u32, u32)] = &[(0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A)];

fn push_range(out: &mut String, lo: u32, hi: u32) {
    if lo == hi {
        let _ = write!(out, "\\x{{{lo:X}}}");
    } else {
        let _ = write!(out, "\\x{{{lo:X}}}-\\x{{{hi:X}}}");
    }
}

/// A set's ranges (sorted, disjoint), or its complement's, without brackets.
fn items(set: &[(u32, u32)], negated: bool) -> String {
    let mut s = String::new();
    if !negated {
        for &(lo, hi) in set {
            push_range(&mut s, lo, hi);
        }
    } else {
        let mut next = 0u32;
        for &(lo, hi) in set {
            if lo > next {
                push_range(&mut s, next, lo - 1);
            }
            next = hi + 1;
        }
        push_range(&mut s, next, 0x10FFFF);
    }
    s
}

/// A literal code point, escaped so the engine reads it as itself
/// (`ecma.rs`'s).
fn push_literal(out: &mut String, c: char) {
    if c.is_alphanumeric() || c == ' ' || c == '_' || (!c.is_ascii() && !c.is_whitespace()) {
        out.push(c);
    } else {
        let _ = write!(out, "\\x{{{:X}}}", c as u32);
    }
}

struct Parser {
    chars: Vec<char>,
    i: usize,
    out: String,
    dialect: Dialect,
}

/// What an escape outside or inside a class stands for.
enum Atom {
    Char(u32),
    /// Text to emit as is (a class shorthand, a property escape).
    Class(String),
    /// An assertion such as `\b` (outside classes only).
    Assert(&'static str),
}

/// Translates an ECMA-262 pattern for `dialect`, or says why it cannot.
pub fn translate(pattern: &str, dialect: Dialect) -> Result<String, String> {
    let mut p = Parser {
        chars: pattern.chars().collect(),
        i: 0,
        out: String::new(),
        dialect,
    };
    p.run()?;
    Ok(p.out)
}

impl Parser {
    fn peek(&self, k: usize) -> Option<char> {
        self.chars.get(self.i + k).copied()
    }

    fn run(&mut self) -> Result<(), String> {
        while let Some(c) = self.peek(0) {
            match c {
                '\\' => {
                    self.i += 1;
                    match self.escape(false)? {
                        Atom::Char(cp) => self.push_cp(cp)?,
                        Atom::Class(s) => self.out.push_str(&s),
                        Atom::Assert(s) => self.out.push_str(s),
                    }
                }
                '[' => self.class()?,
                '(' => {
                    if self.peek(1) == Some('?') {
                        match (self.peek(2), self.peek(3)) {
                            (Some('='), _) | (Some('!'), _) => {
                                if self.dialect != Dialect::Fancy {
                                    return Err("lookahead".into());
                                }
                                self.out.push_str("(?");
                                self.out.push(self.peek(2).unwrap_or('='));
                                self.i += 3;
                            }
                            (Some('<'), Some('=')) | (Some('<'), Some('!')) => {
                                if self.dialect != Dialect::Fancy {
                                    return Err("lookbehind".into());
                                }
                                self.out.push_str("(?<");
                                self.out.push(self.peek(3).unwrap_or('='));
                                self.i += 4;
                            }
                            (Some(':'), _) => {
                                self.out.push_str("(?:");
                                self.i += 3;
                            }
                            (Some('<'), _) => {
                                // A named group: a plain capturing group here.
                                self.i += 3;
                                loop {
                                    match self.peek(0) {
                                        Some('>') => break,
                                        Some(_) => self.i += 1,
                                        None => return Err("unterminated group name".into()),
                                    }
                                }
                                self.i += 1;
                                self.out.push('(');
                            }
                            _ => return Err("unknown group syntax `(?`".into()),
                        }
                    } else {
                        self.out.push('(');
                        self.i += 1;
                    }
                }
                '.' => {
                    self.out.push_str("[^\\x{A}\\x{D}\\x{2028}\\x{2029}]");
                    self.i += 1;
                }
                '{' => {
                    if let Some(len) = self.quantifier_len() {
                        let q: String = self.chars[self.i..self.i + len].iter().collect();
                        self.out.push_str(&q);
                        self.i += len;
                    } else {
                        push_literal(&mut self.out, '{');
                        self.i += 1;
                    }
                }
                '}' | ']' => {
                    push_literal(&mut self.out, c);
                    self.i += 1;
                }
                ')' | '|' | '*' | '+' | '?' | '^' | '$' => {
                    self.out.push(c);
                    self.i += 1;
                }
                c => {
                    push_literal(&mut self.out, c);
                    self.i += 1;
                }
            }
        }
        Ok(())
    }

    /// Length of a `{n}`, `{n,}` or `{n,m}` quantifier at the cursor.
    fn quantifier_len(&self) -> Option<usize> {
        let mut k = 1;
        let digits = |k: &mut usize| {
            let s = *k;
            while self.peek(*k).is_some_and(|c| c.is_ascii_digit()) {
                *k += 1;
            }
            *k > s
        };
        if !digits(&mut k) {
            return None;
        }
        if self.peek(k) == Some(',') {
            k += 1;
            digits(&mut k);
        }
        (self.peek(k) == Some('}')).then_some(k + 1)
    }

    fn push_cp(&mut self, cp: u32) -> Result<(), String> {
        let c = char::from_u32(cp).ok_or_else(|| "lone surrogate escape".to_string())?;
        push_literal(&mut self.out, c);
        Ok(())
    }

    fn hex(&mut self, n: usize) -> Option<u32> {
        let s: String = self.chars.get(self.i..self.i + n)?.iter().collect();
        if s.len() != n || !s.chars().all(|c| c.is_ascii_hexdigit()) {
            return None;
        }
        self.i += n;
        u32::from_str_radix(&s, 16).ok()
    }

    /// An ASCII class escape: its ranges inside a class, else a class.
    fn ascii_class(set: &[(u32, u32)], negated: bool, in_class: bool) -> Atom {
        if in_class {
            Atom::Class(items(set, negated))
        } else {
            Atom::Class(format!("[{}]", items(set, negated)))
        }
    }

    /// An escape, the cursor just past the backslash.
    fn escape(&mut self, in_class: bool) -> Result<Atom, String> {
        let c = self
            .peek(0)
            .ok_or_else(|| "trailing backslash".to_string())?;
        self.i += 1;
        Ok(match c {
            'd' => Self::ascii_class(DIGIT, false, in_class),
            'D' => Self::ascii_class(DIGIT, true, in_class),
            'w' => Self::ascii_class(WORD, false, in_class),
            'W' => Self::ascii_class(WORD, true, in_class),
            's' => Self::ascii_class(WS, false, in_class),
            'S' => Self::ascii_class(WS, true, in_class),
            'b' if in_class => Atom::Char(8),
            'b' => Atom::Assert(match self.dialect {
                Dialect::Regex => "(?-u:\\b)",
                Dialect::Fancy => "\\b",
            }),
            'B' if !in_class => Atom::Assert(match self.dialect {
                Dialect::Regex => "(?-u:\\B)",
                Dialect::Fancy => "\\B",
            }),
            't' => Atom::Char(9),
            'n' => Atom::Char(10),
            'v' => Atom::Char(11),
            'f' => Atom::Char(12),
            'r' => Atom::Char(13),
            '0' if !self.peek(0).is_some_and(|c| c.is_ascii_digit()) => Atom::Char(0),
            '1'..='9' if !in_class => return Err("backreference".into()),
            'k' if self.peek(0) == Some('<') => return Err("named backreference".into()),
            'p' | 'P' if self.peek(0) == Some('{') => {
                let close = self.chars[self.i..]
                    .iter()
                    .position(|&c| c == '}')
                    .ok_or_else(|| "unterminated property escape".to_string())?;
                let body: String = self.chars[self.i..=self.i + close].iter().collect();
                self.i += close + 1;
                Atom::Class(format!("\\{c}{body}"))
            }
            'c' if self.peek(0).is_some_and(|c| c.is_ascii_alphabetic()) => {
                let l = self.peek(0).unwrap_or('@');
                self.i += 1;
                Atom::Char(l as u32 % 32)
            }
            'x' => match self.hex(2) {
                Some(v) => Atom::Char(v),
                None => Atom::Char('x' as u32),
            },
            'u' => {
                if self.peek(0) == Some('{') {
                    let close = self.chars[self.i..].iter().position(|&c| c == '}');
                    let close = close.ok_or_else(|| "bad \\u{...} escape".to_string())?;
                    let s: String = self.chars[self.i + 1..self.i + close].iter().collect();
                    let v = u32::from_str_radix(&s, 16)
                        .map_err(|_| "bad \\u{...} escape".to_string())?;
                    self.i += close + 1;
                    Atom::Char(v)
                } else if let Some(hi) = self.hex(4) {
                    if (0xD800..0xDC00).contains(&hi)
                        && self.peek(0) == Some('\\')
                        && self.peek(1) == Some('u')
                    {
                        let save = self.i;
                        self.i += 2;
                        match self.hex(4) {
                            Some(lo) if (0xDC00..0xE000).contains(&lo) => {
                                Atom::Char(0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00))
                            }
                            _ => {
                                self.i = save;
                                Atom::Char(hi)
                            }
                        }
                    } else {
                        Atom::Char(hi)
                    }
                } else {
                    Atom::Char('u' as u32)
                }
            }
            // An identity escape: the character itself.
            c => Atom::Char(c as u32),
        })
    }

    /// A character class, the cursor on `[`.
    fn class(&mut self) -> Result<(), String> {
        self.i += 1;
        let negated = self.peek(0) == Some('^');
        if negated {
            self.i += 1;
        }
        if self.peek(0) == Some(']') {
            self.i += 1;
            // `[]` matches nothing, `[^]` anything.
            self.out.push_str(if negated {
                "[\\x{0}-\\x{10FFFF}]"
            } else {
                "[^\\x{0}-\\x{10FFFF}]"
            });
            return Ok(());
        }
        let mut body = String::new();
        loop {
            let a = self.class_atom()?;
            // A range `a-b`, unless the `-` is the last thing in the class.
            if self.peek(0) == Some('-') && self.peek(1).is_some_and(|c| c != ']') {
                let save = self.i;
                self.i += 1;
                let b = self.class_atom()?;
                match (&a, &b) {
                    (Atom::Char(lo), Atom::Char(hi)) => {
                        if lo > hi {
                            return Err("class range out of order".into());
                        }
                        let lo = char::from_u32(*lo).ok_or_else(|| "lone surrogate".to_string())?;
                        let hi = char::from_u32(*hi).ok_or_else(|| "lone surrogate".to_string())?;
                        push_range(&mut body, lo as u32, hi as u32);
                    }
                    _ => {
                        // Annex B: a class escape next to `-` makes the `-` a literal.
                        self.i = save;
                        Self::push_class_atom(&mut body, a)?;
                        continue;
                    }
                }
            } else {
                Self::push_class_atom(&mut body, a)?;
            }
            match self.peek(0) {
                Some(']') => {
                    self.i += 1;
                    break;
                }
                None => return Err("unterminated character class".into()),
                _ => {}
            }
        }
        self.out.push('[');
        if negated {
            self.out.push('^');
        }
        self.out.push_str(&body);
        self.out.push(']');
        Ok(())
    }

    fn class_atom(&mut self) -> Result<Atom, String> {
        let c = self
            .peek(0)
            .ok_or_else(|| "unterminated character class".to_string())?;
        self.i += 1;
        if c == '\\' {
            self.escape(true)
        } else {
            Ok(Atom::Char(c as u32))
        }
    }

    fn push_class_atom(body: &mut String, a: Atom) -> Result<(), String> {
        match a {
            Atom::Char(cp) => {
                let c = char::from_u32(cp).ok_or_else(|| "lone surrogate".to_string())?;
                let _ = write!(body, "\\x{{{:X}}}", c as u32);
            }
            Atom::Class(s) => body.push_str(&s),
            Atom::Assert(_) => return Err("an assertion in a class".into()),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The escapes whose meaning the translation changes, on strings the
    /// workload (almost all ASCII) cannot exercise: every verdict as
    /// es-regex's (which the check holds to V8's), but fancy-regex's `\b`
    /// and `\B`, which stay Unicode by design (module docs).
    #[test]
    fn ascii_escapes_agree_with_es_regex() {
        let patterns = [
            r"^\d+$",
            r"^\D$",
            r"^\w+$",
            r"^\W$",
            r"^\s$",
            r"^\S$",
            r"^.$",
            r"^[\d]$",
            r"^[\D]$",
            r"^[\w-]+$",
            r"^[^\w]$",
            r"^[\W]$",
            r"^[\s]$",
            r"^[^\S]$",
            r"\bfoo\b",
            r"\Bo",
            r"^(?<n>a)$",
            r"^\p{L}+$",
            r"^[\p{Nd}x]$",
            r"(?=a)a",
            r"^[]$",
            r"^[^]$",
        ];
        let strings = [
            "",
            "1",
            "12",
            "\u{663}",
            "a",
            "_",
            "-",
            "\u{e9}",
            "foo",
            "\u{e9}foo",
            "foo\u{e9}",
            "x foo y",
            "\u{feff}",
            "\u{85}",
            "\u{a0}",
            "\u{2028}",
            "\n",
            " ",
            "\u{1F600}",
            "a-b",
        ];
        for p in patterns {
            let es = es_regex::Regex::new(p).unwrap();
            let re = translate(p, Dialect::Regex)
                .ok()
                .map(|t| regex::Regex::new(&t).unwrap());
            let fa = fancy_regex::Regex::new(&translate(p, Dialect::Fancy).unwrap()).unwrap();
            for s in strings {
                let want = es.is_match(s);
                if let Some(re) = &re {
                    assert_eq!(re.is_match(s), want, "regex: {p} on {s:?}");
                }
                if !p.contains(r"\b") && !p.contains(r"\B") {
                    assert_eq!(fa.is_match(s).unwrap(), want, "fancy: {p} on {s:?}");
                }
            }
        }
        // `regex` refuses lookarounds, as ecma.rs does; fancy-regex keeps them.
        assert!(translate("(?=a)a", Dialect::Regex).is_err());
        assert!(translate("(?<!a)b", Dialect::Fancy).is_ok());
    }
}
