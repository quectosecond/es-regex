//! **A copy of json-schema-check's `src/ecma.rs`** at its commit `54a20e2`
//! (2026-11-07; by the same author, under the same licence as this crate,
//! MIT OR Apache-2.0), its tests left out and nothing else changed, so
//! that two columns measure exactly what that validator ran before
//! es-regex replaced it: `lite`, regex-lite fed [`translate`]'s output, and
//! `jsc`, [`Pattern`], which decides the simple shapes below by string
//! operations and hands the rest to regex-lite. It stays as it was at that
//! commit, the matcher es-regex replaced; the harness records the commit.
//!
//! What follows is the original's documentation.
//!
//! ECMA-262 regular expressions, as JSON Schema specifies for `pattern` and
//! `patternProperties`, translated to regex-lite's syntax.
//!
//! Matching follows ECMA-262 with the `u` flag (code points, as the suite's
//! non-BMP tests expect), unanchored, no other flags. Where the two
//! syntaxes mean the same, the text passes through; where they differ, the
//! translation spells ECMA-262's meaning out:
//!
//! - `\s` and `\S`: ECMA-262's whitespace is Unicode's (` `,
//!   ` `, `﻿` ...), regex-lite's is ASCII's. Spelled as classes.
//! - `.`: ECMA-262 excludes all four line terminators (`\n`, `\r`,
//!   U+2028, U+2029), regex-lite only `\n`. Spelled as a class.
//! - `\cX`, `\0`, `\uXXXX` (surrogate pairs joined), `\u{...}`, `\xHH`:
//!   written as `\x{...}`. Identity escapes (`\/`, `\-`) and literal
//!   punctuation regex-lite treats specially are written as `\x{...}` too.
//! - `[]` (matches nothing) and `[^]` (matches anything); `{` and `}` that
//!   do not form a quantifier are literals (Annex B), as is a lone `]`.
//! - `\d`, `\w`, `\b` and their negations are ASCII in both.
//!
//! **Not supported** (regex-lite has no equivalent; the pattern is refused
//! with [`Unsupported`], and the suite harness lists the cases it skips):
//! lookahead and lookbehind, backreferences (`\1`, `\k<name>`), and Unicode
//! property escapes (`\p{...}`, `\P{...}`). A lone surrogate escape cannot
//! match a Rust string and is refused too.
//!
//! **Simple shapes go without the engine** (`Matcher`): a literal anchored
//! at either end, both or neither (`^x-`, `^lit$`); a fixed run of literal
//! characters and ASCII classes (`^[Bb][Ee][Aa][Rr][Ee][Rr]$`,
//! `A[0-9]{2}Z`); an alternation of literals (`^(a|b|c)$`); one class
//! repeated (`^[a-z0-9._-]+$`, `[^/#?]+$`); and two literals on one line
//! (`f.*o`). Each is decided by string operations exactly as the engine
//! decides it (the tests compare them); anything else is translated and
//! compiled.

use core::fmt::Write as _;

/// Why a pattern cannot be translated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported(pub String);

impl core::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(&self.0)
    }
}

/// A compiled ECMA-262 pattern: the only regex type the rest of the crate sees.
/// The engine behind it (today regex-lite, fed the translation) is private to
/// this module, so replacing it touches nothing else.
#[derive(Clone, Debug)]
pub struct Pattern(Matcher);

/// How a pattern is matched: patterns of a few simple shapes are decided by
/// string operations, as `jsonschema` and Blaze decide them
/// (`ARCHITECTURE.md`, C7); the rest go to the engine.
#[derive(Clone, Debug)]
enum Matcher {
    /// `^lit$`: the whole string.
    Exact(Box<str>),
    /// `^lit`: a prefix.
    Prefix(Box<str>),
    /// `lit$`: a suffix.
    Suffix(Box<str>),
    /// `lit`: anywhere.
    Contains(Box<str>),
    /// A fixed run of single-character atoms (literal characters, ASCII
    /// classes), anchored at the start, the end, both or neither: `^lit$`,
    /// `^lit`, `lit$`, `lit`, `^[Bb][Ee]$`, `A[0-9]{2}Z`.
    Fixed {
        atoms: Box<[Unit]>,
        start: bool,
        end: bool,
    },
    /// `^(a|b|c)$` or `^(?:a|b|c)$`: one of the literals, whole.
    OneOf(Box<[Box<str>]>),
    /// One class repeated: `^[c]+$`, `^[c]*$` (every character in it, at
    /// least `min`), or `[c]+$` (the last character in it).
    Run {
        class: Class,
        min: usize,
        start: bool,
    },
    /// `a.*b`, unanchored: `a`, then `b` later on the same line (ECMA-262's
    /// `.` matches no line terminator).
    Gap(Box<str>, Box<str>),
    Regex(regex_lite::Regex),
}

/// One character of a fixed run.
#[derive(Clone, Debug)]
enum Unit {
    Char(char),
    Class(Class),
}

/// A set of characters: ASCII ones by a bitmap, and every non-ASCII one or
/// none (the classes recognised list ASCII members only, so a negated one
/// holds every non-ASCII character).
#[derive(Clone, Copy, Debug)]
struct Class {
    ascii: u128,
    non_ascii: bool,
}

impl Class {
    #[inline]
    fn has(&self, c: char) -> bool {
        if c.is_ascii() {
            self.ascii >> (c as u32) & 1 != 0
        } else {
            self.non_ascii
        }
    }

    fn range(lo: u8, hi: u8) -> u128 {
        let mut m = 0u128;
        for b in lo..=hi {
            m |= 1 << b;
        }
        m
    }

    /// `\d` and `\w`, which are ASCII under ECMA-262's `u` flag too.
    fn digit() -> Class {
        Class {
            ascii: Class::range(b'0', b'9'),
            non_ascii: false,
        }
    }

    fn word() -> Class {
        Class {
            ascii: Class::range(b'0', b'9')
                | Class::range(b'A', b'Z')
                | Class::range(b'a', b'z')
                | 1 << b'_',
            non_ascii: false,
        }
    }
}

impl Unit {
    #[inline]
    fn has(&self, c: char) -> bool {
        match self {
            Unit::Char(x) => *x == c,
            Unit::Class(k) => k.has(c),
        }
    }
}

/// ECMA-262's syntax characters, and `/`: what an identity escape may name
/// under the `u` flag.
const SYNTAX: &str = "^$\\.*+?()[]{}|/";

/// A literal character: printable ASCII (a space included) that is not one
/// of ECMA-262's syntax characters, of which `/` is not one.
fn plain(c: char) -> bool {
    (c.is_ascii_graphic() || c == ' ') && (c == '/' || !SYNTAX.contains(c))
}

/// Reads one atom at the start of `s`: a literal character, an escaped
/// syntax character, `\d`, `\w`, or a bracketed class of ASCII members.
/// The rest of `s` after it.
fn atom(s: &str) -> Option<(Unit, &str)> {
    let mut it = s.chars();
    let c = it.next()?;
    match c {
        '\\' => {
            let e = it.next()?;
            let a = match e {
                'd' => Unit::Class(Class::digit()),
                'w' => Unit::Class(Class::word()),
                e if SYNTAX.contains(e) => Unit::Char(e),
                _ => return None,
            };
            Some((a, it.as_str()))
        }
        '[' => {
            let (k, rest) = class(it.as_str())?;
            Some((Unit::Class(k), rest))
        }
        c if plain(c) => Some((Unit::Char(c), it.as_str())),
        _ => None,
    }
}

/// A bracketed class's members, after the `[`: ASCII characters and
/// ranges, escaped syntax characters and `-`, `\d`, `\w`; `^` first
/// negates. The rest after the `]`.
fn class(s: &str) -> Option<(Class, &str)> {
    let (negated, mut s) = match s.strip_prefix('^') {
        Some(r) => (true, r),
        None => (false, s),
    };
    let mut ascii = 0u128;
    let mut first = true;
    loop {
        let mut it = s.chars();
        let c = it.next()?;
        if c == ']' && !first {
            s = it.as_str();
            break;
        }
        first = false;
        // One member, as a character, or a whole escape class.
        let lo = match c {
            '\\' => match it.next()? {
                'd' => {
                    ascii |= Class::digit().ascii;
                    s = it.as_str();
                    continue;
                }
                'w' => {
                    ascii |= Class::word().ascii;
                    s = it.as_str();
                    continue;
                }
                e if SYNTAX.contains(e) || e == '-' => e,
                _ => return None,
            },
            '[' | ']' => return None,
            c if c.is_ascii_graphic() || c == ' ' => c,
            _ => return None,
        };
        let rest = it.as_str();
        // A range `lo-hi`, unless the `-` is last.
        match rest.strip_prefix('-') {
            Some(r) if !r.starts_with(']') => {
                let mut it2 = r.chars();
                let hi = it2.next()?;
                if hi == '\\' || hi == '[' || !(hi.is_ascii_graphic() || hi == ' ') || hi < lo {
                    return None;
                }
                ascii |= Class::range(lo as u8, hi as u8);
                s = it2.as_str();
            }
            _ => {
                ascii |= 1 << (lo as u32);
                s = rest;
            }
        }
    }
    let k = if negated {
        Class {
            ascii: !ascii,
            non_ascii: true,
        }
    } else {
        Class {
            ascii,
            non_ascii: false,
        }
    };
    Some((k, s))
}

/// A `{n}` count after an atom (1 to 64), and the rest.
fn count(s: &str) -> Option<(usize, &str)> {
    let Some(r) = s.strip_prefix('{') else {
        return Some((1, s));
    };
    let end = r.find('}')?;
    let n: usize = r[..end].parse().ok()?;
    (1..=64).contains(&n).then(|| (n, &r[end + 1..]))
}

/// The literal `s` is, if it is one (escaped syntax characters allowed).
fn literal_text(s: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = s;
    while !rest.is_empty() {
        match atom(rest)? {
            (Unit::Char(c), r) => {
                out.push(c);
                rest = r;
            }
            (Unit::Class(_), _) => return None,
        }
    }
    (!out.is_empty()).then_some(out)
}

/// The shape of a pattern, if it has one of [`Matcher`]'s simple ones.
fn simple(src: &str) -> Option<Matcher> {
    // A `$` that ends the pattern is an anchor unless it is escaped (an odd
    // number of backslashes before it).
    let (start, body) = match src.strip_prefix('^') {
        Some(r) => (true, r),
        None => (false, src),
    };
    let (end, body) = match body.strip_suffix('$') {
        Some(b) if b.chars().rev().take_while(|&c| c == '\\').count() % 2 == 0 => (true, b),
        _ => (false, body),
    };
    if body.is_empty() {
        return None;
    }
    // `^(a|b|c)$`, `^(?:a|b|c)$`.
    if start && end {
        let inner = body
            .strip_prefix("(?:")
            .or_else(|| body.strip_prefix('('))
            .and_then(|b| b.strip_suffix(')'));
        if let Some(inner) = inner {
            if !inner.contains(['(', ')']) {
                let alts: Option<Vec<Box<str>>> = inner
                    .split('|')
                    .map(|a| literal_text(a).map(String::into_boxed_str))
                    .collect();
                return alts.map(|a| Matcher::OneOf(a.into()));
            }
            return None;
        }
    }
    // `a.*b`.
    if !start && !end {
        if let Some((a, b)) = body.split_once(".*") {
            return Some(Matcher::Gap(
                literal_text(a)?.into(),
                literal_text(b)?.into(),
            ));
        }
    }
    // One class repeated: `[c]+`, `[c]*`, `\d+`.
    if let Some((Unit::Class(k), rest)) = atom(body) {
        let min = match rest {
            "+" => Some(1),
            "*" => Some(0),
            _ => None,
        };
        if let Some(min) = min {
            return match (start, end) {
                (true, true) => Some(Matcher::Run {
                    class: k,
                    min,
                    start: true,
                }),
                // `[c]+$`: the last character in the class.
                (false, true) if min == 1 => Some(Matcher::Run {
                    class: k,
                    min,
                    start: false,
                }),
                _ => None,
            };
        }
    }
    // A fixed run of atoms.
    let mut atoms = Vec::new();
    let mut rest = body;
    while !rest.is_empty() {
        let (a, r) = atom(rest)?;
        let (n, r) = count(r)?;
        for _ in 0..n {
            atoms.push(a.clone());
        }
        rest = r;
    }
    // Literal characters only: string operations.
    if atoms.iter().all(|a| matches!(a, Unit::Char(_))) {
        let lit: Box<str> = atoms
            .iter()
            .map(|a| match a {
                Unit::Char(c) => *c,
                Unit::Class(_) => unreachable!("checked above"),
            })
            .collect::<String>()
            .into();
        return Some(match (start, end) {
            (true, true) => Matcher::Exact(lit),
            (true, false) => Matcher::Prefix(lit),
            (false, true) => Matcher::Suffix(lit),
            (false, false) => Matcher::Contains(lit),
        });
    }
    Some(Matcher::Fixed {
        atoms: atoms.into(),
        start,
        end,
    })
}

/// Whether `atoms` match the characters at the start of `s`.
#[inline]
fn fixed_at(atoms: &[Unit], s: &str) -> bool {
    let mut it = s.chars();
    atoms.iter().all(|a| it.next().is_some_and(|c| a.has(c)))
}

/// ECMA-262's line terminators.
fn line_terminator(c: char) -> bool {
    matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}')
}

impl Matcher {
    fn is_match(&self, s: &str) -> bool {
        match self {
            Matcher::Exact(l) => s == &**l,
            Matcher::Prefix(l) => s.starts_with(&**l),
            Matcher::Suffix(l) => s.ends_with(&**l),
            Matcher::Contains(l) => s.contains(&**l),
            Matcher::Fixed { atoms, start, end } => match (start, end) {
                (true, true) => {
                    let mut it = s.chars();
                    atoms.iter().all(|a| it.next().is_some_and(|c| a.has(c))) && it.next().is_none()
                }
                (true, false) => fixed_at(atoms, s),
                (false, true) => {
                    let n = atoms.len();
                    let mut it = s.char_indices().rev();
                    // The start of the last `n` characters.
                    match (0..n).map(|_| it.next()).last() {
                        Some(Some((i, _))) => fixed_at(atoms, &s[i..]),
                        Some(None) => false,
                        None => true,
                    }
                }
                (false, false) => s.char_indices().any(|(i, _)| fixed_at(atoms, &s[i..])),
            },
            Matcher::OneOf(alts) => alts.iter().any(|a| **a == *s),
            Matcher::Run { class, min, start } => {
                if *start {
                    let mut n = 0;
                    for c in s.chars() {
                        if !class.has(c) {
                            return false;
                        }
                        n += 1;
                    }
                    n >= *min
                } else {
                    s.chars().next_back().is_some_and(|c| class.has(c))
                }
            }
            Matcher::Gap(a, b) => s.split(line_terminator).any(|line| {
                line.find(&**a)
                    .is_some_and(|i| line[i + a.len()..].contains(&**b))
            }),
            Matcher::Regex(r) => r.is_match(s),
        }
    }
}

impl Pattern {
    /// Translates and compiles an ECMA-262 pattern.
    pub fn compile(ecma_source: &str) -> Result<Pattern, Unsupported> {
        if let Some(m) = simple(ecma_source) {
            return Ok(Pattern(m));
        }
        let translated = translate(ecma_source)?;
        regex_lite::Regex::new(&translated)
            .map(|r| Pattern(Matcher::Regex(r)))
            .map_err(|e| Unsupported(e.to_string()))
    }

    /// Whether the pattern matches anywhere in `s` (unanchored).
    pub fn is_match(&self, s: &str) -> bool {
        self.0.is_match(s)
    }
}

/// ECMA-262's WhiteSpace and LineTerminator code points, as ranges.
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

fn push_range(out: &mut String, lo: u32, hi: u32) {
    if lo == hi {
        let _ = write!(out, "\\x{{{lo:X}}}");
    } else {
        let _ = write!(out, "\\x{{{lo:X}}}-\\x{{{hi:X}}}");
    }
}

/// The ranges of ECMA-262's `\s` (or of `\S`), without brackets.
fn ws_items(negated: bool) -> String {
    let mut s = String::new();
    if !negated {
        for &(lo, hi) in WS {
            push_range(&mut s, lo, hi);
        }
    } else {
        let mut next = 0u32;
        for &(lo, hi) in WS {
            if lo > next {
                push_range(&mut s, next, lo - 1);
            }
            next = hi + 1;
        }
        push_range(&mut s, next, 0x10FFFF);
    }
    s
}

/// A literal code point, escaped so regex-lite reads it as itself.
fn push_literal(out: &mut String, c: char) {
    if c.is_alphanumeric() || c == ' ' || c == '_' || (!c.is_ascii() && !c.is_whitespace()) {
        out.push(c);
    } else {
        let _ = write!(out, "\\x{{{:X}}}", c as u32);
    }
}

struct Parser<'a> {
    chars: Vec<char>,
    i: usize,
    out: String,
    _src: &'a str,
}

/// What an escape outside or inside a class stands for.
enum Atom {
    Char(u32),
    /// Text to emit as is (a class shorthand such as `\d`).
    Class(String),
    /// Assertion such as `\b` (outside classes only).
    Assert(&'static str),
}

/// Translates an ECMA-262 pattern to regex-lite syntax.
pub fn translate(pattern: &str) -> Result<String, Unsupported> {
    let mut p = Parser {
        chars: pattern.chars().collect(),
        i: 0,
        out: String::new(),
        _src: pattern,
    };
    p.run()?;
    Ok(p.out)
}

impl Parser<'_> {
    fn peek(&self, k: usize) -> Option<char> {
        self.chars.get(self.i + k).copied()
    }

    fn run(&mut self) -> Result<(), Unsupported> {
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
                                return Err(Unsupported("lookahead".into()));
                            }
                            (Some('<'), Some('=')) | (Some('<'), Some('!')) => {
                                return Err(Unsupported("lookbehind".into()));
                            }
                            (Some(':'), _) => {
                                self.out.push_str("(?:");
                                self.i += 3;
                            }
                            (Some('<'), _) => {
                                // A named group: `(?<name>`, which regex-lite has.
                                self.out.push_str("(?<");
                                self.i += 3;
                                loop {
                                    match self.peek(0) {
                                        Some('>') => break,
                                        Some(c) if c.is_alphanumeric() || c == '_' => {
                                            self.out.push(c);
                                            self.i += 1;
                                        }
                                        _ => {
                                            return Err(Unsupported(
                                                "group name regex-lite does not accept".into(),
                                            ))
                                        }
                                    }
                                }
                                self.out.push('>');
                                self.i += 1;
                            }
                            _ => return Err(Unsupported("unknown group syntax `(?`".into())),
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

    fn push_cp(&mut self, cp: u32) -> Result<(), Unsupported> {
        let c = char::from_u32(cp).ok_or_else(|| Unsupported("lone surrogate escape".into()))?;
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

    /// An escape, the cursor just past the backslash.
    fn escape(&mut self, in_class: bool) -> Result<Atom, Unsupported> {
        let c = self
            .peek(0)
            .ok_or_else(|| Unsupported("trailing backslash".into()))?;
        self.i += 1;
        Ok(match c {
            'd' | 'D' | 'w' | 'W' => Atom::Class(format!("\\{c}")),
            's' if in_class => Atom::Class(ws_items(false)),
            's' => Atom::Class(format!("[{}]", ws_items(false))),
            'S' if in_class => Atom::Class(ws_items(true)),
            'S' => Atom::Class(format!("[{}]", ws_items(true))),
            'b' if in_class => Atom::Char(8),
            'b' => Atom::Assert("\\b"),
            'B' if !in_class => Atom::Assert("\\B"),
            't' => Atom::Char(9),
            'n' => Atom::Char(10),
            'v' => Atom::Char(11),
            'f' => Atom::Char(12),
            'r' => Atom::Char(13),
            '0' if !self.peek(0).is_some_and(|c| c.is_ascii_digit()) => Atom::Char(0),
            '1'..='9' if !in_class => return Err(Unsupported("backreference".into())),
            'k' if self.peek(0) == Some('<') => {
                return Err(Unsupported("named backreference".into()))
            }
            'p' | 'P' if self.peek(0) == Some('{') => {
                return Err(Unsupported("Unicode property escape".into()));
            }
            'c' if self.peek(0).is_some_and(|c| c.is_ascii_alphabetic()) => {
                let l = self.peek(0).unwrap();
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
                    let close = close.ok_or_else(|| Unsupported("bad \\u{...} escape".into()))?;
                    let s: String = self.chars[self.i + 1..self.i + close].iter().collect();
                    let v = u32::from_str_radix(&s, 16)
                        .map_err(|_| Unsupported("bad \\u{...} escape".into()))?;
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
    fn class(&mut self) -> Result<(), Unsupported> {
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
                            return Err(Unsupported("class range out of order".into()));
                        }
                        let lo = char::from_u32(*lo)
                            .ok_or_else(|| Unsupported("lone surrogate".into()))?;
                        let hi = char::from_u32(*hi)
                            .ok_or_else(|| Unsupported("lone surrogate".into()))?;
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
                None => return Err(Unsupported("unterminated character class".into())),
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

    fn class_atom(&mut self) -> Result<Atom, Unsupported> {
        let c = self
            .peek(0)
            .ok_or_else(|| Unsupported("unterminated character class".into()))?;
        self.i += 1;
        if c == '\\' {
            self.escape(true)
        } else {
            Ok(Atom::Char(c as u32))
        }
    }

    fn push_class_atom(body: &mut String, a: Atom) -> Result<(), Unsupported> {
        match a {
            Atom::Char(cp) => {
                let c = char::from_u32(cp).ok_or_else(|| Unsupported("lone surrogate".into()))?;
                let _ = write!(body, "\\x{{{:X}}}", c as u32);
            }
            Atom::Class(s) => body.push_str(&s),
            Atom::Assert(_) => unreachable!("no assertions in classes"),
        }
        Ok(())
    }
}
