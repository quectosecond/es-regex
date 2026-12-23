//! pattern-census: counts the ECMA-262 pattern features that JSON schemas use.
//!
//! ```text
//! pattern-census schemas LABEL DIR              every *.json under DIR is a schema
//! pattern-census set LABEL SETFILE DATAROOT     the `schema` and `resource` files a
//!                                               json-schema-check set list names
//! pattern-census cases LABEL PATH...            files holding arrays of {"schema", ...}
//!                                               (the JSON-Schema-Test-Suite's, or
//!                                               jsonschema's keyword cases); a
//!                                               directory is walked for *.json
//! pattern-census strings LABEL SETFILE DATAROOT the lengths of the keys and strings in
//!                                               a set list's `instance` files
//! ```
//!
//! Patterns are taken from schema positions only: `pattern` strings and
//! `patternProperties` keys, under every subschema keyword of drafts 7 to
//! 2020-12. The feature scan is lexical: it classifies what a pattern spells,
//! as ECMA-262 reads it, and does not validate it. The method and the results
//! are in docs/prior-art/pattern_census.md.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------- JSON --

/// A JSON value, with what the census reads kept and the rest dropped.
enum Json {
    Other,
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

struct Reader<'a> {
    b: &'a [u8],
    i: usize,
}

type R<T> = Result<T, String>;

impl Reader<'_> {
    fn err<T>(&self, what: &str) -> R<T> {
        Err(format!("{what} at byte {}", self.i))
    }

    fn ws(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.b.get(self.i) {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> R<()> {
        self.ws();
        if self.b.get(self.i) == Some(&c) {
            self.i += 1;
            Ok(())
        } else {
            self.err(&format!("expected {:?}", c as char))
        }
    }

    fn value(&mut self, depth: u32) -> R<Json> {
        if depth > 2000 {
            return self.err("nesting too deep");
        }
        self.ws();
        match self.b.get(self.i) {
            Some(b'{') => {
                self.i += 1;
                let mut m = Vec::new();
                self.ws();
                if self.b.get(self.i) == Some(&b'}') {
                    self.i += 1;
                    return Ok(Json::Obj(m));
                }
                loop {
                    self.ws();
                    let k = self.string()?;
                    self.eat(b':')?;
                    let v = self.value(depth + 1)?;
                    m.push((k, v));
                    self.ws();
                    match self.b.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            return Ok(Json::Obj(m));
                        }
                        _ => return self.err("expected , or }"),
                    }
                }
            }
            Some(b'[') => {
                self.i += 1;
                let mut a = Vec::new();
                self.ws();
                if self.b.get(self.i) == Some(&b']') {
                    self.i += 1;
                    return Ok(Json::Arr(a));
                }
                loop {
                    a.push(self.value(depth + 1)?);
                    self.ws();
                    match self.b.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(Json::Arr(a));
                        }
                        _ => return self.err("expected , or ]"),
                    }
                }
            }
            Some(b'"') => self.string().map(Json::Str),
            Some(_) => {
                // A number or a literal name: skipped, checked only loosely.
                let s = self.i;
                while let Some(c) = self.b.get(self.i) {
                    if c.is_ascii_alphanumeric() || matches!(c, b'-' | b'+' | b'.') {
                        self.i += 1;
                    } else {
                        break;
                    }
                }
                if self.i == s {
                    return self.err("unexpected byte");
                }
                Ok(Json::Other)
            }
            None => self.err("unexpected end"),
        }
    }

    fn hex4(&mut self) -> R<u32> {
        let h = self.b.get(self.i..self.i + 4).ok_or("short \\u escape")?;
        let s = std::str::from_utf8(h).map_err(|_| "bad \\u escape")?;
        let v = u32::from_str_radix(s, 16).map_err(|_| "bad \\u escape")?;
        self.i += 4;
        Ok(v)
    }

    fn string(&mut self) -> R<String> {
        if self.b.get(self.i) != Some(&b'"') {
            return self.err("expected a string");
        }
        self.i += 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let Some(&c) = self.b.get(self.i) else {
                return self.err("unterminated string");
            };
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let Some(&e) = self.b.get(self.i) else {
                        return self.err("bad escape");
                    };
                    self.i += 1;
                    let ch = match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hi = self.hex4()?;
                            if (0xD800..0xDC00).contains(&hi)
                                && self.b.get(self.i..self.i + 2) == Some(b"\\u")
                            {
                                let save = self.i;
                                self.i += 2;
                                let lo = self.hex4()?;
                                if (0xDC00..0xE000).contains(&lo) {
                                    char::from_u32(0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00))
                                        .unwrap_or('\u{FFFD}')
                                } else {
                                    self.i = save;
                                    '\u{FFFD}'
                                }
                            } else {
                                // A lone surrogate becomes U+FFFD: it cannot be
                                // held in a Rust string.
                                char::from_u32(hi).unwrap_or('\u{FFFD}')
                            }
                        }
                        _ => return self.err("bad escape"),
                    };
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                c => out.push(c),
            }
        }
        String::from_utf8(out).map_err(|_| "a string is not UTF-8".to_string())
    }
}

fn parse(bytes: &[u8]) -> R<Json> {
    let b = bytes.strip_prefix(b"\xEF\xBB\xBF").unwrap_or(bytes);
    let mut r = Reader { b, i: 0 };
    let v = r.value(0)?;
    r.ws();
    if r.i != r.b.len() {
        return r.err("trailing data");
    }
    Ok(v)
}

// -------------------------------------------------------- schema walk --

/// Where a pattern was found.
#[derive(Clone, Copy)]
enum Site {
    Pattern,
    PatternProperties,
}

/// Every pattern of the schema `v`, from schema positions only.
fn walk(v: &Json, out: &mut Vec<(String, Site)>) {
    let Json::Obj(m) = v else { return };
    for (k, x) in m {
        match k.as_str() {
            "pattern" => {
                if let Json::Str(s) = x {
                    out.push((s.clone(), Site::Pattern));
                }
            }
            "patternProperties" => {
                if let Json::Obj(pp) = x {
                    for (key, s) in pp {
                        out.push((key.clone(), Site::PatternProperties));
                        walk(s, out);
                    }
                }
            }
            // Maps of subschemas (`dependencies` holds arrays too, which
            // `walk` ignores).
            "properties" | "$defs" | "definitions" | "dependentSchemas" | "dependencies" => {
                if let Json::Obj(mm) = x {
                    for (_, s) in mm {
                        walk(s, out);
                    }
                }
            }
            // A subschema, or an array of them.
            "allOf"
            | "anyOf"
            | "oneOf"
            | "prefixItems"
            | "items"
            | "additionalItems"
            | "not"
            | "if"
            | "then"
            | "else"
            | "additionalProperties"
            | "unevaluatedProperties"
            | "unevaluatedItems"
            | "contains"
            | "propertyNames"
            | "contentSchema" => match x {
                Json::Arr(a) => a.iter().for_each(|s| walk(s, out)),
                _ => walk(x, out),
            },
            _ => {}
        }
    }
}

// -------------------------------------------------------- feature scan --

/// What one pattern spells.
#[derive(Default)]
struct Scan {
    flags: BTreeSet<String>,
    /// Characters of the pattern's source.
    chars: usize,
    /// Atoms, with every counted repetition expanded: an estimate of a
    /// Glushkov automaton's positions (or a Thompson NFA's character states).
    positions: u64,
    /// The largest bound of a counted repetition (`{n}`, `{n,}`, `{n,m}`).
    max_count: u64,
    captures: u64,
    max_backref: u64,
}

impl Scan {
    fn flag(&mut self, name: impl Into<String>) {
        self.flags.insert(name.into());
    }
}

/// ECMA-262's syntax characters, and `/`: what an identity escape may name
/// under the `u` flag (outside a class; `-` too inside one).
const SYNTAX: &str = "^$\\.*+?()[]{}|/";

/// What came last in a sequence, for the quantifier after it.
#[derive(Clone, Copy, Default, PartialEq)]
enum Last {
    #[default]
    None,
    Atom,
    Assertion,
    Group {
        quantified_inside: bool,
        lookaround: bool,
    },
}

/// One open group (the outermost is the pattern itself).
#[derive(Default)]
struct Frame {
    total: u64,
    last: u64,
    last_kind: Last,
    has_quant: bool,
    lookaround: bool,
}

fn atom(st: &mut [Frame], k: u64) {
    let t = st.last_mut().expect("the outermost frame stays");
    t.total = t.total.saturating_add(k);
    t.last = k;
    t.last_kind = Last::Atom;
}

fn assertion(st: &mut [Frame]) {
    let t = st.last_mut().expect("the outermost frame stays");
    t.last = 0;
    t.last_kind = Last::Assertion;
}

#[derive(PartialEq)]
enum Esc {
    Literal,
    Class,
    Assertion,
    Backref,
}

enum Count {
    Simple(char),
    Exact(u64),
    AtLeast(u64),
    Range(u64, u64),
}

/// An escape whose character after the backslash is at `j`: how many
/// characters it takes after the backslash, and what it stands for.
fn escape(cs: &[char], j: usize, in_class: bool, s: &mut Scan) -> (usize, Esc) {
    let Some(&e) = cs.get(j) else {
        s.flag("error: trailing \\");
        return (0, Esc::Literal);
    };
    let hex = |k: usize, len: usize| {
        cs.get(k..k + len)
            .is_some_and(|h| h.iter().all(|c| c.is_ascii_hexdigit()))
    };
    let close = |from: usize, c: char| cs.get(from..).and_then(|r| r.iter().position(|&x| x == c));
    match e {
        'd' | 'D' | 'w' | 'W' | 's' | 'S' => {
            s.flag(format!("escape: \\{e}"));
            (1, Esc::Class)
        }
        'b' | 'B' if !in_class => {
            s.flag(format!("assert: \\{e}"));
            (1, Esc::Assertion)
        }
        'b' => {
            s.flag("escape: \\b in a class (backspace)");
            (1, Esc::Literal)
        }
        'p' | 'P' if cs.get(j + 1) == Some(&'{') => match close(j + 2, '}') {
            Some(k) => {
                let name: String = cs[j + 2..j + 2 + k].iter().collect();
                s.flag(format!("escape: \\{e}{{...}}"));
                s.flag(format!("property: {name}"));
                (k + 3, Esc::Class)
            }
            None => {
                s.flag("error: unterminated \\p{");
                (1, Esc::Literal)
            }
        },
        'u' if cs.get(j + 1) == Some(&'{') => match close(j + 2, '}') {
            Some(k) if k > 0 && hex(j + 2, k) => {
                s.flag("escape: \\u{...}");
                (k + 3, Esc::Literal)
            }
            _ => {
                s.flag("annexB: identity escape \\u");
                (1, Esc::Literal)
            }
        },
        'u' if hex(j + 1, 4) => {
            let h: String = cs[j + 1..j + 5].iter().collect();
            let v = u32::from_str_radix(&h, 16).unwrap_or(0);
            if (0xD800..0xDC00).contains(&v)
                && cs.get(j + 5) == Some(&'\\')
                && cs.get(j + 6) == Some(&'u')
                && hex(j + 7, 4)
            {
                s.flag("escape: \\uXXXX\\uXXXX (a surrogate pair)");
                return (11, Esc::Literal);
            }
            if (0xD800..0xE000).contains(&v) {
                s.flag("escape: lone surrogate \\uXXXX");
            }
            s.flag("escape: \\uXXXX");
            (5, Esc::Literal)
        }
        'x' if hex(j + 1, 2) => {
            s.flag("escape: \\xHH");
            (3, Esc::Literal)
        }
        'c' if cs.get(j + 1).is_some_and(|c| c.is_ascii_alphabetic()) => {
            s.flag("escape: \\cX");
            (2, Esc::Literal)
        }
        '0' if !cs.get(j + 1).is_some_and(|c| c.is_ascii_digit()) => {
            s.flag("escape: \\0");
            (1, Esc::Literal)
        }
        '0'..='9' if in_class => {
            s.flag("annexB: octal or decimal escape in a class");
            (1, Esc::Literal)
        }
        '0' => {
            s.flag("annexB: legacy octal escape \\0N");
            (1, Esc::Literal)
        }
        '1'..='9' => {
            let k = cs[j..].iter().take_while(|c| c.is_ascii_digit()).count();
            let n: u64 = cs[j..j + k].iter().fold(0u64, |a, c| {
                a.saturating_mul(10)
                    .saturating_add(c.to_digit(10).unwrap_or(0) as u64)
            });
            s.max_backref = s.max_backref.max(n);
            s.flag("backref: \\N");
            (k, Esc::Backref)
        }
        'k' if cs.get(j + 1) == Some(&'<') => match close(j + 2, '>') {
            Some(k) => {
                s.flag("backref: \\k<name>");
                (k + 3, Esc::Backref)
            }
            None => {
                s.flag("error: unterminated \\k<");
                (1, Esc::Literal)
            }
        },
        't' | 'n' | 'v' | 'f' | 'r' => {
            s.flag("escape: \\t \\n \\v \\f \\r");
            (1, Esc::Literal)
        }
        '-' if in_class => {
            s.flag("escape: \\- in a class");
            (1, Esc::Literal)
        }
        e if SYNTAX.contains(e) => {
            s.flag("escape: identity escape of a syntax character or /");
            (1, Esc::Literal)
        }
        e => {
            s.flag(format!("annexB: identity escape \\{e}"));
            (1, Esc::Literal)
        }
    }
}

/// One class member at `k`, which it moves past: whether it is a single
/// character (not a class escape such as `\d`).
fn member(cs: &[char], k: &mut usize, s: &mut Scan) -> bool {
    let c = cs[*k];
    if c == '\\' {
        let (len, kind) = escape(cs, *k + 1, true, s);
        *k += 1 + len;
        kind != Esc::Class
    } else {
        if c == '[' {
            s.flag("class: [ inside a class");
        }
        if c == '&' && cs.get(*k + 1) == Some(&'&') {
            s.flag("class: && (v-mode syntax)");
        }
        if !c.is_ascii() {
            s.flag("class: non-ASCII member");
        }
        *k += 1;
        true
    }
}

/// A class whose first character after the `[` is at `j`: how many
/// characters it takes after the `[`.
fn class(cs: &[char], j: usize, s: &mut Scan) -> usize {
    let mut k = j;
    if cs.get(k) == Some(&'^') {
        s.flag("class: negated [^...]");
        k += 1;
    }
    if cs.get(k) == Some(&']') {
        s.flag(if k > j {
            "class: [^] (any character)"
        } else {
            "class: [] (no character)"
        });
        return k + 1 - j;
    }
    s.flag("class: [...]");
    // The member before a `-`: Some(true) a character, Some(false) a class
    // escape.
    let mut prev: Option<bool> = None;
    loop {
        let Some(&c) = cs.get(k) else {
            s.flag("error: unterminated class");
            return k - j;
        };
        match c {
            ']' => return k + 1 - j,
            '-' if prev.is_some() && cs.get(k + 1).is_some_and(|&c| c != ']') => {
                k += 1;
                let next_is_char = member(cs, &mut k, s);
                if prev == Some(false) || !next_is_char {
                    s.flag("annexB: class escape in a range");
                } else {
                    s.flag("class: range a-z");
                }
                prev = None;
            }
            _ => prev = Some(member(cs, &mut k, s)),
        }
    }
}

/// A group whose first character after the `(` is at `j`: how many characters
/// its opening takes after the `(`, and whether it is a lookaround.
fn group_open(cs: &[char], j: usize, s: &mut Scan) -> (usize, bool) {
    if cs.get(j) != Some(&'?') {
        s.flag("group: capturing ( )");
        s.captures += 1;
        return (0, false);
    }
    match (cs.get(j + 1), cs.get(j + 2)) {
        (Some(':'), _) => {
            s.flag("group: non-capturing (?: )");
            (2, false)
        }
        (Some('='), _) => {
            s.flag("lookaround: lookahead (?= )");
            (2, true)
        }
        (Some('!'), _) => {
            s.flag("lookaround: negative lookahead (?! )");
            (2, true)
        }
        (Some('<'), Some('=')) => {
            s.flag("lookaround: lookbehind (?<= )");
            (3, true)
        }
        (Some('<'), Some('!')) => {
            s.flag("lookaround: negative lookbehind (?<! )");
            (3, true)
        }
        (Some('<'), _) => match cs
            .get(j + 2..)
            .and_then(|r| r.iter().position(|&c| c == '>'))
        {
            Some(k) => {
                s.flag("group: named (?<name> )");
                s.captures += 1;
                (k + 3, false)
            }
            None => {
                s.flag("error: unterminated group name");
                (2, false)
            }
        },
        _ => {
            // Modifiers (ES2025): `(?i:...)`, `(?-i:...)`; anything else is an
            // error.
            let k = cs[j + 1..]
                .iter()
                .take_while(|c| matches!(c, 'i' | 'm' | 's' | '-'))
                .count();
            if k > 0 && cs.get(j + 1 + k) == Some(&':') {
                s.flag("group: modifiers (?ims-ims: )");
                (k + 2, false)
            } else {
                s.flag("error: unknown group (?");
                (1, false)
            }
        }
    }
}

/// A counted quantifier at `i` (on its `{`): how many characters it takes,
/// and its bounds.
fn counted(cs: &[char], i: usize) -> Option<(usize, Count)> {
    let num = |j: &mut usize| -> Option<u64> {
        let s = *j;
        let mut v: u64 = 0;
        while let Some(d) = cs.get(*j).and_then(|c| c.to_digit(10)) {
            v = v.saturating_mul(10).saturating_add(d as u64);
            *j += 1;
        }
        (*j > s).then_some(v)
    };
    let mut j = i + 1;
    let a = num(&mut j)?;
    let count = if cs.get(j) == Some(&',') {
        j += 1;
        match num(&mut j) {
            Some(b) => Count::Range(a, b),
            None => Count::AtLeast(a),
        }
    } else {
        Count::Exact(a)
    };
    (cs.get(j) == Some(&'}')).then_some((j + 1 - i, count))
}

fn quantify(st: &mut [Frame], count: Count, s: &mut Scan) {
    if !matches!(count, Count::Simple(_)) {
        s.flag("quant: counted, any form");
    }
    let copies = match count {
        Count::Simple(c) => {
            s.flag(format!("quant: {c}"));
            1
        }
        Count::Exact(k) => {
            s.flag("quant: {n}");
            s.max_count = s.max_count.max(k);
            k
        }
        Count::AtLeast(k) => {
            s.flag("quant: {n,}");
            s.max_count = s.max_count.max(k);
            k.saturating_add(1)
        }
        Count::Range(a, b) => {
            s.flag("quant: {n,m}");
            if a > b {
                s.flag("error: {n,m} with n > m");
            }
            s.max_count = s.max_count.max(b);
            b
        }
    };
    let t = st.last_mut().expect("the outermost frame stays");
    match t.last_kind {
        Last::None => s.flag("error: nothing to repeat"),
        Last::Assertion => s.flag("error: quantified anchor or \\b"),
        Last::Group {
            quantified_inside,
            lookaround,
        } => {
            if lookaround {
                s.flag("annexB: quantified lookaround");
            }
            if quantified_inside {
                s.flag("quant: over a group that holds a quantifier");
            }
        }
        Last::Atom => {}
    }
    if copies == 0 {
        t.total = t.total.saturating_sub(t.last);
    } else {
        t.total = t.total.saturating_add(t.last.saturating_mul(copies - 1));
    }
    t.last = t.last.saturating_mul(copies);
    t.has_quant = true;
    t.last_kind = Last::None;
}

fn scan(p: &str) -> Scan {
    let cs: Vec<char> = p.chars().collect();
    let n = cs.len();
    let mut s = Scan {
        chars: n,
        ..Default::default()
    };
    let mut st = vec![Frame::default()];
    // Anything but literal characters, identity escapes and the anchors at
    // either end.
    let mut nonliteral = false;
    let mut i = 0;
    while i < n {
        let c = cs[i];
        match c {
            '\\' => {
                let (len, kind) = escape(&cs, i + 1, false, &mut s);
                match kind {
                    Esc::Assertion => {
                        nonliteral = true;
                        assertion(&mut st);
                    }
                    Esc::Literal => atom(&mut st, 1),
                    Esc::Class | Esc::Backref => {
                        nonliteral = true;
                        atom(&mut st, 1);
                    }
                }
                i += 1 + len;
            }
            '[' => {
                let len = class(&cs, i + 1, &mut s);
                nonliteral = true;
                atom(&mut st, 1);
                i += 1 + len;
            }
            '(' => {
                nonliteral = true;
                let (len, lookaround) = group_open(&cs, i + 1, &mut s);
                st.push(Frame {
                    lookaround,
                    ..Default::default()
                });
                i += 1 + len;
            }
            ')' => {
                if st.len() > 1 {
                    let g = st.pop().expect("checked");
                    let t = st.last_mut().expect("the outermost frame stays");
                    t.total = t.total.saturating_add(g.total);
                    t.last = g.total;
                    t.last_kind = Last::Group {
                        quantified_inside: g.has_quant,
                        lookaround: g.lookaround,
                    };
                    t.has_quant |= g.has_quant;
                } else {
                    s.flag("error: unbalanced )");
                }
                i += 1;
            }
            '|' => {
                nonliteral = true;
                if st.len() == 1 {
                    s.flag("shape: top-level alternation");
                }
                let t = st.last_mut().expect("the outermost frame stays");
                t.last = 0;
                t.last_kind = Last::None;
                i += 1;
            }
            '*' | '+' | '?' | '{' => {
                let (len, count) = if c == '{' {
                    match counted(&cs, i) {
                        Some(x) => x,
                        None => {
                            s.flag("annexB: lone {");
                            atom(&mut st, 1);
                            i += 1;
                            continue;
                        }
                    }
                } else {
                    (1, Count::Simple(c))
                };
                nonliteral = true;
                i += len;
                if cs.get(i) == Some(&'?') {
                    s.flag("quant: lazy");
                    i += 1;
                }
                quantify(&mut st, count, &mut s);
            }
            '}' => {
                s.flag("annexB: lone }");
                atom(&mut st, 1);
                i += 1;
            }
            ']' => {
                s.flag("annexB: lone ]");
                atom(&mut st, 1);
                i += 1;
            }
            '.' => {
                s.flag("atom: . (dot)");
                nonliteral = true;
                atom(&mut st, 1);
                i += 1;
            }
            '^' => {
                if i != 0 {
                    s.flag("assert: ^ not first");
                    nonliteral = true;
                }
                assertion(&mut st);
                i += 1;
            }
            '$' => {
                if i + 1 != n {
                    s.flag("assert: $ not last");
                    nonliteral = true;
                }
                assertion(&mut st);
                i += 1;
            }
            c => {
                if !c.is_ascii() {
                    s.flag("atom: non-ASCII literal character");
                }
                atom(&mut st, 1);
                i += 1;
            }
        }
    }
    if st.len() > 1 {
        s.flag("error: unterminated group");
        while st.len() > 1 {
            let g = st.pop().expect("checked");
            let t = st.last_mut().expect("the outermost frame stays");
            t.total = t.total.saturating_add(g.total);
        }
    }
    s.positions = st[0].total;
    if s.max_backref > s.captures {
        s.flag("annexB: \\N past the group count (an octal escape without u)");
    }

    // The pattern's shape: its anchors, and whether it is a plain literal.
    let start = cs.first() == Some(&'^');
    let end = n > 0 && cs[n - 1] == '$' && !s.flags.contains("shape: top-level alternation") && {
        // The `$` is an anchor unless escaped (an odd run of backslashes).
        cs[..n - 1].iter().rev().take_while(|&&c| c == '\\').count() % 2 == 0
    };
    let alt = s.flags.contains("shape: top-level alternation");
    s.flag(match (start && !alt, end) {
        (true, true) => "shape: anchored at both ends (^...$)",
        (true, false) => "shape: anchored at the start only (^...)",
        (false, true) => "shape: anchored at the end only (...$)",
        (false, false) => "shape: unanchored",
    });
    if !nonliteral {
        s.flag(if s.positions == 0 {
            "shape: empty or anchors only"
        } else {
            "shape: a plain literal (after the anchors)"
        });
    }

    // What an engine needs for it.
    let any = |s: &Scan, pre: &str| s.flags.iter().any(|f| f.starts_with(pre));
    let backref = any(&s, "backref:");
    let look = any(&s, "lookaround:");
    let prop = s.flags.contains("escape: \\p{...}") || s.flags.contains("escape: \\P{...}");
    let annex_b = any(&s, "annexB:");
    let error = any(&s, "error:");
    if backref {
        s.flag("needs: backreferences");
    }
    if look {
        s.flag("needs: lookaround");
    }
    if prop {
        s.flag("needs: Unicode property escapes");
    }
    if annex_b {
        s.flag("needs: Annex B syntax (a SyntaxError under u)");
    }
    if error {
        s.flag("needs: nothing (a SyntaxError in every mode)");
    }
    if !(backref || look || prop || annex_b || error) {
        s.flag("needs: a regular engine, u syntax, no property data");
    }
    s
}

// ------------------------------------------------------------- tallies --

#[derive(Default)]
struct Tally {
    files: usize,
    failed: Vec<(PathBuf, String)>,
    files_with_patterns: usize,
    occurrences: usize,
    at_pattern: usize,
    at_pattern_properties: usize,
    occ: BTreeMap<String, usize>,
    scans: BTreeMap<String, Scan>,
    flag_files: BTreeMap<String, usize>,
}

impl Tally {
    fn add_file(&mut self, path: &Path, patterns: R<Vec<(String, Site)>>) {
        self.files += 1;
        let patterns = match patterns {
            Ok(p) => p,
            Err(e) => {
                self.failed.push((path.to_path_buf(), e));
                return;
            }
        };
        if patterns.is_empty() {
            return;
        }
        self.files_with_patterns += 1;
        let mut file_flags = BTreeSet::new();
        for (p, site) in patterns {
            self.occurrences += 1;
            match site {
                Site::Pattern => self.at_pattern += 1,
                Site::PatternProperties => self.at_pattern_properties += 1,
            }
            *self.occ.entry(p.clone()).or_default() += 1;
            let sc = self.scans.entry(p).or_insert_with_key(|p| scan(p));
            file_flags.extend(sc.flags.iter().cloned());
        }
        for f in file_flags {
            *self.flag_files.entry(f).or_default() += 1;
        }
    }

    fn report(&self, label: &str) {
        println!("## {label}\n");
        println!(
            "- files read: {}, failed to parse: {}",
            self.files,
            self.failed.len()
        );
        for (p, e) in &self.failed {
            println!("  - {}: {e}", p.display());
        }
        println!(
            "- files with at least one pattern: {}",
            self.files_with_patterns
        );
        println!(
            "- pattern occurrences: {} ({} `pattern`, {} `patternProperties` keys); distinct patterns: {}",
            self.occurrences,
            self.at_pattern,
            self.at_pattern_properties,
            self.scans.len()
        );
        println!();

        // Per flag: occurrences, distinct patterns, files.
        let mut rows: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        for (p, sc) in &self.scans {
            for f in &sc.flags {
                let r = rows.entry(f.as_str()).or_default();
                r.0 += self.occ[p];
                r.1 += 1;
            }
        }
        let groups = [
            "needs:",
            "shape:",
            "lookaround:",
            "backref:",
            "property:",
            "escape:",
            "class:",
            "group:",
            "quant:",
            "assert:",
            "atom:",
            "annexB:",
            "error:",
        ];
        println!("| feature | occurrences | distinct | files |");
        println!("|---|---:|---:|---:|");
        for g in groups {
            let mut these: Vec<_> = rows.iter().filter(|(f, _)| f.starts_with(g)).collect();
            these.sort_by(|a, b| b.1 .1.cmp(&a.1 .1).then(a.0.cmp(b.0)));
            for (f, (o, d)) in these {
                let files = self.flag_files.get(*f).copied().unwrap_or(0);
                let f = f.replace('|', "\\|");
                println!("| {f} | {o} | {d} | {files} |");
            }
        }
        println!();

        // Distributions over distinct patterns.
        let mut chars: Vec<u64> = self.scans.values().map(|s| s.chars as u64).collect();
        let mut pos: Vec<u64> = self.scans.values().map(|s| s.positions).collect();
        chars.sort_unstable();
        pos.sort_unstable();
        println!(
            "- pattern length in characters (distinct patterns): median {}, 90th {}, 99th {}, max {}",
            pct(&chars, 50),
            pct(&chars, 90),
            pct(&chars, 99),
            chars.last().copied().unwrap_or(0)
        );
        println!(
            "- positions with counted repetitions expanded: median {}, 90th {}, 99th {}, max {}",
            pct(&pos, 50),
            pct(&pos, 90),
            pct(&pos, 99),
            pos.last().copied().unwrap_or(0)
        );
        let bucket = |v: &[u64], lo: u64, hi: u64| v.iter().filter(|&&x| x > lo && x <= hi).count();
        println!(
            "- positions: <=16: {}, 17-64: {}, 65-128: {}, 129-256: {}, 257-1024: {}, >1024: {}",
            bucket(&pos, 0, 16) + pos.iter().filter(|&&x| x == 0).count(),
            bucket(&pos, 16, 64),
            bucket(&pos, 64, 128),
            bucket(&pos, 128, 256),
            bucket(&pos, 256, 1024),
            bucket(&pos, 1024, u64::MAX)
        );
        let mut mc: Vec<u64> = self
            .scans
            .values()
            .filter(|s| s.max_count > 0)
            .map(|s| s.max_count)
            .collect();
        mc.sort_unstable();
        println!(
            "- largest counted bound, of the {} distinct patterns with one: median {}, 90th {}, max {}; >=100: {}, >=1000: {}",
            mc.len(),
            pct(&mc, 50),
            pct(&mc, 90),
            mc.last().copied().unwrap_or(0),
            mc.iter().filter(|&&x| x >= 100).count(),
            mc.iter().filter(|&&x| x >= 1000).count()
        );
        println!();

        // The longest patterns, abbreviated.
        let mut long: Vec<(&String, &Scan)> = self.scans.iter().collect();
        long.sort_by(|a, b| b.1.chars.cmp(&a.1.chars).then(a.0.cmp(b.0)));
        println!("<details><summary>The five longest distinct patterns</summary>\n");
        for (p, s) in long.iter().take(5) {
            let head: String = p.chars().take(100).collect();
            println!(
                "- {} characters, {} positions, {}x: `{}...`",
                s.chars,
                s.positions,
                self.occ[*p],
                head.replace('`', "\\`")
            );
        }
        println!("\n</details>\n");

        // The non-regular and Annex B patterns themselves, for reading.
        for (title, pre) in [
            ("lookaround", "needs: lookaround"),
            ("backreferences", "needs: backreferences"),
            ("Annex B syntax", "needs: Annex B"),
            ("errors in every mode", "needs: nothing"),
        ] {
            let list: Vec<_> = self
                .scans
                .iter()
                .filter(|(_, s)| s.flags.iter().any(|f| f.starts_with(pre)))
                .collect();
            if list.is_empty() {
                continue;
            }
            println!(
                "<details><summary>Distinct patterns with {title} ({})</summary>\n",
                list.len()
            );
            for (p, _) in list.iter().take(60) {
                println!("- `{}` ({}x)", p.replace('`', "\\`"), self.occ[*p]);
            }
            if list.len() > 60 {
                println!("- ... and {} more", list.len() - 60);
            }
            println!("\n</details>\n");
        }
    }
}

fn pct(v: &[u64], p: usize) -> u64 {
    if v.is_empty() {
        return 0;
    }
    v[((v.len() - 1) * p) / 100]
}

// --------------------------------------------------------------- modes --

fn json_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            json_files(&p, out);
        } else if p.extension().is_some_and(|e| e == "json") {
            out.push(p);
        }
    }
}

fn read(path: &Path) -> R<Json> {
    let bytes = fs::read(path).map_err(|e| e.to_string())?;
    parse(&bytes)
}

fn schema_patterns(path: &Path) -> R<Vec<(String, Site)>> {
    let v = read(path)?;
    let mut out = Vec::new();
    walk(&v, &mut out);
    Ok(out)
}

fn case_patterns(path: &Path) -> R<Vec<(String, Site)>> {
    let v = read(path)?;
    let mut out = Vec::new();
    if let Json::Arr(cases) = v {
        for c in cases {
            if let Json::Obj(m) = c {
                for (k, s) in m {
                    if k == "schema" {
                        walk(&s, &mut out);
                    }
                }
            }
        }
    }
    Ok(out)
}

/// The paths a set list names on lines whose first word is one of `kinds`.
fn set_paths(setfile: &Path, root: &Path, kinds: &[&str]) -> Vec<PathBuf> {
    let text = fs::read_to_string(setfile).unwrap_or_else(|e| {
        eprintln!("{}: {e}", setfile.display());
        std::process::exit(2);
    });
    let mut seen = BTreeSet::new();
    for line in text.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() >= 3 && kinds.contains(&w[0]) {
            seen.insert(root.join(w[2]));
        }
    }
    seen.into_iter().collect()
}

#[derive(Default)]
struct Lengths {
    keys: Vec<u64>,
    keys_ascii: usize,
    values: Vec<u64>,
    values_ascii: usize,
}

fn lengths(v: &Json, l: &mut Lengths) {
    match v {
        Json::Str(s) => {
            l.values.push(s.len() as u64);
            l.values_ascii += s.is_ascii() as usize;
        }
        Json::Arr(a) => a.iter().for_each(|x| lengths(x, l)),
        Json::Obj(m) => {
            for (k, x) in m {
                l.keys.push(k.len() as u64);
                l.keys_ascii += k.is_ascii() as usize;
                lengths(x, l);
            }
        }
        Json::Other => {}
    }
}

fn report_lengths(label: &str, files: usize, failed: usize, l: &mut Lengths) {
    println!("## {label}\n");
    println!("- instance files read: {files}, failed to parse: {failed}\n");
    println!("| strings | count | ASCII-only | median bytes | 90th | 99th | max | <=16 | 17-64 | 65-256 | >256 |");
    println!("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
    for (name, v, ascii) in [
        ("object keys", &mut l.keys, l.keys_ascii),
        ("string values", &mut l.values, l.values_ascii),
    ] {
        v.sort_unstable();
        let b = |lo: u64, hi: u64| v.iter().filter(|&&x| x >= lo && x <= hi).count();
        println!(
            "| {name} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
            v.len(),
            ascii,
            pct(v, 50),
            pct(v, 90),
            pct(v, 99),
            v.last().copied().unwrap_or(0),
            b(0, 16),
            b(17, 64),
            b(65, 256),
            b(257, u64::MAX)
        );
    }
    println!();
}

fn usage() -> ! {
    eprintln!(
        "usage: pattern-census schemas LABEL DIR | set LABEL SETFILE DATAROOT | \
         cases LABEL PATH... | strings LABEL SETFILE DATAROOT"
    );
    std::process::exit(2);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 3 {
        usage();
    }
    let label = &args[1];
    match args[0].as_str() {
        "schemas" => {
            let mut files = Vec::new();
            json_files(Path::new(&args[2]), &mut files);
            let mut t = Tally::default();
            for f in &files {
                t.add_file(f, schema_patterns(f));
            }
            t.report(label);
        }
        "set" if args.len() == 4 => {
            let files = set_paths(
                Path::new(&args[2]),
                Path::new(&args[3]),
                &["schema", "resource"],
            );
            let mut t = Tally::default();
            for f in &files {
                t.add_file(f, schema_patterns(f));
            }
            t.report(label);
        }
        "cases" => {
            let mut files = Vec::new();
            for a in &args[2..] {
                let p = Path::new(a);
                if p.is_dir() {
                    json_files(p, &mut files);
                } else {
                    files.push(p.to_path_buf());
                }
            }
            let mut t = Tally::default();
            for f in &files {
                t.add_file(f, case_patterns(f));
            }
            t.report(label);
        }
        "strings" if args.len() == 4 => {
            let files = set_paths(Path::new(&args[2]), Path::new(&args[3]), &["instance"]);
            let mut l = Lengths::default();
            let mut failed = 0;
            for f in &files {
                match read(f) {
                    Ok(v) => lengths(&v, &mut l),
                    Err(e) => {
                        failed += 1;
                        eprintln!("{}: {e}", f.display());
                    }
                }
            }
            report_lengths(label, files.len(), failed, &mut l);
        }
        _ => usage(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn has(p: &str, f: &str) -> bool {
        scan(p).flags.contains(f)
    }

    #[test]
    fn shapes() {
        assert!(has("^abc$", "shape: anchored at both ends (^...$)"));
        assert!(has("^abc$", "shape: a plain literal (after the anchors)"));
        assert!(has("^x-", "shape: anchored at the start only (^...)"));
        assert!(has("a\\$", "shape: unanchored"));
        assert!(has("^a|b$", "shape: top-level alternation"));
        assert!(has("^a|b$", "shape: unanchored"));
        assert!(!has(
            "^[a-z]+$",
            "shape: a plain literal (after the anchors)"
        ));
        assert!(has(
            "^[a-z]+$",
            "needs: a regular engine, u syntax, no property data"
        ));
    }

    #[test]
    fn features() {
        assert!(has("^(?!foo).*$", "needs: lookaround"));
        assert!(has("(a)\\1", "needs: backreferences"));
        assert!(has("\\p{Letter}", "property: Letter"));
        assert!(has("\\p{Letter}", "needs: Unicode property escapes"));
        assert!(has("a{", "annexB: lone {"));
        assert!(has("\\-", "annexB: identity escape \\-"));
        assert!(has("[\\-]", "escape: \\- in a class"));
        assert!(has("[\\w-z]", "annexB: class escape in a range"));
        assert!(has("(?<n>a)\\k<n>", "backref: \\k<name>"));
        assert!(has(
            "\\1",
            "annexB: \\N past the group count (an octal escape without u)"
        ));
        assert!(has("(a+)+", "quant: over a group that holds a quantifier"));
        assert!(has("(?=a)*", "annexB: quantified lookaround"));
        assert!(has("[^]", "class: [^] (any character)"));
    }

    #[test]
    fn positions() {
        assert_eq!(scan("^abc$").positions, 3);
        assert_eq!(scan("^.{1,255}$").positions, 255);
        assert_eq!(scan("^(ab){3}$").positions, 6);
        assert_eq!(scan("a{0}b").positions, 1);
        assert_eq!(scan("(a|bc)").positions, 3);
        assert_eq!(scan("\\uD83D\\uDE00").positions, 1);
        assert_eq!(scan("\\p{Lu}x").positions, 2);
    }

    #[test]
    fn walks_schema_positions_only() {
        let v = parse(
            br#"{"properties":{"pattern":{"pattern":"^a"}},
                "patternProperties":{"^x-":{"items":[{"pattern":"b"}]}},
                "examples":[{"pattern":"no"}],"default":{"pattern":"no"}}"#,
        )
        .unwrap();
        let mut out = Vec::new();
        walk(&v, &mut out);
        let got: Vec<&str> = out.iter().map(|(p, _)| p.as_str()).collect();
        assert_eq!(got, ["^a", "^x-", "b"]);
    }

    #[test]
    fn json_escapes() {
        // A JSON string with an escaped e-acute, an escaped surrogate pair
        // and an escaped backslash, built so that no JSON escape appears in
        // this source as such.
        let bs = ["\"", "\\", "u00e9", "\\", "ud83d", "\\", "ude00", "\\\\d\""].concat();
        let v = parse(bs.as_bytes()).unwrap();
        match v {
            Json::Str(s) => assert_eq!(s, "\u{e9}\u{1F600}\\d"),
            _ => panic!(),
        }
    }
}
