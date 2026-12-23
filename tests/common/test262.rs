//! test262's RegExp tests read without a JavaScript host: a small
//! JavaScript lexer of this file's own (no dependencies) and the extractor
//! of the cases it can decide (`tests/test262_syntax.rs` says which, and
//! why). Shared by the syntax test and the differential tests against V8
//! (`src/node_differential.rs`), which match the same patterns.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
#[allow(unused_imports)]
use std::prelude::rust_2021::*;
use std::{format, vec};

use es_regex::Options;

/// Where `tools/fetch_test262.sh` puts test262.
pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("data/test262")
}

/// Every test file under `base/test/` (fixtures excluded), sorted.
pub fn files(base: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut stack = vec![base.join("test")];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "js")
                && !p.to_string_lossy().contains("_FIXTURE")
            {
                files.push(p);
            }
        }
    }
    files.sort();
    files
}

// ---- a small JavaScript lexer ----

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Punct(char),
    /// A string literal's value; `None` if it cannot be a Rust string (a
    /// lone surrogate) or uses a legacy octal escape.
    Str(Option<String>),
    Regex {
        body: String,
        flags: String,
    },
    Num,
    Template,
}

fn is_line_terminator(c: char) -> bool {
    matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}')
}

fn is_ident_start(c: char) -> bool {
    c == '$' || c == '_' || c.is_alphabetic()
}

fn is_ident_part(c: char) -> bool {
    is_ident_start(c) || c.is_alphanumeric() || c == '\u{200C}' || c == '\u{200D}'
}

/// Whether a `/` after `prev` starts a regular-expression literal rather
/// than a division (the usual heuristic; good enough for test262's style).
fn regex_allowed(prev: Option<&Tok>) -> bool {
    match prev {
        None => true,
        Some(Tok::Punct(')' | ']')) => false,
        Some(Tok::Punct(_)) => true,
        Some(Tok::Ident(k)) => matches!(
            k.as_str(),
            "return"
                | "typeof"
                | "instanceof"
                | "in"
                | "of"
                | "new"
                | "delete"
                | "void"
                | "throw"
                | "case"
                | "do"
                | "else"
                | "yield"
                | "await"
        ),
        Some(_) => false,
    }
}

fn hex(c: &[char], i: usize, n: usize) -> Option<u32> {
    let s = c.get(i..i + n)?;
    s.iter().try_fold(0u32, |v, ch| {
        v.checked_mul(16)?.checked_add(ch.to_digit(16)?)
    })
}

/// A string literal starting at `c[*i]` (the quote), decoded through
/// UTF-16 code units as JavaScript holds them.
fn push(units: &mut Vec<u16>, cp: u32) {
    if let Some(ch) = char::from_u32(cp) {
        let mut b = [0u16; 2];
        units.extend_from_slice(ch.encode_utf16(&mut b));
    } else if let Ok(u) = u16::try_from(cp) {
        units.push(u); // a lone surrogate
    }
}

fn string(c: &[char], i: &mut usize) -> Result<Option<String>, &'static str> {
    let q = c[*i];
    *i += 1;
    let mut units: Vec<u16> = Vec::new();
    let mut representable = true;
    loop {
        let ch = *c.get(*i).ok_or("unterminated string")?;
        *i += 1;
        if ch == q {
            break;
        }
        if ch == '\n' || ch == '\r' {
            return Err("line break in a string");
        }
        if ch != '\\' {
            push(&mut units, u32::from(ch));
            continue;
        }
        let e = *c.get(*i).ok_or("unterminated string")?;
        *i += 1;
        match e {
            'n' => push(&mut units, 0x0A),
            't' => push(&mut units, 0x09),
            'r' => push(&mut units, 0x0D),
            'b' => push(&mut units, 0x08),
            'f' => push(&mut units, 0x0C),
            'v' => push(&mut units, 0x0B),
            '0' if !c.get(*i).is_some_and(char::is_ascii_digit) => push(&mut units, 0),
            '0'..='9' => representable = false,
            'x' => {
                let v = hex(c, *i, 2).ok_or("bad \\x in a string")?;
                *i += 2;
                push(&mut units, v);
            }
            'u' if c.get(*i) == Some(&'{') => {
                let close = (*i..c.len())
                    .find(|&j| c[j] == '}')
                    .ok_or("bad \\u{ in a string")?;
                let v = hex(c, *i + 1, close - *i - 1).ok_or("bad \\u{ in a string")?;
                *i = close + 1;
                push(&mut units, v);
            }
            'u' => {
                let v = hex(c, *i, 4).ok_or("bad \\u in a string")?;
                *i += 4;
                units.push(v as u16);
            }
            '\r' => {
                if c.get(*i) == Some(&'\n') {
                    *i += 1;
                }
            }
            '\n' | '\u{2028}' | '\u{2029}' => {}
            other => push(&mut units, u32::from(other)),
        }
    }
    Ok(if representable {
        String::from_utf16(&units).ok()
    } else {
        None
    })
}

/// A regular-expression literal starting at `c[i]` (its `/`): its body, its
/// flags and the index just past it.
fn regex_literal(c: &[char], i: usize) -> Result<(String, String, usize), &'static str> {
    let mut j = i + 1;
    let mut in_class = false;
    loop {
        let t = *c.get(j).ok_or("unterminated regular expression")?;
        if is_line_terminator(t) {
            return Err("line terminator in a regular expression");
        }
        match t {
            '\\' => {
                if c.get(j + 1).is_none_or(|&n| is_line_terminator(n)) {
                    return Err("line terminator in a regular expression");
                }
                j += 1;
            }
            '[' => in_class = true,
            ']' => in_class = false,
            '/' if !in_class => break,
            _ => {}
        }
        j += 1;
    }
    let body: String = c[i + 1..j].iter().collect();
    let mut k = j + 1;
    while k < c.len() && is_ident_part(c[k]) {
        k += 1;
    }
    if c.get(k) == Some(&'\\') {
        return Err("an escape in regular-expression flags");
    }
    let flags = c[j + 1..k].iter().collect();
    Ok((body, flags, k))
}

/// The tokens of `src`, and how many times a `/` after `)` was read as a
/// division although a regular-expression literal could start there (`if
/// (x) /a/u.test(s)`): the usual heuristic cannot tell them apart, so the
/// caller counts each as a skip rather than drop a literal silently.
pub fn lex(src: &str) -> Result<(Vec<Tok>, usize), &'static str> {
    let c: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    let mut ambiguous = 0;
    if c.starts_with(&['#', '!']) {
        while i < c.len() && !is_line_terminator(c[i]) {
            i += 1;
        }
    }
    while i < c.len() {
        let ch = c[i];
        let next = c.get(i + 1).copied();
        if ch.is_whitespace() || ch == '\u{FEFF}' {
            i += 1;
        } else if ch == '/' && next == Some('/') {
            while i < c.len() && !is_line_terminator(c[i]) {
                i += 1;
            }
        } else if ch == '/' && next == Some('*') {
            i += 2;
            loop {
                if i + 1 >= c.len() {
                    return Err("unterminated comment");
                }
                if c[i] == '*' && c[i + 1] == '/' {
                    i += 2;
                    break;
                }
                i += 1;
            }
        } else if ch == '"' || ch == '\'' {
            out.push(Tok::Str(string(&c, &mut i)?));
        } else if ch == '`' {
            // A template, skipped whole; `${...}` nesting by braces.
            i += 1;
            let mut depth = 0usize;
            loop {
                let t = *c.get(i).ok_or("unterminated template")?;
                i += 1;
                match t {
                    '\\' => i += 1,
                    '`' if depth == 0 => break,
                    '$' if depth == 0 && c.get(i) == Some(&'{') => {
                        depth = 1;
                        i += 1;
                    }
                    '{' if depth > 0 => depth += 1,
                    '}' if depth > 0 => depth -= 1,
                    _ => {}
                }
            }
            out.push(Tok::Template);
        } else if ch.is_ascii_digit() || (ch == '.' && next.is_some_and(|d| d.is_ascii_digit())) {
            while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == '.' || c[i] == '_') {
                i += 1;
            }
            out.push(Tok::Num);
        } else if is_ident_start(ch) || ch == '\\' {
            let s = i;
            i += 1;
            while i < c.len() && (is_ident_part(c[i]) || c[i] == '\\') {
                i += 1;
            }
            out.push(Tok::Ident(c[s..i].iter().collect()));
        } else if ch == '/' && regex_allowed(out.last()) {
            let (body, flags, k) = regex_literal(&c, i)?;
            out.push(Tok::Regex { body, flags });
            i = k;
        } else {
            if ch == '/' && out.last() == Some(&Tok::Punct(')')) && regex_literal(&c, i).is_ok() {
                ambiguous += 1;
            }
            out.push(Tok::Punct(ch));
            i += 1;
        }
    }
    Ok((out, ambiguous))
}

// ---- the cases ----

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Family {
    /// (a): a negative test's sole literal.
    Negative,
    /// (b): a literal or a call that must compile.
    Positive,
    /// (c): a call inside `assert.throws(SyntaxError, ...)`.
    Throws,
}

impl Family {
    pub fn name(self) -> &'static str {
        match self {
            Self::Negative => "(a) negative tests, regex literal",
            Self::Positive => "(b) literals and RegExp calls that must compile",
            Self::Throws => "(c) RegExp calls in assert.throws(SyntaxError)",
        }
    }
}

pub struct Case {
    pub path: String,
    pub pattern: String,
    /// The flags the case is decided with: the test's, with `u` added for
    /// the files of [`U_INVARIANT`].
    pub flags: String,
    pub family: Family,
    /// Whether `u` was added (the test itself is not `u` mode).
    pub u_added: bool,
}

/// Why each group of [`U_INVARIANT`] files has the same verdict with `u`.
const MODIFIERS: &str = "modifier groups: the Atom `(?` RegularExpressionModifiers \
    [`-` RegularExpressionModifiers] `:` Disjunction `)` and its early errors (§22.2.1, \
    §22.2.1.1) take no UnicodeMode parameter, Annex B (B.1.2) gives `(?` no other reading, \
    and each pattern's other text is `a` or nothing, which reads the same in both modes; so \
    every pattern (valid, or invalid for a repeated, contradictory or unknown modifier, a \
    missing `:`, or an escape, NUL, combining mark, ZWJ, ZWNJ, LRM or ZWNBSP where a modifier \
    goes) has one verdict with and without `u`";
const DUPLICATES: &str = "duplicate named groups: every pattern holds a GroupName, so \
    without `u` ParsePattern parses it with NamedCaptureGroups too (B.1.2.9), where `\\k<name>` \
    and the duplicate-name early error (§22.2.1.1) read as under `u`; the rest is groups, \
    alternatives, `{2}`, `^`, `$` and letters, which read the same in both modes";

/// test262's ES2025 syntax tests (modifiers, duplicate named groups) are
/// mostly written without `u`, which this harness otherwise skips. For these
/// files, read one by one at the pinned commit, the verdict does not depend
/// on `u`, so their patterns are decided again with `u` added: (path
/// prefix, the number of files it matches at the pinned commit, why).
pub const U_INVARIANT: &[(&str, usize, &str)] = &[
    ("test/built-ins/RegExp/early-err-modifiers-", 22, MODIFIERS),
    (
        "test/built-ins/RegExp/syntax-err-arithmetic-modifiers-",
        55,
        MODIFIERS,
    ),
    (
        "test/language/literals/regexp/early-err-modifiers-",
        25,
        MODIFIERS,
    ),
    (
        "test/language/literals/regexp/early-err-arithmetic-modifiers-",
        58,
        MODIFIERS,
    ),
    (
        "test/built-ins/RegExp/regexp-modifiers/syntax/valid/",
        8,
        MODIFIERS,
    ),
    (
        "test/built-ins/RegExp/duplicate-named-capturing-groups-syntax.js",
        1,
        DUPLICATES,
    ),
    (
        "test/annexB/built-ins/RegExp/prototype/compile/duplicate-named-capturing-groups-syntax.js",
        1,
        DUPLICATES,
    ),
    (
        "test/built-ins/RegExp/named-groups/duplicate-names-",
        10,
        DUPLICATES,
    ),
    (
        "test/built-ins/RegExp/prototype/exec/duplicate-named-",
        2,
        DUPLICATES,
    ),
];

pub fn u_invariant(path: &str) -> bool {
    U_INVARIANT.iter().any(|(p, _, _)| path.starts_with(p))
}

/// The [`Options`] of a flags string; `Err` with a skip reason if the flags
/// are not `u` mode or are invalid.
///
/// `m` and `s` become options; `i` does not. The grammar's only parameters
/// are UnicodeMode, UnicodeSetsMode and NamedCaptureGroups, so `i` cannot
/// change a syntax verdict, and deciding with it would let the refusal of
/// `i` as not yet supported hide a pattern the parser wrongly accepts.
pub fn options_of(flags: &str) -> Result<Options, &'static str> {
    let mut seen = String::new();
    for f in flags.chars() {
        if !"dgimsuvy".contains(f) || seen.contains(f) {
            return Err("invalid flags (an error of the literal or call, not the pattern)");
        }
        seen.push(f);
    }
    if seen.contains('u') && seen.contains('v') {
        return Err("invalid flags (an error of the literal or call, not the pattern)");
    }
    if seen.contains('v') {
        return Err("v mode");
    }
    if !seen.contains('u') {
        return Err("not u mode");
    }
    let mut o = Options::new();
    o.multiline = seen.contains('m');
    o.dot_all = seen.contains('s');
    Ok(o)
}

struct Meta {
    negative: bool,
    parse_syntax_error: bool,
}

fn meta(src: &str) -> Meta {
    let fm = src
        .find("/*---")
        .and_then(|s| src[s..].find("---*/").map(|e| &src[s..s + e]))
        .unwrap_or("");
    let neg = fm.find("negative:").map(|n| &fm[n..]);
    Meta {
        negative: neg.is_some(),
        parse_syntax_error: neg.is_some_and(|n| {
            n.lines().take(4).any(|l| l.trim() == "phase: parse")
                && n.lines().take(4).any(|l| l.trim() == "type: SyntaxError")
        }),
    }
}

/// The cases of one file, and the skips counted by reason.
pub fn extract(path: &str, src: &str, skips: &mut BTreeMap<&'static str, usize>) -> Vec<Case> {
    let mut skip = |r: &'static str| *skips.entry(r).or_default() += 1;
    let m = meta(src);
    let toks = match lex(src) {
        Ok((t, ambiguous)) => {
            for _ in 0..ambiguous {
                skip("a `/` after `)` lexed as division, where a regex literal could start");
            }
            t
        }
        Err(_) if m.negative => {
            skip("negative test the lexer cannot read (an error of the JavaScript source)");
            return Vec::new();
        }
        Err(_) => {
            skip("file the lexer cannot read");
            return Vec::new();
        }
    };
    let add_u = u_invariant(path);
    let mut cases = Vec::new();
    let mut add = |pattern: &str, flags: &str, family, skip: &mut dyn FnMut(&'static str)| {
        let (flags, u_added) = if add_u && !flags.contains('u') && !flags.contains('v') {
            (format!("{flags}u"), true)
        } else {
            (flags.to_string(), false)
        };
        match options_of(&flags) {
            Ok(_) => cases.push(Case {
                path: path.to_string(),
                pattern: pattern.to_string(),
                flags,
                family,
                u_added,
            }),
            Err(r) => skip(r),
        }
    };
    if m.negative {
        if !m.parse_syntax_error {
            skip("negative test of another phase or error type");
            return Vec::new();
        }
        // The body without the harness's `$DONOTEVALUATE();`.
        let mut rest: Vec<&Tok> = Vec::new();
        let mut k = 0;
        while k < toks.len() {
            if toks[k] == Tok::Ident("$DONOTEVALUATE".into())
                && toks.get(k + 1) == Some(&Tok::Punct('('))
                && toks.get(k + 2) == Some(&Tok::Punct(')'))
            {
                k += 3;
                if toks.get(k) == Some(&Tok::Punct(';')) {
                    k += 1;
                }
                continue;
            }
            rest.push(&toks[k]);
            k += 1;
        }
        match rest.as_slice() {
            [Tok::Regex { body, flags }] | [Tok::Regex { body, flags }, Tok::Punct(';')] => {
                add(body, flags, Family::Negative, &mut skip);
            }
            _ => skip("negative test whose body is not one regex literal"),
        }
        return cases;
    }

    // `assert.throws(T, ...)` regions: (first token, end token, T).
    let mut regions: Vec<(usize, usize, String)> = Vec::new();
    for k in 0..toks.len() {
        if toks[k] == Tok::Ident("assert".into())
            && toks.get(k + 1) == Some(&Tok::Punct('.'))
            && toks.get(k + 2) == Some(&Tok::Ident("throws".into()))
            && toks.get(k + 3) == Some(&Tok::Punct('('))
        {
            let (Some(Tok::Ident(t)), Some(Tok::Punct(','))) = (toks.get(k + 4), toks.get(k + 5))
            else {
                continue;
            };
            let mut depth = 0usize;
            let mut end = toks.len();
            for (j, tok) in toks.iter().enumerate().skip(k + 3) {
                match tok {
                    Tok::Punct('(') => depth += 1,
                    Tok::Punct(')') => {
                        depth -= 1;
                        if depth == 0 {
                            end = j;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            regions.push((k + 6, end, t.clone()));
        }
    }
    let region_of = |k: usize| {
        regions
            .iter()
            .filter(|r| r.0 <= k && k < r.1)
            .min_by_key(|r| r.1 - r.0)
    };
    // Calls: `RegExp(` and `.compile(`, at the index of their `(`.
    let calls: Vec<usize> = (0..toks.len())
        .filter(|&k| {
            toks.get(k + 1) == Some(&Tok::Punct('('))
                && (toks[k] == Tok::Ident("RegExp".into())
                    || (toks[k] == Tok::Ident("compile".into())
                        && k > 0
                        && toks[k - 1] == Tok::Punct('.')))
        })
        .map(|k| k + 1)
        .collect();
    for (k, tok) in toks.iter().enumerate() {
        if let Tok::Regex { body, flags } = tok {
            add(body, flags, Family::Positive, &mut skip);
        }
        if !calls.contains(&k) {
            continue;
        }
        let args = (
            toks.get(k + 1),
            toks.get(k + 2),
            toks.get(k + 3),
            toks.get(k + 4),
        );
        let (pattern, flags) = match args {
            (
                Some(Tok::Str(p)),
                Some(Tok::Punct(',')),
                Some(Tok::Str(f)),
                Some(Tok::Punct(')')),
            ) => (p.clone(), f.clone()),
            // One argument: no flags, which only `U_INVARIANT` files decide
            // (with `u` added).
            (Some(Tok::Str(p)), Some(Tok::Punct(')')), _, _) if add_u => {
                (p.clone(), Some(String::new()))
            }
            (Some(Tok::Str(_)), Some(Tok::Punct(')')), _, _) => {
                skip("not u mode");
                continue;
            }
            _ => {
                skip("RegExp call whose arguments are not two string literals");
                continue;
            }
        };
        let family = match region_of(k) {
            None => Family::Positive,
            Some((s, e, t)) if t == "SyntaxError" => {
                if calls.iter().filter(|&&c| *s <= c && c < *e).count() != 1 {
                    skip("assert.throws(SyntaxError) around more than one RegExp call");
                    continue;
                }
                Family::Throws
            }
            Some(_) => {
                skip("RegExp call inside assert.throws of another error type");
                continue;
            }
        };
        let (Some(pattern), Some(flags)) = (pattern, flags) else {
            skip("string literal with a lone surrogate or a legacy octal escape");
            continue;
        };
        add(&pattern, &flags, family, &mut skip);
    }
    cases
}

/// A pattern as written in `skips.txt`: control characters and the line
/// and paragraph separators escaped as `\u{...}`, so that each entry is one
/// line.
pub fn escape(p: &str) -> String {
    let mut s = String::new();
    for c in p.chars() {
        if c.is_control() || c == '\u{2028}' || c == '\u{2029}' {
            s.push_str(&format!("\\u{{{:X}}}", u32::from(c)));
        } else {
            s.push(c);
        }
    }
    s
}
