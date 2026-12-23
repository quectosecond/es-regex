//! A small JSON reader and a string encoder of the tests' own (no
//! dependencies): the JSON-Schema-Test-Suite's files and the lines that
//! `tools/node_oracle.mjs` reads and writes.

#[allow(unused_imports)]
use std::prelude::rust_2021::*;

/// A JSON value; numbers are not kept (nothing here reads one).
#[derive(Debug)]
pub enum Json {
    Null,
    Bool(bool),
    Num,
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    /// The member `k` of an object.
    pub fn get(&self, k: &str) -> Option<&Json> {
        match self {
            Json::Obj(m) => m.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }
}

/// Parses one JSON text, panicking on malformed input (the inputs are the
/// suite's files and the oracle's output).
pub fn parse(text: &[u8]) -> Json {
    let mut r = Reader { b: text, i: 0 };
    let v = r.value();
    r.ws();
    assert_eq!(r.i, text.len(), "trailing text after a JSON value");
    v
}

struct Reader<'a> {
    b: &'a [u8],
    i: usize,
}

impl Reader<'_> {
    fn ws(&mut self) {
        while self.b.get(self.i).is_some_and(|c| c.is_ascii_whitespace()) {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> bool {
        self.ws();
        if self.b.get(self.i) == Some(&c) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn hex4(&mut self) -> u32 {
        let s = std::str::from_utf8(&self.b[self.i..self.i + 4]).unwrap();
        self.i += 4;
        u32::from_str_radix(s, 16).unwrap()
    }

    fn string(&mut self) -> String {
        assert!(self.eat(b'"'));
        let mut out = Vec::new();
        loop {
            let c = self.b[self.i];
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let e = self.b[self.i];
                    self.i += 1;
                    let ch = match e {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'u' => {
                            let mut v = self.hex4();
                            if (0xD800..0xDC00).contains(&v) && self.b[self.i..].starts_with(b"\\u")
                            {
                                let save = self.i;
                                self.i += 2;
                                let t = self.hex4();
                                if (0xDC00..0xE000).contains(&t) {
                                    v = 0x10000 + ((v - 0xD800) << 10) + (t - 0xDC00);
                                } else {
                                    self.i = save;
                                }
                            }
                            // A lone surrogate, which no Rust string holds.
                            char::from_u32(v).unwrap_or('\u{FFFD}')
                        }
                        other => char::from(other),
                    };
                    let mut buf = [0; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                _ => out.push(c),
            }
        }
        String::from_utf8(out).unwrap()
    }

    /// A value; nesting is the inputs', a few levels deep.
    fn value(&mut self) -> Json {
        self.ws();
        match self.b[self.i] {
            b'{' => {
                self.i += 1;
                let mut v = Vec::new();
                if !self.eat(b'}') {
                    loop {
                        self.ws();
                        let k = self.string();
                        assert!(self.eat(b':'));
                        v.push((k, self.value()));
                        if self.eat(b'}') {
                            break;
                        }
                        assert!(self.eat(b','));
                    }
                }
                Json::Obj(v)
            }
            b'[' => {
                self.i += 1;
                let mut v = Vec::new();
                if !self.eat(b']') {
                    loop {
                        v.push(self.value());
                        if self.eat(b']') {
                            break;
                        }
                        assert!(self.eat(b','));
                    }
                }
                Json::Arr(v)
            }
            b'"' => Json::Str(self.string()),
            b't' | b'f' | b'n' => {
                let lit: &[u8] = match self.b[self.i] {
                    b't' => b"true",
                    b'f' => b"false",
                    _ => b"null",
                };
                assert!(self.b[self.i..].starts_with(lit));
                self.i += lit.len();
                if lit == b"null" {
                    Json::Null
                } else {
                    Json::Bool(lit == b"true")
                }
            }
            _ => {
                while self
                    .b
                    .get(self.i)
                    .is_some_and(|c| c.is_ascii_digit() || b"+-.eE".contains(c))
                {
                    self.i += 1;
                }
                Json::Num
            }
        }
    }
}

/// `s` as a JSON string literal in ASCII: `"` and `\` escaped, and every
/// character outside printable ASCII written `\uXXXX` (a surrogate pair for
/// one outside the BMP), so that a line holds no line terminator of any
/// kind.
pub fn string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            ' '..='~' => out.push(c),
            _ => {
                let mut units = [0u16; 2];
                for u in c.encode_utf16(&mut units) {
                    out.push_str(&std::format!("\\u{u:04x}"));
                }
            }
        }
    }
    out.push('"');
    out
}
