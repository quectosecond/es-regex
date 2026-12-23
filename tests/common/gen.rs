//! Random patterns and subjects for the differential tests, from a seeded
//! PRNG of the tests' own (no dependencies), so every run makes the same
//! cases.
//!
//! The patterns come from a small grammar over a small alphabet (`a`, `b`,
//! `1`, a space, a line feed, `é` and an astral letter, U+10400): literals
//! (some written as escapes), `.`, classes and negated classes with ranges
//! and class escapes, `\d \D \w \W \s \S`, `\b \B ^ $`, capturing, named,
//! non-capturing and modifier groups, alternation, every quantifier form
//! greedy and lazy, and, when asked for, lookarounds, backreferences
//! (numbered and named, forward ones included) and duplicate named groups.
//! A few come out invalid (a forward reference past the last group, two
//! groups of one name that might both participate); the callers count and
//! skip what the parser refuses. The subjects are short strings over the
//! same alphabet.
//!
//! With [`Features::unicode`], the patterns also hold property escapes
//! (`\p{...}`, `\P{...}`, in classes too, from [`PROPERTIES`]), the `i`
//! flag and the modifiers `(?i:` and `(?-i:`, over [`UNICODE_ALPHABET`],
//! whose code points fold in the ways that matter (U+212A, U+017F, `ß`,
//! U+2126, a case pair outside the BMP); without it, not one random number
//! more is drawn, so the earlier suites keep their cases.
//!
//! [`shaped`] makes patterns of L0's literal shapes and near misses
//! (`src/analysis.rs`): anchored or not literals, fixed runs of sets, one
//! set repeated, alternations of literals, gaps `a.*b`, and the same with
//! one thing more (an assertion, a second repetition), for subjects over
//! [`SHAPE_ALPHABET`], which holds every line terminator.

use std::format;
#[allow(unused_imports)]
use std::prelude::rust_2021::*;

/// SplitMix64 (Steele, Lea and Flood, 2014).
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number in `0..n` (`n` > 0).
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    /// True once in `n` times.
    pub fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    pub fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

/// The subjects' alphabet: two letters, a digit, a space, a line
/// terminator, a letter outside ASCII (no word character for ECMAScript)
/// and one outside the BMP.
pub const ALPHABET: &[char] = &['a', 'b', '1', ' ', '\n', '\u{E9}', '\u{10400}'];

/// The alphabet of patterns and subjects with [`Features::unicode`]: the
/// first two favoured as in [`ALPHABET`], then code points whose simple
/// case folding matters (`k`, `K` and U+212A KELVIN SIGN; `s`, `S` and
/// U+017F LONG S, which fold into the ASCII word characters; `ß` and
/// U+1E9E; `Ω`, `ω` and U+2126 OHM SIGN; `É` and `é`; Deseret U+10400 and
/// U+10428, a case pair outside the BMP), and code points of a few
/// properties (an Arabic-Indic digit, a CJK ideograph, an emoji, a
/// combining mark, a no-break space).
pub const UNICODE_ALPHABET: &[char] = &[
    'a',
    'K',
    '1',
    ' ',
    '\n',
    'k',
    '\u{212A}',
    's',
    'S',
    '\u{17F}',
    '\u{DF}',
    '\u{1E9E}',
    '\u{3A9}',
    '\u{3C9}',
    '\u{2126}',
    '\u{C9}',
    '\u{E9}',
    '\u{10400}',
    '\u{10428}',
    '\u{663}',
    '\u{65E5}',
    '\u{1F600}',
    '\u{301}',
    '\u{A0}',
    'b',
    '_',
];

/// Property escapes the generator writes with [`Features::unicode`]: every
/// kind of name (General_Category leaves, groups and aliases, Script and
/// Script_Extensions, binary properties and aliases).
const PROPERTIES: &[&str] = &[
    "L",
    "Lu",
    "Ll",
    "Lt",
    "LC",
    "Letter",
    "Uppercase_Letter",
    "gc=Nd",
    "General_Category=N",
    "digit",
    "M",
    "Mn",
    "P",
    "S",
    "Zs",
    "Cn",
    "Script=Latin",
    "sc=Grek",
    "sc=Zyyy",
    "scx=Latn",
    "scx=Arab",
    "Script_Extensions=Greek",
    "sc=Dsrt",
    "sc=Han",
    "ASCII",
    "Any",
    "Assigned",
    "Alpha",
    "White_Space",
    "Uppercase",
    "Lower",
    "Cased",
    "CWCF",
    "Changes_When_Casemapped",
    "Emoji",
    "EPres",
    "IDS",
    "ID_Continue",
    "Dash",
    "Hex",
    "Ideo",
];

/// The features a pattern may use beyond the regular ones.
#[derive(Clone, Copy, Debug)]
pub struct Features {
    pub lookaround: bool,
    pub backreference: bool,
    /// Property escapes, the `i` flag and modifiers `(?i:` and `(?-i:`,
    /// over [`UNICODE_ALPHABET`]. Without it, the generator makes exactly
    /// the patterns it made before it had this (no random number is drawn
    /// for it), so the earlier suites' cases stay as they were.
    pub unicode: bool,
}

/// A generated pattern and the flags it runs with.
#[derive(Clone, Debug)]
pub struct Pattern {
    pub source: String,
    pub multiline: bool,
    pub dot_all: bool,
    pub ignore_case: bool,
}

impl Pattern {
    /// The flags as JavaScript writes them, beside `u`.
    pub fn flags(&self) -> String {
        let mut f = String::new();
        if self.ignore_case {
            f.push('i');
        }
        if self.multiline {
            f.push('m');
        }
        if self.dot_all {
            f.push('s');
        }
        f
    }
}

struct Gen<'r> {
    rng: &'r mut Rng,
    f: Features,
    /// Capturing groups opened so far.
    groups: u32,
    /// Names given so far.
    names: Vec<String>,
    /// Terms still to make; the pattern stays small.
    budget: u32,
    out: String,
    /// The literals' alphabet.
    alphabet: &'static [char],
}

/// A random pattern of at most about a dozen terms.
pub fn pattern(rng: &mut Rng, f: Features) -> Pattern {
    let multiline = rng.one_in(4);
    let dot_all = rng.one_in(4);
    let budget = 3 + rng.below(10) as u32;
    let ignore_case = f.unicode && rng.one_in(3);
    let mut g = Gen {
        rng,
        f,
        groups: 0,
        names: Vec::new(),
        budget,
        out: String::new(),
        alphabet: if f.unicode {
            UNICODE_ALPHABET
        } else {
            ALPHABET
        },
    };
    g.disjunction(3);
    Pattern {
        source: g.out,
        multiline,
        dot_all,
        ignore_case,
    }
}

/// A random string of up to `max_len` characters of `alphabet`, `a` and
/// `b` (the first two) more often than the rest.
pub fn subject_from(rng: &mut Rng, alphabet: &[char], max_len: usize) -> String {
    let n = rng.below(max_len + 1);
    (0..n)
        .map(|_| {
            if alphabet.len() > 2 && rng.one_in(2) {
                alphabet[rng.below(2)]
            } else {
                *rng.pick(alphabet)
            }
        })
        .collect()
}

/// A random subject over [`ALPHABET`].
pub fn subject(rng: &mut Rng, max_len: usize) -> String {
    subject_from(rng, ALPHABET, max_len)
}

/// The subjects' alphabet for [`shaped`] patterns: [`ALPHABET`] with the
/// other line terminators (CR, LS, PS).
pub const SHAPE_ALPHABET: &[char] = &[
    'a',
    'b',
    '1',
    ' ',
    '\n',
    '\u{E9}',
    '\u{10400}',
    '\r',
    '\u{2028}',
    '\u{2029}',
];

/// A random pattern of one of L0's shapes, or a near miss.
pub fn shaped(rng: &mut Rng) -> Pattern {
    let multiline = rng.one_in(8);
    let dot_all = rng.one_in(4);
    let mut g = Gen {
        rng,
        f: Features {
            lookaround: false,
            backreference: false,
            unicode: false,
        },
        groups: 0,
        names: Vec::new(),
        budget: 0,
        out: String::new(),
        alphabet: ALPHABET,
    };
    if g.rng.one_in(2) {
        g.out.push('^');
    }
    let kind = g.rng.below(6);
    match kind {
        // A literal.
        0 => {
            for _ in 0..g.rng.below(5) {
                g.literal();
            }
        }
        // A fixed run of single code points.
        1 => {
            for _ in 0..1 + g.rng.below(4) {
                g.single();
                if g.rng.one_in(3) {
                    let n = g.rng.below(4);
                    g.out.push_str(&format!("{{{n}}}"));
                }
            }
        }
        // One set repeated.
        2 => {
            g.single();
            g.quantifier();
        }
        // An alternation of literals.
        3 => {
            g.out.push_str(if g.rng.one_in(2) { "(?:" } else { "(" });
            for i in 0..2 + g.rng.below(3) {
                if i > 0 {
                    g.out.push('|');
                }
                for _ in 0..g.rng.below(4) {
                    g.literal();
                }
            }
            g.out.push(')');
        }
        // A gap.
        _ => {
            for _ in 0..1 + g.rng.below(2) {
                g.literal();
            }
            g.out
                .push_str(g.rng.pick(&[".*", "[^]*", "(?:.)*", ".+", "[^a]*"]));
            for _ in 0..1 + g.rng.below(2) {
                g.literal();
            }
        }
    }
    // A near miss now and then: one thing more.
    if g.rng.one_in(6) {
        let extra = *g
            .rng
            .pick(&["\\b", "\\B", "a*", "^", "$", ".?", "(?:a|bc)"]);
        g.out.push_str(extra);
    }
    if g.rng.one_in(2) {
        g.out.push('$');
    }
    Pattern {
        source: g.out,
        multiline,
        dot_all,
        ignore_case: false,
    }
}

impl Gen<'_> {
    fn disjunction(&mut self, depth: u32) {
        let n = if self.rng.one_in(4) {
            2 + self.rng.below(2)
        } else {
            1
        };
        // Sometimes one name in every alternative: duplicate named groups.
        let dup = (n > 1 && depth > 0 && self.rng.one_in(5)).then(|| {
            let name = format!("d{}", self.names.len());
            self.names.push(name.clone());
            name
        });
        for i in 0..n {
            if i > 0 {
                self.out.push('|');
            }
            if let Some(name) = &dup {
                self.groups += 1;
                self.out.push_str(&format!("(?<{name}>"));
                self.alternative(depth - 1);
                self.out.push(')');
            }
            self.alternative(depth);
        }
    }

    fn alternative(&mut self, depth: u32) {
        let k = match self.rng.below(10) {
            0 => 0,
            1..=3 => 1,
            4..=6 => 2,
            _ => 3,
        };
        for _ in 0..k {
            if self.budget == 0 {
                return;
            }
            self.budget -= 1;
            self.term(depth);
        }
    }

    fn term(&mut self, depth: u32) {
        let r = self.rng.below(100);
        if r < 12 {
            let a = *self.rng.pick(&["^", "$", "\\b", "\\B"]);
            self.out.push_str(a);
        } else if r < 22 && self.f.lookaround && depth > 0 {
            let open = *self.rng.pick(&["(?=", "(?!", "(?<=", "(?<!"]);
            self.out.push_str(open);
            self.disjunction(depth - 1);
            self.out.push(')');
        } else {
            self.atom(depth);
            if self.rng.below(100) < 35 {
                self.quantifier();
            }
        }
    }

    fn quantifier(&mut self) {
        let n = self.rng.below(4);
        let m = n + self.rng.below(3);
        let q = match self.rng.below(6) {
            0 => "*".to_string(),
            1 => "+".to_string(),
            2 => "?".to_string(),
            3 => format!("{{{n}}}"),
            4 => format!("{{{n},}}"),
            _ => format!("{{{n},{m}}}"),
        };
        self.out.push_str(&q);
        if self.rng.below(10) < 3 {
            self.out.push('?');
        }
    }

    /// One character of the alphabet as a pattern writes it, outside a
    /// class or in one.
    fn literal(&mut self) {
        let c = *self.rng.pick(self.alphabet);
        let s = match c {
            '\n' => "\\n".to_string(),
            '\u{E9}' => match self.rng.below(3) {
                0 => "\u{E9}".to_string(),
                1 => concat!("\\", "u00E9").to_string(),
                _ => "\\xE9".to_string(),
            },
            '\u{10400}' => match self.rng.below(3) {
                0 => "\u{10400}".to_string(),
                1 => concat!("\\", "u{10400}").to_string(),
                // The surrogate pair escape, one code point under `u`.
                _ => concat!("\\", "uD801", "\\", "uDC00").to_string(),
            },
            ' ' if self.rng.one_in(2) => "\\x20".to_string(),
            // In [`UNICODE_ALPHABET`] only: sometimes escaped.
            '\u{212A}' if self.rng.one_in(2) => concat!("\\", "u212A").to_string(),
            '\u{17F}' if self.rng.one_in(2) => concat!("\\", "u{17F}").to_string(),
            '\u{1E9E}' if self.rng.one_in(2) => concat!("\\", "u{1E9E}").to_string(),
            c => c.to_string(),
        };
        self.out.push_str(&s);
    }

    /// One code point of a set: a literal, `.`, a class, a class escape,
    /// or an alternation of literals of one code point each.
    fn single(&mut self) {
        match self.rng.below(10) {
            0..=3 => self.literal(),
            4 => self.out.push('.'),
            5..=6 => self.class(),
            7 => {
                let e = *self.rng.pick(&["\\d", "\\D", "\\w", "\\W", "\\s", "\\S"]);
                self.out.push_str(e);
            }
            8 => self.out.push_str("[^]"),
            _ => {
                self.out.push_str("(?:");
                self.literal();
                self.out.push('|');
                self.literal();
                self.out.push(')');
            }
        }
    }

    fn atom(&mut self, depth: u32) {
        if self.f.unicode && self.rng.one_in(6) {
            self.property();
            return;
        }
        let r = self.rng.below(100);
        if r < 35 {
            self.literal();
        } else if r < 42 {
            self.out.push('.');
        } else if r < 55 {
            self.class();
        } else if r < 63 {
            let e = *self.rng.pick(&["\\d", "\\D", "\\w", "\\W", "\\s", "\\S"]);
            self.out.push_str(e);
        } else if r < 85 && depth > 0 {
            self.group(depth);
        } else if r < 93 && self.f.backreference && (self.groups > 0 || self.rng.one_in(4)) {
            self.backreference();
        } else {
            self.literal();
        }
    }

    fn class(&mut self) {
        self.out.push('[');
        if self.rng.one_in(3) {
            self.out.push('^');
        }
        for _ in 0..self.rng.below(4) {
            match self.rng.below(10) {
                0..=4 => self.literal(),
                5..=7 => {
                    // A range, in code point order.
                    let (mut x, mut y) =
                        (*self.rng.pick(self.alphabet), *self.rng.pick(self.alphabet));
                    if x > y {
                        core::mem::swap(&mut x, &mut y);
                    }
                    let w = |c: char| match c {
                        '\n' => "\\n".to_string(),
                        c => c.to_string(),
                    };
                    self.out.push_str(&format!("{}-{}", w(x), w(y)));
                }
                _ if self.f.unicode && self.rng.one_in(2) => self.property(),
                _ => {
                    let e = *self.rng.pick(&["\\d", "\\D", "\\w", "\\W", "\\s", "\\S"]);
                    self.out.push_str(e);
                }
            }
        }
        self.out.push(']');
    }

    fn group(&mut self, depth: u32) {
        let open = match self.rng.below(20) {
            0..=7 => {
                self.groups += 1;
                "(".to_string()
            }
            8..=12 => "(?:".to_string(),
            13..=15 => {
                self.groups += 1;
                let name = format!("g{}", self.names.len());
                self.names.push(name.clone());
                format!("(?<{name}>")
            }
            _ if self.f.unicode => self
                .rng
                .pick(&["(?i:", "(?-i:", "(?i-m:", "(?is:", "(?m:", "(?-s:"])
                .to_string(),
            _ => self
                .rng
                .pick(&["(?m:", "(?s:", "(?-m:", "(?-s:", "(?ms:", "(?m-s:"])
                .to_string(),
        };
        self.out.push_str(&open);
        self.disjunction(depth - 1);
        self.out.push(')');
    }

    /// A property escape, `\p{...}` or `\P{...}`.
    fn property(&mut self) {
        let p = *self.rng.pick(PROPERTIES);
        let pe = if self.rng.one_in(4) { 'P' } else { 'p' };
        self.out.push_str(&format!("\\{pe}{{{p}}}"));
    }

    fn backreference(&mut self) {
        if !self.names.is_empty() && self.rng.one_in(3) {
            let name = self.rng.pick(&self.names).clone();
            self.out.push_str(&format!("\\k<{name}>"));
        } else {
            // A group before, or sometimes the next one (a forward
            // reference, invalid if no such group follows).
            let n = if self.groups == 0 || self.rng.one_in(5) {
                self.groups + 1
            } else {
                1 + self.rng.below(self.groups as usize) as u32
            };
            self.out.push_str(&format!("\\{n}"));
        }
    }
}

/// What a pattern of [`backref_class`] holds, as the generator wrote it.
#[derive(Clone, Copy, Debug, Default)]
pub struct BackrefKinds {
    /// A backreference before its group: it reads nothing.
    pub forward: bool,
    /// A backreference inside its own group: it reads nothing.
    pub inside: bool,
    /// A group in one alternative of an alternation, which a match may
    /// leave unset, read after the alternation.
    pub alternative: bool,
    /// A `\k<name>` over two groups of one name, in different
    /// alternatives.
    pub duplicate: bool,
    /// A backreference under `(?i:` whose group is not, or a group under
    /// `(?i:` read outside it (or with `(?-i:` under the `i` flag).
    pub ignore_case_split: bool,
    /// A backreference inside a quantifier.
    pub quantified: bool,
    /// A backreference inside another group that a backreference reads.
    pub nested: bool,
    /// A group under `?`, `{0,1}`, `{1}` or `{0}`.
    pub optional: bool,
    /// A lookaround somewhere in the pattern.
    pub lookaround: bool,
}

/// A pattern of [`backref_class`]: the pattern, the same with every
/// backreference replaced by `(?:)` (so that a test can tell whether a
/// backreference decides a verdict), what it holds, and, for a near miss,
/// the condition of the class it breaks.
#[derive(Clone, Debug)]
pub struct BackrefPattern {
    pub pattern: Pattern,
    pub without: String,
    pub kinds: BackrefKinds,
    /// The condition the pattern breaks, by the name of
    /// `es_regex::Backreference`'s variant, if the generator wrote a near
    /// miss: `None` means the pattern is in the class.
    pub breaks: Option<&'static str>,
}

/// The alphabet of [`backref_class`] patterns and their subjects: a few
/// letters, so that a backreference often decides; with `unicode`, also
/// the letters whose simple case folding matters (`K`, U+212A, `S`,
/// U+017F).
pub const BACKREF_ALPHABET: &[char] = &['a', 'b', 'c', '-'];
pub const BACKREF_UNICODE_ALPHABET: &[char] = &[
    'a', 'b', 'A', 'k', 'K', '\u{212A}', 's', 'S', '\u{17F}', '-',
];

/// A piece of a [`backref_class`] pattern: text, or a backreference
/// resolved once every group is known.
#[derive(Clone, Debug)]
enum Piece {
    Text(String),
    /// A numbered backreference: to a group before it (of the `before`
    /// opened so far) unless `forward`, or to group `own`.
    Number {
        before: u32,
        forward: bool,
        own: Option<u32>,
        pick: u64,
    },
    /// A backreference to a name.
    Name(String),
}

struct ClassGen<'r> {
    rng: &'r mut Rng,
    alphabet: &'static [char],
    pieces: Vec<Piece>,
    /// Capturing groups opened so far.
    groups: u32,
    /// The names given so far, with whether a second group of the name
    /// exists (a duplicate).
    names: Vec<String>,
    kinds: BackrefKinds,
    lookaround: bool,
    /// The near miss chosen for this pattern, if any, still to place.
    miss: Option<&'static str>,
    breaks: Option<&'static str>,
}

/// A random pattern of the bounded backreference class (`ARCHITECTURE.md`,
/// "Backreferences"), or one time in `near_miss` a near miss that breaks
/// exactly one of its conditions: a few items, mostly anchored at both
/// ends, each a literal or set (sometimes quantified), a group of a small
/// finite language (alternatives, `?` and `{0,2}` on its atoms, a nested
/// group, an assertion, a reference to an earlier group or to itself), a
/// group in an alternative, a group under `?`, `{0,1}`, `{1}` or `{0}`,
/// two groups of one name, a backreference
/// (numbered or named, forward now and then, under `(?i:` or in a
/// quantifier), or with `lookaround` a lookaround of plain atoms. With
/// `unicode`, over [`BACKREF_UNICODE_ALPHABET`] and one pattern in three
/// under the `i` flag.
pub fn backref_class(
    rng: &mut Rng,
    unicode: bool,
    lookaround: bool,
    near_miss: usize,
) -> BackrefPattern {
    let ignore_case = unicode && rng.one_in(3);
    let multiline = rng.one_in(8);
    let dot_all = rng.one_in(8);
    let miss = rng.one_in(near_miss).then(|| {
        *rng.pick(&[
            "GroupInQuantifier",
            "GroupInLookaround",
            "InLookaround",
            "GroupNotFinite",
        ])
    });
    let mut g = ClassGen {
        rng,
        alphabet: if unicode {
            BACKREF_UNICODE_ALPHABET
        } else {
            BACKREF_ALPHABET
        },
        pieces: Vec::new(),
        groups: 0,
        names: Vec::new(),
        kinds: BackrefKinds::default(),
        lookaround,
        miss,
        breaks: None,
    };
    let anchored = g.rng.below(6);
    if anchored < 4 {
        g.text("^");
    }
    let items = 2 + g.rng.below(5);
    for _ in 0..items {
        g.item();
    }
    // A pattern with no group gets one, and one with no backreference one
    // (the readers written before a group read it as a forward reference);
    // a near miss not placed yet, its construct.
    if g.groups == 0 {
        g.group(1);
    }
    if !g.pieces.iter().any(|p| !matches!(p, Piece::Text(_))) {
        g.reader(false);
    }
    if g.miss.is_some() {
        g.near_miss();
    }
    if anchored <= 4 {
        g.text("$");
    }
    let (source, without) = g.render();
    BackrefPattern {
        pattern: Pattern {
            source,
            multiline,
            dot_all,
            ignore_case,
        },
        without,
        kinds: g.kinds,
        breaks: g.breaks,
    }
}

impl ClassGen<'_> {
    fn text(&mut self, s: &str) {
        self.pieces.push(Piece::Text(s.to_string()));
    }

    /// One of `xs`, as text.
    fn one_of(&mut self, xs: &[&str]) {
        let s = *self.rng.pick(xs);
        self.text(s);
    }

    fn literal(&mut self) {
        let c = *self.rng.pick(self.alphabet);
        let s = match c {
            '-' => "-".to_string(),
            '\u{212A}' if self.rng.one_in(2) => concat!("\\", "u212A").to_string(),
            '\u{17F}' if self.rng.one_in(2) => concat!("\\", "u{17F}").to_string(),
            c => c.to_string(),
        };
        self.text(&s);
    }

    /// One code point: a literal or any set.
    fn atom(&mut self) {
        self.atom_of(false);
    }

    /// One code point: a literal, or a set; if `small`, of at most three
    /// code points (four under `i`), as a group's body needs, else `.`, a
    /// negated class or `\w` now and then.
    fn atom_of(&mut self, small: bool) {
        match self.rng.below(8) {
            0..=4 => self.literal(),
            5 => {
                let a = *self.rng.pick(self.alphabet);
                let b = *self.rng.pick(self.alphabet);
                let n = if !small && self.rng.one_in(4) {
                    "^"
                } else {
                    ""
                };
                let esc = |c: char| match c {
                    '-' => "\\-".to_string(),
                    c => c.to_string(),
                };
                self.text(&format!("[{n}{}{}]", esc(a), esc(b)));
            }
            6 => self.one_of(&["[ab]", "[a-c]"]),
            _ if small => self.literal(),
            _ => self.one_of(&[".", "\\w"]),
        }
    }

    /// A finite body for a group: one to three alternatives of zero to
    /// three terms each.
    fn finite_body(&mut self, depth: u32, own: u32) {
        let alts = if self.rng.one_in(3) { 2 } else { 1 };
        for i in 0..alts {
            if i > 0 {
                self.text("|");
            }
            for _ in 0..self.rng.below(3) + usize::from(i == 0) {
                match self.rng.below(12) {
                    0 if depth > 0 => {
                        self.kinds.nested = true;
                        self.group(depth - 1);
                    }
                    1 => self.one_of(&["\\b", "\\B", "^", "$"]),
                    2 if self.groups > 1 => {
                        // A reference to an earlier group, or to this one.
                        if self.rng.one_in(3) {
                            self.kinds.inside = true;
                            self.pieces.push(Piece::Number {
                                before: self.groups,
                                forward: false,
                                own: Some(own),
                                pick: self.rng.next_u64(),
                            });
                        } else {
                            self.kinds.nested = true;
                            self.reader_before(own - 1);
                        }
                    }
                    3 if self.lookaround => self.lookaround(),
                    4 => {
                        self.atom_of(true);
                        self.one_of(&["?", "{0,2}", "{2}", "??"]);
                    }
                    _ => self.atom_of(true),
                }
            }
        }
    }

    /// A capturing group, numbered or named, over a finite body; now and
    /// then under `(?i:` or `(?-i:`.
    fn group(&mut self, depth: u32) {
        let modifier = self.rng.one_in(6);
        if modifier {
            self.kinds.ignore_case_split = true;
            self.one_of(&["(?i:", "(?-i:"]);
        }
        self.groups += 1;
        let own = self.groups;
        if self.rng.one_in(3) {
            let name = format!("g{}", self.names.len());
            self.names.push(name.clone());
            self.text(&format!("(?<{name}>"));
        } else {
            self.text("(");
        }
        self.finite_body(depth, own);
        self.text(")");
        if modifier {
            self.text(")");
        }
    }

    /// A backreference to a group before it (of the first `before`), or
    /// a forward one now and then.
    fn reader_before(&mut self, before: u32) {
        let forward = self.rng.one_in(6);
        if forward {
            self.kinds.forward = true;
        }
        self.pieces.push(Piece::Number {
            before,
            forward,
            own: None,
            pick: self.rng.next_u64(),
        });
    }

    /// A backreference, numbered or named, under `(?i:` now and then; in
    /// a quantifier if `quantified`.
    fn reader(&mut self, quantified: bool) {
        let modifier = self.rng.one_in(5);
        if modifier {
            self.kinds.ignore_case_split = true;
            self.one_of(&["(?i:", "(?-i:"]);
        }
        if !self.names.is_empty() && self.rng.one_in(3) {
            let n = self.rng.pick(&self.names).clone();
            self.pieces.push(Piece::Name(n));
        } else {
            self.reader_before(self.groups);
        }
        if modifier {
            self.text(")");
        }
        if quantified {
            self.kinds.quantified = true;
            self.one_of(&["*", "+", "?", "{2}", "{0,2}"]);
        }
    }

    /// A lookaround of one to three plain atoms.
    fn lookaround(&mut self) {
        self.kinds.lookaround = true;
        self.one_of(&["(?=", "(?!", "(?<=", "(?<!"]);
        for _ in 0..1 + self.rng.below(2) {
            self.atom();
        }
        self.text(")");
    }

    fn item(&mut self) {
        match self.rng.below(18) {
            0..=2 => {
                self.atom();
                if self.rng.one_in(3) {
                    self.one_of(&["*", "+", "?", "{1,2}"]);
                }
            }
            3..=6 => self.group(1),
            7 => {
                // A group in an alternative, maybe left unset.
                self.kinds.alternative = true;
                self.text("(?:");
                self.group(0);
                self.text("|");
                if self.rng.one_in(2) {
                    self.atom();
                }
                self.text(")");
            }
            8 => {
                // Two groups of one name, in different alternatives.
                self.kinds.duplicate = true;
                let name = format!("d{}", self.names.len());
                self.names.push(name.clone());
                self.text("(?:");
                for i in 0..2 {
                    if i > 0 {
                        self.text("|");
                    }
                    self.groups += 1;
                    let own = self.groups;
                    self.text(&format!("(?<{name}>"));
                    self.finite_body(0, own);
                    self.text(")");
                }
                if self.rng.one_in(3) {
                    self.text("|");
                    self.atom();
                }
                self.text(")");
                if self.rng.one_in(2) {
                    self.pieces.push(Piece::Name(name));
                }
            }
            9..=12 => self.reader(false),
            13 => {
                // A backreference in a quantifier, with a literal.
                self.text("(?:");
                self.literal();
                self.reader(false);
                self.text(")");
                self.kinds.quantified = true;
                self.one_of(&["*", "+", "?", "{2}", "{0,2}"]);
            }
            14 if self.lookaround => self.lookaround(),
            16..=17 => {
                // A group under `?`, `{0,1}`, `{1}` or `{0}`.
                self.kinds.optional = true;
                self.group(1);
                self.one_of(&["?", "{0,1}", "{1}", "{0}", "??"]);
            }
            _ => self.reader(true),
        }
        if self.miss.is_some() && self.rng.one_in(3) {
            self.near_miss();
        }
    }

    /// The near miss chosen: one construct outside the class, with a
    /// backreference that makes it count.
    fn near_miss(&mut self) {
        let Some(what) = self.miss.take() else {
            return;
        };
        self.breaks = Some(what);
        match what {
            "GroupInQuantifier" => {
                self.groups += 1;
                let n = self.groups;
                let q = *self.rng.pick(&["*", "+", "{2}", "{0,2}", "{1,}"]);
                self.text("(?:(");
                self.atom();
                self.text(&format!(")|b){q}\\{n}"));
            }
            "GroupInLookaround" => {
                self.groups += 1;
                let n = self.groups;
                // A positive one: a group in a negative lookaround is never
                // set after it, so a backreference reads nothing (in the
                // class).
                self.one_of(&["(?=(", "(?<=("]);
                self.atom();
                if self.rng.one_in(2) {
                    self.text("|");
                    self.atom();
                    self.atom();
                }
                let dot = if self.rng.one_in(2) { "." } else { "" };
                self.text(&format!(")){dot}\\{n}"));
            }
            "InLookaround" => {
                self.groups += 1;
                let n = self.groups;
                self.text("(");
                self.atom();
                self.text(")");
                self.one_of(&["(?=", "(?!", "(?<=", "(?<!"]);
                self.text(&format!("\\{n})"));
            }
            _ => {
                self.groups += 1;
                let n = self.groups;
                self.text("(");
                self.atom();
                self.one_of(&["*", "+", "{2,}"]);
                self.text(&format!(")\\{n}"));
            }
        }
    }

    /// The pattern, and the pattern with every backreference `(?:)`.
    fn render(&mut self) -> (String, String) {
        let total = self.groups;
        let (mut with, mut without) = (String::new(), String::new());
        for p in &self.pieces {
            match p {
                Piece::Text(s) => {
                    with.push_str(s);
                    without.push_str(s);
                }
                Piece::Name(n) => {
                    with.push_str(&format!("\\k<{n}>"));
                    without.push_str("(?:)");
                }
                &Piece::Number {
                    before,
                    forward,
                    own,
                    pick,
                } => {
                    let n = match own {
                        Some(n) => n,
                        None if (forward || before == 0) && total > before => {
                            before + 1 + (pick % u64::from(total - before)) as u32
                        }
                        None if before > 0 => 1 + (pick % u64::from(before)) as u32,
                        // No group at all: a literal stands in.
                        None => 0,
                    };
                    if n == 0 {
                        with.push('a');
                        without.push('a');
                    } else {
                        with.push_str(&format!("\\{n}"));
                        without.push_str("(?:)");
                    }
                }
            }
        }
        (with, without)
    }
}
