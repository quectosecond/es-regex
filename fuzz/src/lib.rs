//! What the fuzz targets share: the decoding of an input into a pattern,
//! its flags and its subjects (an ECMAScript pattern generator driven by
//! the input's bytes, or the pattern's text itself), and the checks.
//!
//! **An input** of `differential` and `bound` is read in one of two modes,
//! chosen by bit 0 of its first byte; bits 1 and 2 are the flags `m` and
//! `s`, bit 7 the flag `i`, and bits 3 to 7 are knobs each target reads
//! its own way (none reads bit 7 otherwise).
//! - **Raw** (bit 0 set): the rest is the pattern's text up to the first
//!   NUL byte (an input that is not UTF-8 there is skipped), then subjects
//!   separated by NUL bytes (read as UTF-8 with replacement). This is the
//!   form `tools/fuzz.sh seed` writes the test suites' patterns in
//!   (`src/bin/seedgen.rs`), and libFuzzer mutates their text.
//! - **Generated** (bit 0 clear): the rest drives [`Gen`], a generator of
//!   ECMAScript `u`-mode patterns of the project's own (Rust's regex
//!   generators speak another dialect; `PLAN.md`, "Testing"), each choice
//!   taken from the bytes, so that libFuzzer's mutations change the
//!   pattern's structure. When the bytes run out every choice is the first,
//!   which ends the pattern. It writes what `tests/common/gen.rs` writes and
//!   more: every escape form of a literal, control and identity escapes,
//!   ranges, every quantifier form with counts up to a limit, modifiers
//!   (`i` included), property escapes, lookarounds and
//!   backreferences when the knobs allow them (then, for `bound` always and
//!   for `differential` one input in two, of the bounded class: capturing
//!   groups in no quantifier but one of at most one iteration and in no
//!   lookaround but negative lookaheads, whose groups are never read
//!   after, their bodies of small sets and finite quantifiers, and
//!   backreferences inside lookarounds only as forward references, which
//!   read nothing), and now and then a fragment
//!   that is invalid, so that the parser's errors are compared too. Then
//!   the subjects, over an alphabet of the pattern's own characters and a
//!   fixed one with every line terminator, astral characters and the
//!   `\s` characters outside ASCII.
//!
//! Every subject is cut to a target's length in code points; the empty
//! string is always a subject.

use std::ops::Range;
use std::sync::{mpsc, Mutex, OnceLock, PoisonError};
use std::thread;

use es_regex::{Error, Options, Reference, Regex, Rungs};
use libfuzzer_sys::arbitrary::Unstructured;

/// The reference matcher's fuel per subject (Matcher calls): enough to
/// decide nearly every small case, little enough to keep a run fast. An
/// undecided case is not compared.
pub const FUEL: u64 = 50_000;

/// The stack of the thread every check runs on: the reference matcher's
/// recursion is the specification's (`src/reference.rs`), up to
/// `es_regex::REFERENCE_MAX_DEPTH` nested calls, as the crate's tests run
/// it. Reserved, not touched: only the pages a run uses are committed.
pub const STACK: usize = 256 << 20;

/// A decoded input: the pattern, its flags and its subjects.
#[derive(Clone, Debug)]
pub struct Case {
    pub pattern: String,
    pub multiline: bool,
    pub dot_all: bool,
    /// Bits 3 to 7 of the first byte.
    pub knobs: u8,
    /// Whether the generator wrote the bounded backreference class: then
    /// the engine may refuse the pattern only by a limit.
    pub class: bool,
    pub subjects: Vec<String>,
}

impl Case {
    /// The `i` flag: bit 4 of the knobs (bit 7 of the first byte), which no
    /// target reads otherwise.
    pub fn ignore_case(&self) -> bool {
        self.knobs & 0x10 != 0
    }

    pub fn options(&self) -> Options {
        let mut o = Options::new();
        o.ignore_case = self.ignore_case();
        o.multiline = self.multiline;
        o.dot_all = self.dot_all;
        o
    }

    /// The flags as JavaScript writes them, beside `u`.
    pub fn flags(&self) -> String {
        let mut f = String::from("u");
        if self.ignore_case() {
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

/// How a target generates its cases.
#[derive(Clone, Copy, Debug)]
pub struct Spec {
    /// Lookarounds may be generated when every bit of this mask is set in
    /// the knobs (0: never).
    pub lookaround: u8,
    /// Backreferences may be generated when every bit of this mask is set
    /// in the knobs (0: never).
    pub backreference: u8,
    /// With backreferences, write patterns of the bounded class
    /// (`ARCHITECTURE.md`, "Backreferences") always, rather than for every
    /// other input (by a choice taken from its bytes): capturing groups
    /// in no quantifier and no lookaround, of finite languages over small
    /// sets, and backreferences in no lookaround.
    pub class_only: bool,
    /// The largest count in `{n}`, `{n,}` and `{n,m}`.
    pub max_count: usize,
    /// The most terms a pattern holds.
    pub terms: u32,
    /// The longest subject, in code points.
    pub subject_len: usize,
    /// The most subjects besides the empty one.
    pub subjects: usize,
    /// Subjects as a chunk repeated (adversarial for the step bound)
    /// rather than characters drawn one by one.
    pub repeated: bool,
}

/// The subjects' fixed alphabet: two letters first (drawn most often), an
/// upper-case letter, digits, `_` and `-`, a space, every line terminator,
/// a tab, `.`, NUL, `\s` characters outside ASCII (NBSP, ZWNBSP), a letter
/// outside ASCII, the Kelvin sign (which case-folds to `k` under `i`), the
/// last BMP code point, and two outside the BMP.
pub const ALPHABET: &[char] = &[
    'a',
    'b',
    'A',
    '1',
    '0',
    '_',
    '-',
    ' ',
    '\n',
    '\r',
    '\u{2028}',
    '\u{2029}',
    '\t',
    '.',
    '\u{0}',
    '\u{A0}',
    '\u{FEFF}',
    '\u{E9}',
    '\u{212A}',
    '\u{FFFF}',
    '\u{10400}',
    '\u{1F600}',
];

/// Pattern text that is invalid, or valid only in odd ways, written now
/// and then so that the parser's errors are compared too.
const FRAGMENTS: &[&str] = &[
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    "{1",
    "{2,1}",
    "\\",
    "\\c",
    "\\c1",
    "\\cj",
    "\\u{110000}",
    "\\u{",
    "\\u12",
    "\\x",
    "\\x4",
    "\\k",
    "\\k<zz>",
    "(?<",
    "(?<1a>x)",
    "(?<a\u{E9}>x)",
    "(?",
    "(?-:x)",
    "(?mm:x)",
    "(?m-m:x)",
    "(?x:x)",
    "*",
    "+?",
    "a**",
    "\\8",
    "\\01",
    "\\-",
    "\\a",
    "[z-a]",
    "[\\d-z]",
    "[a-\\w]",
    "\\p{L}",
    "\\P{Lu}",
    "[\\p{Nd}]",
    "|",
    "(?=a)*",
    "(?<=a)+",
    "^*",
    "\\b+",
    "[\\b]",
    "[\\B]",
    "(?:)",
    "()",
    "[]",
    "[^]",
    "$^",
    "\\/",
    "/",
    "\\0",
];

/// A source of choices: the input's bytes. When they run out every choice
/// is the first.
struct Choices<'a> {
    u: Unstructured<'a>,
}

impl Choices<'_> {
    /// A number in `0..n` (`n` > 0).
    fn below(&mut self, n: usize) -> usize {
        if n <= 1 {
            return 0;
        }
        self.u.choose_index(n).unwrap_or(0)
    }

    /// True once in `n` times (never when the bytes have run out).
    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == n - 1
    }
}

/// The generator's state for one pattern.
struct Gen<'a, 'c> {
    c: &'c mut Choices<'a>,
    lookaround: bool,
    backreference: bool,
    max_count: usize,
    /// Capturing groups opened so far.
    groups: u32,
    /// Group names given so far.
    names: Vec<String>,
    /// Terms still to make.
    budget: u32,
    out: String,
    /// Write the bounded backreference class: then `quantified` counts the
    /// quantified groups open (no capturing group goes in one), `looking`
    /// the lookarounds open (a backreference in one is a forward
    /// reference, which reads nothing), `sealing` those but negative
    /// lookaheads (no capturing group goes in them: one in a negative
    /// lookahead is never read after it), and `capturing` the capturing
    /// groups open (their bodies take small sets and finite quantifiers
    /// only).
    class: bool,
    quantified: u32,
    looking: u32,
    sealing: u32,
    capturing: u32,
}

/// Decodes `data` for a target of `spec` (the module's comment says how).
/// `None` for an empty input, or a raw one whose pattern is not UTF-8.
#[must_use]
pub fn decode(data: &[u8], spec: Spec) -> Option<Case> {
    let (&head, rest) = data.split_first()?;
    let multiline = head & 2 != 0;
    let dot_all = head & 4 != 0;
    let knobs = head >> 3;
    let mut subjects = vec![String::new()];
    let (pattern, class) = if head & 1 != 0 {
        let mut parts = rest.split(|&b| b == 0);
        let pattern = std::str::from_utf8(parts.next().unwrap_or(&[])).ok()?;
        for s in parts.take(spec.subjects) {
            let s = String::from_utf8_lossy(s);
            subjects.push(s.chars().take(spec.subject_len).collect());
        }
        (pattern.to_owned(), false)
    } else {
        let mut c = Choices {
            u: Unstructured::new(rest),
        };
        let backreference =
            spec.backreference != 0 && knobs & spec.backreference == spec.backreference;
        // With backreferences, the class (always, or one input in two).
        let class = backreference && (spec.class_only || c.below(2) == 1);
        let mut g = Gen {
            c: &mut c,
            lookaround: spec.lookaround != 0 && knobs & spec.lookaround == spec.lookaround,
            backreference,
            max_count: spec.max_count,
            groups: 0,
            names: Vec::new(),
            budget: spec.terms,
            out: String::new(),
            class,
            quantified: 0,
            looking: 0,
            sealing: 0,
            capturing: 0,
        };
        g.disjunction(3);
        let pattern = g.out;
        // The subjects favour the pattern's own characters.
        let mut pool: Vec<char> = Vec::new();
        for ch in pattern.chars() {
            if !"\\^$.*+?()[]{}|/-,=:!<>".contains(ch) && !pool.contains(&ch) {
                pool.push(ch);
            }
        }
        pool.truncate(8);
        pool.extend_from_slice(ALPHABET);
        let count = 1 + c.below(spec.subjects);
        for _ in 0..count {
            let s = if spec.repeated {
                repeated(&mut c, &pool, spec.subject_len)
            } else {
                drawn(&mut c, &pool, spec.subject_len)
            };
            subjects.push(s);
        }
        (pattern, class)
    };
    Some(Case {
        pattern,
        multiline,
        dot_all,
        knobs,
        class,
        subjects,
    })
}

/// A character of `pool`: one of its first two half of the time.
fn pick(c: &mut Choices<'_>, pool: &[char]) -> char {
    let i = if c.below(2) == 0 {
        c.below(pool.len().min(2))
    } else {
        c.below(pool.len())
    };
    pool[i]
}

/// A subject of up to `max` characters drawn one by one.
fn drawn(c: &mut Choices<'_>, pool: &[char], max: usize) -> String {
    let n = c.below(max + 1);
    (0..n).map(|_| pick(c, pool)).collect()
}

/// A subject of a chunk repeated between a short prefix and suffix, up to
/// `max` characters: the shape that makes an NFA simulation's threads
/// pile up.
fn repeated(c: &mut Choices<'_>, pool: &[char], max: usize) -> String {
    let prefix: String = (0..c.below(4)).map(|_| pick(c, pool)).collect();
    let chunk: String = (0..1 + c.below(4)).map(|_| pick(c, pool)).collect();
    let reps = c.below(max / chunk.chars().count().max(1) + 1);
    let suffix: String = (0..c.below(4)).map(|_| pick(c, pool)).collect();
    let mut s = prefix;
    for _ in 0..reps {
        s.push_str(&chunk);
    }
    s.push_str(&suffix);
    s.chars().take(max).collect()
}

/// The characters with a meaning of their own outside a class.
fn is_syntax(ch: char) -> bool {
    "^$\\.*+?()[]{}|/".contains(ch)
}

impl Gen<'_, '_> {
    fn disjunction(&mut self, depth: u32) {
        let n = if self.c.one_in(4) {
            2 + self.c.below(2)
        } else {
            1
        };
        // Sometimes one name in every alternative: duplicate named groups
        // (in the class, only where a capturing group may go).
        let plain_only = self.class && (self.quantified > 0 || self.sealing > 0);
        let dup = (n > 1 && depth > 0 && self.c.one_in(5) && !plain_only).then(|| {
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
                self.capturing += 1;
                self.alternative(depth - 1);
                self.capturing -= 1;
                self.out.push(')');
            }
            self.alternative(depth);
        }
    }

    fn alternative(&mut self, depth: u32) {
        // One term when the bytes have run out (a literal `a`), so that an
        // exhausted input still makes a pattern that matches something.
        let k = [1, 2, 3, 0][self.c.below(4)];
        for _ in 0..k {
            if self.budget == 0 {
                return;
            }
            self.budget -= 1;
            self.term(depth);
        }
    }

    /// In the class, inside a capturing group: its language must stay
    /// finite and small.
    fn finite(&self) -> bool {
        self.class && self.capturing > 0
    }

    fn term(&mut self, depth: u32) {
        match self.c.below(24) {
            0..=10 => {
                if self.finite() {
                    self.small_atom();
                } else {
                    self.atom();
                }
                if self.c.below(3) == 1 {
                    self.quantifier();
                }
            }
            11..=12 => {
                let a = ["^", "$", "\\b", "\\B"][self.c.below(4)];
                self.out.push_str(a);
            }
            13..=14 if self.lookaround && depth > 0 => {
                let open = ["(?=", "(?!", "(?<=", "(?<!"][self.c.below(4)];
                self.out.push_str(open);
                self.looking += 1;
                let seals = open != "(?!";
                self.sealing += u32::from(seals);
                self.disjunction(depth - 1);
                self.looking -= 1;
                self.sealing -= u32::from(seals);
                self.out.push(')');
                // A quantified lookahead is valid in `u` mode only as an
                // error; now and then, to compare that too.
                if self.c.one_in(8) {
                    self.quantifier();
                }
            }
            15..=19 if depth > 0 => {
                // In the class, a quantified group holds no capturing
                // group, and a capturing group iterates at most once.
                let quantify = self.c.below(3) == 1;
                if self.class && quantify {
                    self.quantified += 1;
                }
                let capturing = self.group(depth);
                if self.class && quantify {
                    self.quantified -= 1;
                }
                if quantify && !(self.class && capturing) {
                    self.quantifier();
                } else if quantify {
                    // In the class, a capturing group takes a quantifier of
                    // one iteration at most.
                    let q = ["?", "{0,1}", "{1}", "{0}", "??"][self.c.below(5)];
                    self.out.push_str(q);
                }
            }
            20..=21 if self.backreference => self.backref(),
            22 if !self.class && self.c.one_in(3) => {
                let f = FRAGMENTS[self.c.below(FRAGMENTS.len())];
                self.out.push_str(f);
            }
            _ => self.literal(false),
        }
    }

    fn quantifier(&mut self) {
        if self.finite() {
            // Finite and small: `?`, `{n}` or `{n,m}`, n at most 2.
            let n = self.c.below(3);
            let m = n + self.c.below(2);
            let q = match self.c.below(3) {
                0 => "?".to_string(),
                1 => format!("{{{n}}}"),
                _ => format!("{{{n},{m}}}"),
            };
            self.out.push_str(&q);
            if self.c.below(10) < 3 {
                self.out.push('?');
            }
            return;
        }
        let n = self.c.below(self.max_count + 1);
        let m = n + self.c.below(self.max_count.min(6) + 1);
        let q = match self.c.below(6) {
            0 => "*".to_string(),
            1 => "+".to_string(),
            2 => "?".to_string(),
            3 => format!("{{{n}}}"),
            4 => format!("{{{n},}}"),
            _ => format!("{{{n},{m}}}"),
        };
        self.out.push_str(&q);
        if self.c.below(10) < 3 {
            self.out.push('?');
        }
    }

    /// One character of the alphabet as a pattern writes it: plain, or by
    /// one of its escapes, in a class or outside one.
    fn literal(&mut self, in_class: bool) {
        let ch = pick(self.c, ALPHABET);
        let u = u32::from(ch);
        let s = match self.c.below(6) {
            1 if u < 0x100 => format!("\\x{u:02X}"),
            2 if u < 0x1_0000 => format!("{}u{u:04X}", '\\'),
            3 => format!("{}u{{{u:X}}}", '\\'),
            // The surrogate pair escape: one code point under `u`.
            4 if u >= 0x1_0000 => {
                let v = u - 0x1_0000;
                format!(
                    "{b}u{:04X}{b}u{:04X}",
                    0xD800 + (v >> 10),
                    0xDC00 + (v & 0x3FF),
                    b = '\\'
                )
            }
            // A control escape, or `\cX` with a letter of either case.
            5 => match (ch, self.c.below(3)) {
                ('\n', 0) => "\\n".into(),
                ('\r', 0) => "\\r".into(),
                ('\t', 0) => "\\t".into(),
                ('\u{0}', _) => "\\0".into(),
                ('\n' | '\r' | '\t', k) => {
                    let letter = (b'A' + (u as u8) - 1) | if k == 2 { 0x20 } else { 0 };
                    format!("\\c{}", char::from(letter))
                }
                _ => self.plain(ch, in_class),
            },
            _ => self.plain(ch, in_class),
        };
        self.out.push_str(&s);
    }

    /// `ch` written as itself, or as an identity escape where it would
    /// mean something else.
    fn plain(&self, ch: char, in_class: bool) -> String {
        let escape = if in_class {
            matches!(ch, '\\' | ']' | '-' | '^')
        } else {
            is_syntax(ch)
        };
        if escape {
            format!("\\{ch}")
        } else {
            ch.to_string()
        }
    }

    /// An atom of a capturing group's body in the class: a literal, a class
    /// of one to three literals, `\d` now and then, or the empty set.
    fn small_atom(&mut self) {
        match self.c.below(10) {
            0..=5 => self.literal(false),
            6..=7 => {
                self.out.push('[');
                for _ in 0..1 + self.c.below(3) {
                    self.literal(true);
                }
                self.out.push(']');
            }
            8 => self.out.push_str("\\d"),
            _ => self.out.push_str("[]"),
        }
    }

    fn atom(&mut self) {
        match self.c.below(13) {
            0..=5 => self.literal(false),
            6 => self.out.push('.'),
            7..=8 => self.class(),
            9..=10 => {
                let e = ["\\d", "\\D", "\\w", "\\W", "\\s", "\\S"][self.c.below(6)];
                self.out.push_str(e);
            }
            11 => self.out.push_str(["[^]", "[]"][self.c.below(2)]),
            _ => self.property(),
        }
    }

    /// A property escape, `\p{...}` or `\P{...}`: every kind of name, and
    /// now and then one that is no property value (an early error).
    fn property(&mut self) {
        const NAMES: &[&str] = &[
            "L",
            "Lu",
            "Ll",
            "Letter",
            "gc=Nd",
            "General_Category=Zs",
            "Cn",
            "C",
            "sc=Latn",
            "Script=Greek",
            "scx=Arab",
            "Script_Extensions=Zyyy",
            "ASCII",
            "Any",
            "Assigned",
            "White_Space",
            "Lower",
            "CWCF",
            "Emoji",
            "ExtPict",
            "IDS",
            "Nope",
            "gc=Latin",
            "RGI_Emoji",
            "lu",
        ];
        let p = if self.c.one_in(4) { 'P' } else { 'p' };
        let name = NAMES[self.c.below(NAMES.len())];
        self.out.push_str(&format!("\\{p}{{{name}}}"));
    }

    fn class(&mut self) {
        self.out.push('[');
        if self.c.one_in(3) {
            self.out.push('^');
        }
        for _ in 0..self.c.below(5) {
            match self.c.below(13) {
                0..=4 => self.literal(true),
                5..=8 => {
                    // A range, in code point order but now and then.
                    let mut a = pick(self.c, ALPHABET);
                    let mut b = pick(self.c, ALPHABET);
                    if a > b && !self.c.one_in(10) {
                        core::mem::swap(&mut a, &mut b);
                    }
                    let (a, b) = (self.plain(a, true), self.plain(b, true));
                    self.out.push_str(&format!("{a}-{b}"));
                }
                9 => self.out.push_str("\\b"),
                10..=11 => {
                    let e = ["\\d", "\\D", "\\w", "\\W", "\\s", "\\S"][self.c.below(6)];
                    self.out.push_str(e);
                }
                _ => self.property(),
            }
        }
        self.out.push(']');
    }

    /// A group; whether it captures.
    fn group(&mut self, depth: u32) -> bool {
        // In the class, no capturing group in a quantifier or a lookaround.
        let plain_only = self.class && (self.quantified > 0 || self.sealing > 0);
        let choice = self.c.below(20);
        let choice = if plain_only && choice <= 15 {
            8
        } else {
            choice
        };
        let capturing = matches!(choice, 0..=7 | 13..=15);
        let open = match choice {
            0..=7 => {
                self.groups += 1;
                "(".to_string()
            }
            8..=12 => "(?:".to_string(),
            13..=15 => {
                self.groups += 1;
                // A fresh name, or now and then one given already (valid
                // only where the two cannot both participate).
                let name = if !self.names.is_empty() && self.c.one_in(6) {
                    self.names[self.c.below(self.names.len())].clone()
                } else {
                    let name = format!("g{}", self.names.len());
                    self.names.push(name.clone());
                    name
                };
                format!("(?<{name}>")
            }
            _ => [
                "(?m:", "(?s:", "(?-m:", "(?-s:", "(?ms:", "(?m-s:", "(?s-m:", "(?i:", "(?-i:",
                "(?i-s:",
            ][self.c.below(10)]
            .to_string(),
        };
        self.out.push_str(&open);
        self.capturing += u32::from(capturing);
        self.disjunction(depth - 1);
        self.capturing -= u32::from(capturing);
        self.out.push(')');
        capturing
    }

    fn backref(&mut self) {
        // In the class, inside a lookaround: a forward reference, to a group
        // not opened yet, which it cannot read (none opens in a lookbehind).
        if self.class && self.looking > 0 {
            let n = self.groups + 1 + self.c.below(3) as u32;
            self.out.push_str(&format!("\\{n}"));
            return;
        }
        if !self.names.is_empty() && self.c.one_in(3) {
            let name = self.names[self.c.below(self.names.len())].clone();
            self.out.push_str(&format!("\\k<{name}>"));
        } else {
            // A group before, or the next one (a forward reference,
            // invalid if no such group follows).
            let n = if self.groups == 0 || self.c.one_in(5) {
                self.groups + 1
            } else {
                1 + self.c.below(self.groups as usize) as u32
            };
            self.out.push_str(&format!("\\{n}"));
        }
    }
}

/// A job for the worker: a closure run on its stack.
type Job = Box<dyn FnOnce() + Send>;

/// The worker thread with a [`STACK`]-byte stack, made once per process,
/// and the channel that feeds it jobs.
static WORKER: OnceLock<Mutex<mpsc::Sender<Job>>> = OnceLock::new();

/// Runs `f` on the worker thread, whose stack is [`STACK`] bytes, and
/// returns its result; a panic there aborts the process through
/// libFuzzer's hook, as one here would (and, without the hook, ends the
/// worker, which fails the call). The worker is spawned once, on the first
/// call, and then fed every input over a channel: a thread spawned per
/// input (a 256 MiB stack mapped and unmapped each time) held a worker to
/// about 65 to 100 executions a second.
pub fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let jobs = WORKER.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<Job>();
        thread::Builder::new()
            .name("big-stack".into())
            .stack_size(STACK)
            .spawn(move || {
                for job in rx {
                    job();
                }
            })
            .expect("spawn the worker");
        Mutex::new(tx)
    });
    let (tx, rx) = mpsc::sync_channel::<T>(1);
    jobs.lock()
        .unwrap_or_else(PoisonError::into_inner)
        .send(Box::new(move || {
            // The caller waits on `rx`, so the send can only fail if it is
            // gone, when nothing is left to report to.
            let _ = tx.send(f());
        }))
        .expect("the worker is alive");
    rx.recv().expect("the worker ran the job")
}

/// An error's span lies inside the pattern, on character boundaries, and
/// the error displays.
pub fn check_span(pattern: &str, e: &Error) {
    let Range { start, end } = e.span();
    assert!(
        start <= end && end <= pattern.len(),
        "{pattern:?}: span {start}..{end} outside the pattern ({} bytes): {e:?}",
        pattern.len()
    );
    assert!(
        pattern.is_char_boundary(start) && pattern.is_char_boundary(end),
        "{pattern:?}: span {start}..{end} not on character boundaries: {e:?}"
    );
    let _ = format!("{e} {e:?}");
}

/// Every rung of `regex` (compiled with `options`) on every subject: the
/// NFA's size bound, the DFAs' validator and budget, L3's and L1's step
/// bounds (L3's 4·(k + 1)·(E + 1)·(n + 1) with the lookarounds' passes
/// counted; a lookaround plan entirely on L1 within (k + 1)·(n + 1) table
/// steps), every rung that applies (L0, L1, the plan's) against L3, each
/// lookaround's pass on L1 against its pass on L3 row by row, and L3
/// against `reference` wherever it decides within [`FUEL`].
pub fn check_rungs(
    case: &Case,
    regex: &Regex,
    options: &Options,
    subjects: &[String],
    reference: Option<&Reference>,
) {
    let p = &case.pattern;
    let flags = case.flags();
    let r = Rungs::new(regex, options);
    let e = r.expanded_size();
    assert!(
        r.nfa_len() as u64 <= 2 * e.max(1),
        "/{p}/{flags}: {} NFA instructions, E {e}",
        r.nfa_len()
    );
    assert_ne!(
        r.dfa_refusal(),
        Some("Invalid"),
        "/{p}/{flags}: the DFA failed its validator"
    );
    if let Some((states, bytes)) = r.dfa_size() {
        assert!(
            states <= options.max_dfa_states as usize && bytes <= options.max_dfa_bytes as usize,
            "/{p}/{flags}: a DFA of {states} states and {bytes} bytes, over the budget \
             ({} states, {} bytes)",
            options.max_dfa_states,
            options.max_dfa_bytes
        );
    }
    let (look_dfas, invalid) = r.look_dfas();
    assert!(
        !invalid,
        "/{p}/{flags}: a lookaround DFA failed its validator"
    );
    let total: usize = look_dfas.iter().map(|&(_, b)| b).sum();
    assert!(
        look_dfas
            .iter()
            .all(|&(states, _)| states <= options.max_dfa_states as usize)
            && total <= options.max_dfa_bytes as usize,
        "/{p}/{flags}: lookaround DFAs {look_dfas:?}, over the budget ({} states each, {} \
         bytes in all)",
        options.max_dfa_states,
        options.max_dfa_bytes
    );
    let k = r.lookarounds();
    for s in subjects {
        let n = s.chars().count() as u64;
        let (l3, steps) = r.l3(s);
        let bound = r.l3_bound(n);
        assert!(
            steps <= bound,
            "/{p}/{flags} on {s:?}: L3 took {steps} steps, over 4·(k+1)·(E+1)·(n+1) = {bound} \
             (E {e}, k {k}, n {n})"
        );
        if let Some((v, steps, all_l1)) = r.looks(s) {
            assert_eq!(
                v, l3,
                "/{p}/{flags} on {s:?}: the lookaround plan {v}, L3 {l3}"
            );
            assert!(
                steps <= bound && (!all_l1 || steps <= (k + 1) * (n + 1)),
                "/{p}/{flags} on {s:?}: the lookaround plan took {steps} steps (entirely on \
                 L1: {all_l1}; k {k}, n {n})"
            );
            let d = r.look_differences(s);
            assert!(d.is_empty(), "/{p}/{flags} on {s:?}: {d:?}");
        }
        let plan = regex.is_match(s);
        assert_eq!(
            plan,
            l3,
            "/{p}/{flags} on {s:?}: Regex::is_match ({}) {plan}, L3 {l3}",
            r.plan()
        );
        if let Some(v) = r.l0(s) {
            assert_eq!(v, l3, "/{p}/{flags} on {s:?}: L0 {v}, L3 {l3}");
        }
        if let Some((v, steps)) = r.l1(s) {
            assert_eq!(v, l3, "/{p}/{flags} on {s:?}: L1 {v}, L3 {l3}");
            assert!(
                steps <= n + 1,
                "/{p}/{flags} on {s:?}: L1 took {steps} table steps for {n} code points"
            );
        }
        if let Some(f) = reference {
            if let Some(want) = f.is_match(s, FUEL) {
                assert_eq!(
                    l3, want,
                    "/{p}/{flags} on {s:?}: L3 {l3}, the reference matcher {want}"
                );
            }
        }
    }
}

/// The engine and the reference matcher on one case: compiled by both, every
/// rung against the reference (for a pattern with backreferences, every
/// rung of its product); refused by the engine as a backreference outside
/// the bounded class or by a limit, the reference alone, for no panic;
/// refused by both, for the same reason.
pub fn differential(case: &Case) {
    let p = &case.pattern;
    let flags = case.flags();
    let o = case.options();
    let engine = Regex::with_options(p, &o);
    let reference = Reference::new(p, &o);
    if let Err(e) = &engine {
        check_span(p, e);
    }
    if let Err(e) = &reference {
        check_span(p, e);
    }
    match (&engine, &reference) {
        (Ok(regex), Ok(f)) => check_rungs(case, regex, &o, &case.subjects, Some(f)),
        (Ok(_), Err(b)) => {
            panic!("/{p}/{flags}: the engine compiles it, the reference refuses it: {b:?}")
        }
        (Err(a), Ok(f)) => {
            let k = a.kind();
            assert!(
                k.is_limit() || (!case.class && k.is_backreference()),
                "/{p}/{flags}: the engine refuses it ({a:?}), the reference compiles it"
            );
            for s in &case.subjects {
                let _ = f.is_match(s, FUEL);
            }
        }
        (Err(a), Err(b)) => {
            // The same parser's error: both read the parser's AST, and the
            // reference refuses nothing else.
            assert!(
                a.kind() == b.kind(),
                "/{p}/{flags}: the engine refuses it as {a:?}, the reference as {b:?}"
            );
        }
    }
}
