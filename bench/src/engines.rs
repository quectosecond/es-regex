//! The engines, each behind [`Engine`], and how each gets its pattern.
//!
//! | name | engine | pattern |
//! |---|---|---|
//! | `es` | es-regex (this repository) | as written, `Regex::new` |
//! | `es2` | es-regex again, a second type | the same: the in-process A/A pair |
//! | `regex` | regex 1.13.1, the yardstick | `translate::translate(_, Regex)` |
//! | `lite` | regex-lite 0.1.9, the baseline | `ecma::translate`, json-schema-check's |
//! | `jsc` | json-schema-check's `ecma::Pattern` | as written: its shapes, else regex-lite |
//! | `fancy` | fancy-regex 0.19.2 | `translate::translate(_, Fancy)` |
//! | `regress` | regress 0.12.0 | as written, flags `u` |
//! | `perex` | perex 0.1.18 | as written, flags `u` |
//!
//! Every engine's timing loop is its own monomorphised function
//! ([`Typed::sample`], never inlined into the driver), so no engine pays a
//! dynamic call per `is_match`; the driver makes one dynamic call per
//! sample.

use crate::{ecma, translate};
use perex::binding::{BoundProgram, ImmutableProgram};
use perex::compiler::{Node, Range};
use perex::executor::{Frame, Scratch, Undo};
use perex::input::Input;
use perex::Budget;
use std::hint::black_box;
use std::time::Instant;

/// The engines `run` and `check` take by default, in this order.
pub const DEFAULT: &[&str] = &["es", "regex", "lite", "jsc", "fancy", "regress", "perex"];
/// Every engine name, `es2` included.
pub const ALL: &[&str] = &[
    "es", "es2", "regex", "lite", "jsc", "fancy", "regress", "perex",
];
/// The columns that are scored or define a score's ratio: never left out
/// for slowness (`check`'s slowness cap applies to the others only).
pub const LINEAR: &[&str] = &["es", "es2", "regex", "lite", "jsc"];

/// One engine: how it compiles an ECMA-262 pattern and answers is-match.
pub trait Engine {
    type Re;
    /// The pattern compiled, translated first where the engine needs it.
    fn compile(pattern: &str) -> Result<Self::Re, String>;
    /// The verdict, or the engine's error (a limit it hit).
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String>;
    /// The verdict, for the timing loop: an error counts as no match (the
    /// verdict check has already left out any pattern that errs).
    fn is_match(re: &mut Self::Re, s: &str) -> bool;
}

pub struct Es;
impl Engine for Es {
    type Re = es_regex::Regex;
    fn compile(p: &str) -> Result<Self::Re, String> {
        es_regex::Regex::new(p).map_err(|e| e.to_string())
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Ok(re.is_match(s))
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        re.is_match(s)
    }
}

/// es-regex under a second name: a separate type, so a separately
/// monomorphised loop, and a separately compiled `Regex` on the heap.
pub struct Es2;
impl Engine for Es2 {
    type Re = es_regex::Regex;
    fn compile(p: &str) -> Result<Self::Re, String> {
        es_regex::Regex::new(p).map_err(|e| e.to_string())
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Ok(re.is_match(s))
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        re.is_match(s)
    }
}

pub struct RegexCrate;
impl Engine for RegexCrate {
    type Re = regex::Regex;
    fn compile(p: &str) -> Result<Self::Re, String> {
        let t = translate::translate(p, translate::Dialect::Regex)?;
        regex::Regex::new(&t).map_err(|e| one_line(&e.to_string()))
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Ok(re.is_match(s))
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        re.is_match(s)
    }
}

pub struct Lite;
impl Engine for Lite {
    type Re = regex_lite::Regex;
    fn compile(p: &str) -> Result<Self::Re, String> {
        let t = ecma::translate(p).map_err(|e| e.0)?;
        regex_lite::Regex::new(&t).map_err(|e| one_line(&e.to_string()))
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Ok(re.is_match(s))
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        re.is_match(s)
    }
}

pub struct Jsc;
impl Engine for Jsc {
    type Re = ecma::Pattern;
    fn compile(p: &str) -> Result<Self::Re, String> {
        ecma::Pattern::compile(p).map_err(|e| one_line(&e.0))
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Ok(re.is_match(s))
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        re.is_match(s)
    }
}

pub struct Fancy;
impl Engine for Fancy {
    type Re = fancy_regex::Regex;
    fn compile(p: &str) -> Result<Self::Re, String> {
        let t = translate::translate(p, translate::Dialect::Fancy)?;
        fancy_regex::Regex::new(&t).map_err(|e| one_line(&e.to_string()))
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        re.is_match(s).map_err(|e| one_line(&e.to_string()))
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        matches!(re.is_match(s), Ok(true))
    }
}

pub struct Regress;
impl Engine for Regress {
    type Re = regress::Regex;
    fn compile(p: &str) -> Result<Self::Re, String> {
        regress::Regex::with_flags(p, "u").map_err(|e| one_line(&e.to_string()))
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Ok(re.find(s).is_some())
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        re.find(s).is_some()
    }
}

/// A perex program's words, owned: perex binds programs through
/// [`ImmutableProgram`], which it implements for slices only.
pub struct Words(Box<[u32]>);
impl ImmutableProgram for Words {
    type Error = core::convert::Infallible;
    fn with_words<T>(&self, f: impl FnOnce(&[u32]) -> T) -> Result<T, Self::Error> {
        Ok(f(&self.0))
    }
}

/// perex, driven as its README and `docs/dfa.md` describe a host doing it:
/// the program compiled into caller-owned buffers (grown and retried when
/// perex says they are too small), validated once and bound
/// ([`BoundProgram`], whose per-call view checks the header only); each
/// search on the lazy automaton in a cache the host keeps per program when
/// the program is eligible, the cache grown when perex asks, and on the
/// backtracking evaluator otherwise or when the automaton declines.
pub struct PerexRe {
    program: BoundProgram<Words>,
    eligible: bool,
    cache: Vec<u32>,
    registers: Vec<usize>,
    frames: Vec<Frame>,
    undo: Vec<Undo>,
}

/// The work budget of one compile or one search: far above anything this
/// workload needs, so that exhausting it is an error worth reporting.
const PEREX_BUDGET: usize = 1 << 40;
/// The largest buffer the harness grows any perex buffer to, in elements.
const PEREX_MAX: usize = 1 << 26;

pub struct Perex;
impl Perex {
    fn search(re: &mut PerexRe, s: &str) -> Result<bool, String> {
        let input = Input::utf8(s);
        loop {
            let mut budget = Budget::new(PEREX_BUDGET);
            let PerexRe {
                program,
                eligible,
                cache,
                registers,
                frames,
                undo,
            } = &mut *re;
            let r = program
                .with_view(|p| {
                    if *eligible {
                        match perex::dfa::is_match(p, input, 0, cache, &mut budget) {
                            Ok(perex::dfa::Tested::Match) => return Ok(Ok(true)),
                            Ok(perex::dfa::Tested::NoMatch) => return Ok(Ok(false)),
                            Ok(perex::dfa::Tested::Declined(perex::dfa::Decline::Storage {
                                required_words,
                            })) => return Err(Grow::Cache(required_words)),
                            Ok(perex::dfa::Tested::Declined(_)) => {}
                            Err(e) => return Ok(Err(format!("{e:?}"))),
                        }
                    }
                    let scratch = Scratch {
                        registers,
                        frames,
                        undo,
                    };
                    match perex::executor::is_match(p, input, 0, scratch, &mut budget) {
                        Ok(b) => Ok(Ok(b)),
                        Err(perex::executor::ExecError::Frames) => Err(Grow::Frames),
                        Err(perex::executor::ExecError::Undo) => Err(Grow::Undo),
                        Err(e) => Ok(Err(format!("{e:?}"))),
                    }
                })
                .map_err(|e| format!("{e:?}"))?;
            match r {
                Ok(v) => return v,
                Err(Grow::Cache(n)) if n <= PEREX_MAX && n > re.cache.len() => {
                    re.cache = vec![0; n];
                }
                Err(Grow::Frames) if re.frames.len() < PEREX_MAX => {
                    let n = re.frames.len() * 2;
                    re.frames.resize(n, Frame::default());
                }
                Err(Grow::Undo) if re.undo.len() < PEREX_MAX => {
                    let n = re.undo.len() * 2;
                    re.undo.resize(n, Undo::default());
                }
                Err(g) => return Err(format!("a buffer past the harness's cap: {g:?}")),
            }
        }
    }
}

#[derive(Debug)]
enum Grow {
    Cache(usize),
    Frames,
    Undo,
}

impl Engine for Perex {
    type Re = PerexRe;
    fn compile(p: &str) -> Result<Self::Re, String> {
        let mut nodes = vec![Node::default(); 256];
        let mut ranges = vec![Range::default(); 256];
        enum Step {
            Done(Box<[u32]>),
            Nodes,
            Ranges,
        }
        let words = loop {
            let mut budget = Budget::new(PEREX_BUDGET);
            let step = match perex::compiler::prepare(
                Input::utf8(p),
                "u",
                &mut nodes,
                &mut ranges,
                &mut budget,
            ) {
                Ok(plan) => {
                    let mut words = vec![0u32; plan.required_words()].into_boxed_slice();
                    plan.emit(&mut words).map_err(|e| format!("{e:?}"))?;
                    Step::Done(words)
                }
                Err(perex::compiler::CompileError::Nodes) => Step::Nodes,
                Err(perex::compiler::CompileError::Ranges) => Step::Ranges,
                Err(e) => return Err(format!("{e:?}")),
            };
            match step {
                Step::Done(words) => break words,
                Step::Nodes if nodes.len() < PEREX_MAX => {
                    let n = nodes.len() * 2;
                    nodes.resize(n, Node::default());
                }
                Step::Ranges if ranges.len() < PEREX_MAX => {
                    let n = ranges.len() * 2;
                    ranges.resize(n, Range::default());
                }
                Step::Nodes | Step::Ranges => {
                    return Err("a compile buffer past the harness's cap".into())
                }
            }
        };
        let mut budget = Budget::new(PEREX_BUDGET);
        let program = BoundProgram::new(Words(words), &mut budget)
            .map_err(|e| format!("validation: {:?}", e.error))?;
        let (eligible, registers) = program
            .with_view(|p| (perex::dfa::eligible(p), p.register_count()))
            .map_err(|e| format!("{e:?}"))?;
        Ok(PerexRe {
            program,
            eligible,
            cache: Vec::new(),
            registers: vec![0; registers],
            frames: vec![Frame::default(); 64],
            undo: vec![Undo::default(); 256],
        })
    }
    fn test(re: &mut Self::Re, s: &str) -> Result<bool, String> {
        Self::search(re, s)
    }
    #[inline]
    fn is_match(re: &mut Self::Re, s: &str) -> bool {
        matches!(Self::search(re, s), Ok(true))
    }
}

pub fn one_line(s: &str) -> String {
    let s = s.replace(['\n', '\r'], " ");
    match s.char_indices().nth(160) {
        Some((i, _)) => format!("{}...", &s[..i]),
        None => s,
    }
}

/// A compiled pattern of some engine, as the driver holds it.
pub trait Cell {
    /// The verdict on `s`, or the engine's error.
    fn test(&mut self, s: &str) -> Result<bool, String>;
    /// One timing sample: `reps` passes over `strings`, `is_match` on each,
    /// between two clock reads. The nanoseconds, and the matches (kept
    /// observable so that no call can be optimised away).
    fn sample(&mut self, reps: usize, strings: &[String]) -> (u128, u64);
}

struct Typed<E: Engine>(E::Re);

impl<E: Engine> Cell for Typed<E> {
    fn test(&mut self, s: &str) -> Result<bool, String> {
        E::test(&mut self.0, s)
    }

    #[inline(never)]
    fn sample(&mut self, reps: usize, strings: &[String]) -> (u128, u64) {
        let re = &mut self.0;
        let mut hits = 0u64;
        let t = Instant::now();
        for _ in 0..reps {
            for s in strings {
                hits += u64::from(E::is_match(re, black_box(s.as_str())));
            }
        }
        let dt = t.elapsed().as_nanos();
        (dt, black_box(hits))
    }
}

fn boxed<E: Engine + 'static>(p: &str) -> Result<Box<dyn Cell>, String> {
    E::compile(p).map(|re| Box::new(Typed::<E>(re)) as Box<dyn Cell>)
}

/// `engine`'s compiled `pattern`.
pub fn compile(engine: &str, pattern: &str) -> Result<Box<dyn Cell>, String> {
    match engine {
        "es" => boxed::<Es>(pattern),
        "es2" => boxed::<Es2>(pattern),
        "regex" => boxed::<RegexCrate>(pattern),
        "lite" => boxed::<Lite>(pattern),
        "jsc" => boxed::<Jsc>(pattern),
        "fancy" => boxed::<Fancy>(pattern),
        "regress" => boxed::<Regress>(pattern),
        "perex" => boxed::<Perex>(pattern),
        other => Err(format!("no engine {other}")),
    }
}

#[inline(never)]
fn compile_loop<E: Engine>(pattern: &str, reps: usize) -> (u128, u64) {
    let mut ok = 0u64;
    let t = Instant::now();
    for _ in 0..reps {
        let r = E::compile(black_box(pattern));
        ok += u64::from(r.is_ok());
        drop(black_box(r));
    }
    let dt = t.elapsed().as_nanos();
    (dt, black_box(ok))
}

/// One compile-time sample: `reps` compilations of `pattern` (each dropped
/// inside the clock, as a pattern a caller builds and frees), translation
/// included where the engine needs one.
pub fn compile_sample(engine: &str, pattern: &str, reps: usize) -> (u128, u64) {
    match engine {
        "es" => compile_loop::<Es>(pattern, reps),
        "es2" => compile_loop::<Es2>(pattern, reps),
        "regex" => compile_loop::<RegexCrate>(pattern, reps),
        "lite" => compile_loop::<Lite>(pattern, reps),
        "jsc" => compile_loop::<Jsc>(pattern, reps),
        "fancy" => compile_loop::<Fancy>(pattern, reps),
        "regress" => compile_loop::<Regress>(pattern, reps),
        "perex" => compile_loop::<Perex>(pattern, reps),
        _ => (0, 0),
    }
}

/// es-regex's plan for a pattern, from its `Debug` output: `L0`, `L1`,
/// `L3`, or `LA` (lookarounds), and the number of lookarounds.
pub fn es_plan(re: &es_regex::Regex) -> (String, u32) {
    let d = format!("{re:?}");
    let looks = d
        .rfind(", lookarounds: ")
        .and_then(|i| {
            let rest = &d[i + ", lookarounds: ".len()..];
            let n: String = rest.chars().take_while(char::is_ascii_digit).collect();
            n.parse().ok()
        })
        .unwrap_or(0);
    let rung = if looks > 0 {
        "LA".to_string()
    } else {
        match d.rfind("matcher: ") {
            Some(i) => d[i + "matcher: ".len()..]
                .chars()
                .take_while(char::is_ascii_alphanumeric)
                .collect(),
            None => "?".to_string(),
        }
    };
    (rung, looks)
}
