//! Lowering: the sets of `.`, `\s`, `\w`, `\d` and classes, the flags,
//! repetition bounds, the expanded size E and its limit, the lookaround
//! count k and its limit, groups and backreferences, and the classifier.

use super::*;
use crate::parse::parse;
use crate::set::MAX;
use alloc::format;
use alloc::vec;

fn lower_with(p: &str, o: &Options) -> Result<Ir, Error> {
    lower(&parse(p, o)?, o)
}

fn ir(p: &str) -> Ir {
    lower_with(p, &Options::default()).unwrap_or_else(|e| panic!("{p:?} refused: {e}"))
}

fn err(p: &str) -> Error {
    match lower_with(p, &Options::default()) {
        Ok(_) => panic!("{p:?} accepted"),
        Err(e) => e,
    }
}

fn root(ir: &Ir) -> IrKind {
    ir.nodes[ir.root as usize].kind
}

/// The set of a pattern that lowers to one set.
fn set_with(p: &str, o: &Options) -> Vec<(u32, u32)> {
    let ir = lower_with(p, o).unwrap_or_else(|e| panic!("{p:?} refused: {e}"));
    match root(&ir) {
        IrKind::Set { first, len } => ir.set(first, len).to_vec(),
        k => panic!("{p:?}: not a set: {k:?}"),
    }
}

fn set_of(p: &str) -> Vec<(u32, u32)> {
    set_with(p, &Options::default())
}

fn complement(r: &[(u32, u32)]) -> Vec<(u32, u32)> {
    CodePointSet::from_ranges(r).complement().ranges().to_vec()
}

/// Every Unicode scalar value: the surrogates are in no set.
const ALL: &[(u32, u32)] = &[(0, 0xD7FF), (0xE000, MAX)];

/// The surrogate pair escape for U+1F600, built from pieces so that the
/// source holds the escape text, never the decoded character.
const PAIR: &str = concat!("\\", "uD83D", "\\", "uDE00");

/// The sets of a concatenation's children, `None` for a child that is not
/// a set.
fn concat_sets(r: &Ir) -> Vec<Option<Vec<(u32, u32)>>> {
    match root(r) {
        IrKind::Concat { first, len } => r
            .list(first, len)
            .iter()
            .map(|&c| match r.nodes[c as usize].kind {
                IrKind::Set { first, len } => Some(r.set(first, len).to_vec()),
                _ => None,
            })
            .collect(),
        k => panic!("not a concatenation: {k:?}"),
    }
}

#[test]
fn literals_are_sets_of_one() {
    assert_eq!(set_of("a"), [(0x61, 0x61)]);
    assert_eq!(set_of("😀"), [(0x1F600, 0x1F600)]);
    // The surrogate pair escape is one code point.
    assert_eq!(set_of(PAIR), [(0x1F600, 0x1F600)]);
    assert_eq!(set_of(concat!("\\", "u0041")), [(0x41, 0x41)]);
    assert_eq!(set_of(r"\u{10FFFF}"), [(MAX, MAX)]);
    assert_eq!(set_of(r"\0"), [(0, 0)]);
    // A lone surrogate escape is the empty set: a `&str` holds no
    // surrogate, so it matches nothing, as `[]` does.
    assert_eq!(set_of(r"\uD800"), []);
    assert_eq!(set_of(r"\uDFFF"), []);
    assert_eq!(set_of(r"\u{D800}"), []);
    let r = ir(r"a\uD800b");
    assert_eq!(
        concat_sets(&r),
        [
            Some(vec![(0x61, 0x61)]),
            Some(vec![]),
            Some(vec![(0x62, 0x62)])
        ]
    );
    // A lead and a trail written so that they do not pair: two empty sets.
    let r = ir(r"\uD83D\u{DE00}");
    assert_eq!(concat_sets(&r), [Some(vec![]), Some(vec![])]);
}

#[test]
fn dot() {
    let no_lt = complement(set::LINE_TERMINATOR);
    assert_eq!(
        no_lt,
        [
            (0, 0x09),
            (0x0B, 0x0C),
            (0x0E, 0x2027),
            (0x202A, 0xD7FF),
            (0xE000, MAX)
        ]
    );
    assert_eq!(set_of("."), no_lt);
    let mut o = Options::new();
    o.dot_all = true;
    assert_eq!(set_with(".", &o), ALL);
    assert_eq!(set_of("(?s:.)"), ALL);
    assert_eq!(set_with("(?-s:.)", &o), no_lt);
    assert_eq!(set_of("(?s:(?-s:.))"), no_lt);
    assert_eq!(set_of("(?m:.)"), no_lt);
}

#[test]
fn class_escapes() {
    assert_eq!(set_of(r"\d"), [(0x30, 0x39)]);
    assert_eq!(set_of(r"\D"), complement(&[(0x30, 0x39)]));
    assert_eq!(
        set_of(r"\w"),
        [(0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A)]
    );
    assert_eq!(set_of(r"\W"), complement(set::WORD));
    let s = set_of(r"\s");
    assert_eq!(s, set::SPACE);
    // WhiteSpace: TAB, VT, FF, ZWNBSP, and Zs; LineTerminator: LF, CR, LS,
    // PS. Not U+180E (Zs until Unicode 6.3), not U+200B, not U+0085.
    let ss = CodePointSet::from_ranges(&s);
    for cp in [
        0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0xA0, 0x1680, 0x2000, 0x2005, 0x200A, 0x2028, 0x2029,
        0x202F, 0x205F, 0x3000, 0xFEFF,
    ] {
        assert!(ss.contains(cp), "{cp:#X}");
    }
    for cp in [
        0x08, 0x0E, 0x1F, 0x21, 0x85, 0x180E, 0x200B, 0x200C, 0x2027, 0x202A, 0xFEFE,
    ] {
        assert!(!ss.contains(cp), "{cp:#X}");
    }
    assert_eq!(set_of(r"\S"), complement(set::SPACE));
}

#[test]
fn classes() {
    assert_eq!(set_of("[]"), []);
    assert_eq!(set_of("[^]"), ALL);
    assert_eq!(set_of("[a]"), [(0x61, 0x61)]);
    assert_eq!(set_of("[cab]"), [(0x61, 0x63)]);
    assert_eq!(set_of("[a-cx-z]"), [(0x61, 0x63), (0x78, 0x7A)]);
    assert_eq!(set_of("[^a-c]"), complement(&[(0x61, 0x63)]));
    assert_eq!(set_of("[a-z\\d_A-Z]"), set::WORD);
    assert_eq!(set_of("[\\w]"), set::WORD);
    assert_eq!(set_of("[^\\W]"), set::WORD);
    assert_eq!(set_of("[^\\D]"), set::DIGIT);
    assert_eq!(set_of("[\\D\\d]"), ALL);
    assert_eq!(set_of("[^\\D\\d]"), []);
    assert_eq!(
        set_of("[\\d\\s]"),
        CodePointSet::from_ranges(set::SPACE)
            .union(&CodePointSet::from_ranges(set::DIGIT))
            .ranges()
    );
    assert_eq!(set_of("[\\b]"), [(8, 8)]);
    assert_eq!(set_of("[\\-]"), [(0x2D, 0x2D)]);
    assert_eq!(set_of("[a-]"), [(0x2D, 0x2D), (0x61, 0x61)]);
    assert_eq!(set_of("[--/]"), [(0x2D, 0x2F)]);
    assert_eq!(set_of("[.]"), [(0x2E, 0x2E)]);
    // Ranges of supplementary code points, written as pairs, escapes or
    // literally.
    assert_eq!(
        set_of("[\\uD83D\\uDE00-\\uD83D\\uDE4F]"),
        [(0x1F600, 0x1F64F)]
    );
    assert_eq!(set_of("[\\u{1F600}-\\u{1F64F}]"), [(0x1F600, 0x1F64F)]);
    assert_eq!(set_of("[😀-🙏]"), [(0x1F600, 0x1F64F)]);
    // A range inside the surrogate block is empty; one across it skips it.
    assert_eq!(set_of("[\\uD800-\\uDBFF]"), []);
    assert_eq!(set_of("[\\uD800-\\uDFFF]"), []);
    // A lead and a trail escape pair, in a class too.
    assert_eq!(set_of("[\\uD800\\uDC00]"), [(0x1_0000, 0x1_0000)]);
    assert_eq!(
        set_of("[\\u{D7FF}-\\u{E000}]"),
        [(0xD7FF, 0xD7FF), (0xE000, 0xE000)]
    );
    assert_eq!(set_of("[a\\uD800]"), [(0x61, 0x61)]);
    assert_eq!(set_of("[\\u{0}-\\u{10FFFF}]"), ALL);
    assert_eq!(set_of("[^\\u{0}-\\u{10FFFF}]"), []);
    // Complements are taken within the scalar values.
    assert_eq!(set_of("[^a]"), [(0, 0x60), (0x62, 0xD7FF), (0xE000, MAX)]);
    assert_eq!(set_of("[^\\uD800]"), ALL);
    assert_eq!(set_of("[^\\uD800-\\uDFFF]"), ALL);
    assert_eq!(set_of("[^\\u{0}-\\u{D7FF}]"), [(0xE000, MAX)]);
    assert_eq!(
        set_of(r"\W"),
        [
            (0, 0x2F),
            (0x3A, 0x40),
            (0x5B, 0x5E),
            (0x60, 0x60),
            (0x7B, 0xD7FF),
            (0xE000, MAX)
        ]
    );
}

#[test]
fn assertions_resolve_the_m_flag() {
    let assert_of = |p: &str, o: &Options| {
        let r = lower_with(p, o).unwrap();
        match root(&r) {
            IrKind::Assert(a) => a,
            k => panic!("{p:?}: {k:?}"),
        }
    };
    let d = Options::default();
    let mut m = Options::new();
    m.multiline = true;
    assert_eq!(assert_of("^", &d), Assertion::InputStart);
    assert_eq!(assert_of("$", &d), Assertion::InputEnd);
    assert_eq!(assert_of("^", &m), Assertion::LineStart);
    assert_eq!(assert_of("$", &m), Assertion::LineEnd);
    assert_eq!(assert_of("(?m:^)", &d), Assertion::LineStart);
    assert_eq!(assert_of("(?-m:$)", &m), Assertion::InputEnd);
    assert_eq!(assert_of("(?s:^)", &d), Assertion::InputStart);
    assert_eq!(assert_of(r"\b", &m), Assertion::WordBoundary);
    assert_eq!(assert_of(r"\B", &d), Assertion::NotWordBoundary);
}

#[test]
fn repetition_and_structure() {
    let r = ir("a{2,5}?");
    match root(&r) {
        IrKind::Repeat {
            min: 2,
            max: Some(5),
            greedy: false,
            body,
        } => assert!(matches!(r.nodes[body as usize].kind, IrKind::Set { .. })),
        k => panic!("{k:?}"),
    }
    assert!(matches!(
        root(&ir("a*")),
        IrKind::Repeat {
            min: 0,
            max: None,
            greedy: true,
            ..
        }
    ));
    // Non-capturing and modifier groups vanish; alternatives stay in order.
    let r = ir("(?:a|(?m:b)|)");
    match root(&r) {
        IrKind::Alt { first, len } => {
            let k: Vec<IrKind> = r
                .list(first, len)
                .iter()
                .map(|&c| r.nodes[c as usize].kind)
                .collect();
            assert!(matches!(k[0], IrKind::Set { .. }));
            assert!(matches!(k[1], IrKind::Set { .. }));
            assert_eq!(k[2], IrKind::Empty);
        }
        k => panic!("{k:?}"),
    }
    // Post-order: every child before its parent, the root last.
    let r = ir("a(b|c)*(?=d)\\1");
    assert_eq!(r.root as usize, r.nodes.len() - 1);
    for (i, n) in r.nodes.iter().enumerate() {
        let kids: Vec<u32> = match n.kind {
            IrKind::Concat { first, len } | IrKind::Alt { first, len } => {
                r.list(first, len).to_vec()
            }
            IrKind::Repeat { body, .. }
            | IrKind::Look { body, .. }
            | IrKind::Group { body, .. } => {
                vec![body]
            }
            _ => vec![],
        };
        for k in kids {
            assert!((k as usize) < i);
        }
    }
}

#[test]
fn groups_and_backreferences() {
    let r = ir("(a)(?<n>b)\\1\\k<n>");
    assert_eq!(r.group_count, 2);
    let groups: Vec<u32> = r
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            IrKind::Group { index, .. } => Some(index),
            _ => None,
        })
        .collect();
    assert_eq!(groups, [1, 2]);
    let refs: Vec<Vec<u32>> = r
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            IrKind::Backref {
                named, first, len, ..
            } => Some(r.group_list(named, first, len)),
            _ => None,
        })
        .collect();
    assert_eq!(refs, [vec![1], vec![2]]);
    // A name may map to several groups.
    let r = ir("(?:(?<n>a)|(?<n>b))\\k<n>");
    let refs: Vec<Vec<u32>> = r
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            IrKind::Backref {
                named, first, len, ..
            } => Some(r.group_list(named, first, len)),
            _ => None,
        })
        .collect();
    assert_eq!(refs, [vec![1, 2]]);
    assert_eq!(r.names.len(), 2);
    // A numbered reference has a one-entry list; a named one points at its
    // name's run of `names`.
    let p = "(?<m>x)(?:(?<n>a)|(?<n>b))\\2\\k<n>\\k<m>\\k<n>";
    let r = ir(p);
    let kinds: Vec<(bool, u32, u32)> = r
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            IrKind::Backref {
                named, first, len, ..
            } => Some((named, first, len)),
            _ => None,
        })
        .collect();
    assert_eq!(
        kinds,
        [(false, 0, 1), (true, 1, 2), (true, 0, 1), (true, 1, 2)]
    );
    assert_eq!(r.ref_groups, [2]);
    r.check_invariants(p.len());
}

/// The IR's side vectors stay within a small constant times the pattern's
/// length, for the shape the review found quadratic (each `\k<a>` copying
/// the index of every group named `a`, about 10^9 entries here) and for
/// patterns of every kind.
#[test]
fn side_vectors_are_linear_in_the_pattern() {
    let side = |r: &Ir| r.children.len() + r.ranges.len() + r.ref_groups.len() + r.names.len();
    let p = format!("(?:{}(?<a>.))", "(?<a>.)|".repeat(19_999)) + &"\\k<a>".repeat(50_000);
    let r = ir(&p);
    r.check_invariants(p.len());
    assert_eq!(r.names.len(), 20_000);
    assert!(r.ref_groups.is_empty());
    assert!(side(&r) <= p.len(), "{} for {} bytes", side(&r), p.len());
    // Each set holds at most 8 intervals per byte of its source here (`\S`
    // is 12 intervals in 2 bytes), and the rest at most 2 per byte.
    for p in [
        "a",
        ".",
        "\\S",
        "\\W",
        "[^a]",
        "(a|b|c)*\\1",
        "(?=x)(?<!y)\\b$",
        "(?:ab|cd){3,5}",
    ] {
        let r = ir(p);
        r.check_invariants(p.len());
        assert!(side(&r) <= 8 * p.len(), "{p:?}: {}", side(&r));
    }
}

#[test]
fn classification() {
    assert_eq!(ir("^a+b$").class, PatternClass::Regular);
    assert_eq!(ir("a(b)c").class, PatternClass::Regular);
    assert_eq!(ir("(?=a)b").class, PatternClass::Lookaround);
    assert_eq!(ir("(?<!a)b").class, PatternClass::Lookaround);
    assert_eq!(ir("(a)\\1").class, PatternClass::Backreference);
    assert_eq!(ir("(?=(a))\\1").class, PatternClass::Backreference);
    assert_eq!(ir("(?<n>a)\\k<n>").class, PatternClass::Backreference);
}

#[test]
fn lookarounds_are_numbered_innermost_first() {
    let r = ir("(?=a(?!b))(?<=c)");
    assert_eq!(r.lookarounds, 3);
    let looks: Vec<(bool, bool, u32, u32)> = r
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            IrKind::Look {
                behind,
                negative,
                index,
                ..
            } => Some((behind, negative, index, n.start)),
            _ => None,
        })
        .collect();
    // (behind, negative, index, source offset).
    assert_eq!(
        looks,
        [
            (false, true, 0, 4),
            (false, false, 1, 0),
            (true, false, 2, 10)
        ]
    );
}

#[test]
fn expanded_size() {
    let e = |p: &str| ir(p).expanded_size;
    assert_eq!(e(""), 1);
    assert_eq!(e("a"), 1);
    assert_eq!(e("ab"), 3);
    assert_eq!(e("a|b"), 3);
    assert_eq!(e("(a)"), 2);
    assert_eq!(e("(?:a)"), 1);
    assert_eq!(e("(?=a)"), 2);
    assert_eq!(e("a{3}"), 4);
    assert_eq!(e("a{0}"), 2);
    assert_eq!(e("a{2,5}"), 6);
    assert_eq!(e("a{4,}"), 5);
    assert_eq!(e("a*"), 2);
    assert_eq!(e("a+"), 2);
    assert_eq!(e("(?:ab){10}"), 31);
    // Nesting multiplies.
    assert_eq!(e("(?:a{10}){10}"), 1 + 10 * 11);
    // Empty nodes count.
    assert_eq!(e("(?:){10}"), 11);
    assert_eq!(e("(?:|){10}"), 31);
}

#[test]
fn expanded_size_limit() {
    let refused = |p: &str| {
        let e = err(p);
        assert_eq!(
            e.kind(),
            ErrorKind::ExpandedSizeTooLarge { max: 100_000 },
            "{p:?}"
        );
        assert!(e.kind().is_limit());
        e
    };
    // `a{1000}{1000}` is a syntax error (a quantifier cannot follow a
    // quantifier); the group form is the one E refuses.
    assert_eq!(err("a{1000}{1000}").kind(), ErrorKind::NothingToRepeat);
    let e = refused("(?:a{1000}){1000}");
    assert_eq!(e.span(), 0..17);
    // Exactly at the cap, and one past it.
    assert_eq!(ir("(?:){99999}").expanded_size, 100_000);
    refused("(?:){100000}");
    assert_eq!(ir("a{99999}").expanded_size, 100_000);
    refused("a{100000}");
    assert_eq!(ir("(?:a{99}){999}").expanded_size, 1 + 999 * 100);
    refused("(?:a{99}){1000}");
    // Empty sub-expressions repeated are not free (CVE-2022-24713).
    refused("(?:){4294967295}");
    refused("(?:(?:){65536}){65536}");
    refused("(?:|){50000}");
    // Huge counts, whatever their digits, do not overflow.
    refused("a{99999999999999999999}");
    refused("a{0,99999999999999999999}");
    refused("a{99999999999999999999,}");
    refused("((((a{1000}){1000}){1000}){1000}){1000}");
    // Unbounded loops count their minimum.
    assert_eq!(ir("a{99998,}").expanded_size, 99_999);
    refused("a{100000,}");
    // The limit is an option.
    let mut o = Options::new();
    o.max_expanded_size = 3;
    assert!(lower_with("ab", &o).is_ok());
    assert!(lower_with("abc", &o).is_err());
    o.max_expanded_size = u32::MAX;
    assert_eq!(
        lower_with("(?:a{65535}){65535}", &o).unwrap().expanded_size,
        1 + 65_535 * 65_536
    );
    assert!(lower_with("(?:a{65536}){65536}", &o).is_err());
    // A long flat pattern is refused by E, not by length.
    let long = "a".repeat(1 << 20);
    assert_eq!(
        lower_with(&long, &Options::default()).unwrap_err().kind(),
        ErrorKind::ExpandedSizeTooLarge { max: 100_000 }
    );
}

#[test]
fn lookaround_limit() {
    let looks = |n: usize| "(?=a)".repeat(n);
    assert_eq!(ir(&looks(64)).lookarounds, 64);
    let e = err(&looks(65));
    assert_eq!(e.kind(), ErrorKind::TooManyLookarounds { max: 64 });
    assert_eq!(e.span(), 320..325);
    // Copies made by a counted repetition share one lookaround.
    let r = ir("(?:(?!x).){100}");
    assert_eq!(r.lookarounds, 1);
    // Nested ones count each.
    assert_eq!(ir("(?=(?=(?<!a)))").lookarounds, 3);
    let mut o = Options::new();
    o.max_lookarounds = 0;
    assert!(lower_with("(?=a)", &o).is_err());
    assert!(lower_with("a", &o).is_ok());
}

#[test]
fn properties() {
    // `\p{...}` is the property's scalar values, `\P{...}` the rest.
    assert_eq!(set_of(r"\p{ASCII}"), vec![(0, 0x7F)]);
    assert_eq!(set_of(r"\P{ASCII}"), complement(&[(0, 0x7F)]));
    assert_eq!(set_of(r"\p{Any}"), ALL);
    assert!(set_of(r"\P{Any}").is_empty());
    // Surrogates are in no set: Cs is empty, and its complement is all.
    assert!(set_of(r"\p{Cs}").is_empty());
    assert_eq!(set_of(r"\P{gc=Surrogate}"), ALL);
    assert_eq!(set_of(r"\p{Nd}"), set_of(r"\p{digit}"));
    assert!(set_of(r"\p{Nd}").len() > 60);
    // Zs, as `\s` holds it.
    let zs = set_of(r"\p{Zs}");
    assert_eq!(zs.iter().map(|&(a, b)| b - a + 1).sum::<u32>(), 17);
    assert!(CodePointSet::from_ranges(set::SPACE)
        .intersection(&CodePointSet::from_ranges(&zs))
        .ranges()
        .eq(&zs[..]));
    // In classes, with other items, negated or not.
    let s = set_of(r"[\p{Lu}\d]");
    assert!(CodePointSet::from_ranges(&s).contains(u32::from('Q')));
    assert!(CodePointSet::from_ranges(&s).contains(u32::from('7')));
    assert!(!CodePointSet::from_ranges(&s).contains(u32::from('q')));
    assert_eq!(set_of(r"[^\P{Lu}]"), set_of(r"\p{Lu}"));
    assert_eq!(set_of(r"[\p{L}\P{L}]"), ALL);
    // A group is the union of its categories.
    let l = CodePointSet::from_ranges(&set_of(r"\p{L}"));
    let mut u = CodePointSet::new();
    for c in ["Lu", "Ll", "Lt", "Lm", "Lo"] {
        u = u.union(&CodePointSet::from_ranges(&set_of(&format!("\\p{{{c}}}"))));
    }
    assert_eq!(l, u);
    // Script_Extensions holds Script's code points but those
    // ScriptExtensions.txt lists elsewhere, and those it lists here:
    // U+0951 is Inherited by Script and Devanagari among others by
    // Script_Extensions.
    let has = |p: &str, c: u32| CodePointSet::from_ranges(&set_of(p)).contains(c);
    assert!(has(r"\p{sc=Zinh}", 0x951) && !has(r"\p{scx=Zinh}", 0x951));
    assert!(has(r"\p{scx=Deva}", 0x951) && !has(r"\p{sc=Deva}", 0x951));
    assert!(has(r"\p{scx=Latn}", u32::from('a')) && has(r"\p{sc=Latn}", u32::from('a')));
    // A class that repeats escapes costs each distinct one once: 100,000
    // copies of `\p{L}` (500,000 bytes of pattern) lower to its set.
    let many = format!("[{}\\P{{L}}\\w]", r"\p{L}".repeat(100_000));
    assert_eq!(set_of(&many), ALL);
    let many = format!("[{}]", r"\p{L}\w".repeat(50_000));
    assert_eq!(
        CodePointSet::from_ranges(&set_of(&many)),
        CodePointSet::from_ranges(&set_of(r"\p{L}")).union(&CodePointSet::from_ranges(set::WORD))
    );
}

/// Under `i` every set is closed under simple case folding, a negated class
/// complemented after its closure; `\w` and `\W` read WordCharacters, and
/// `\b` and `\B` become their `i` forms.
#[test]
fn ignore_case() {
    let mut i = Options::new();
    i.ignore_case = true;
    let k = vec![(0x4B, 0x4B), (0x6B, 0x6B), (0x212A, 0x212A)];
    assert_eq!(set_of("(?i:k)"), k);
    assert_eq!(set_with("K", &i), k);
    assert_eq!(set_with("\\u212A", &i), k);
    assert_eq!(set_with("[k]", &i), k);
    // The complement after the closure: `[^k]` refuses K and U+212A.
    assert_eq!(set_of("(?i:[^k])"), complement(&k));
    assert_eq!(set_with("[^K]", &i), complement(&k));
    // Removing `i` again, and characters with no case.
    assert_eq!(set_with("(?-i:k)", &i), vec![(0x6B, 0x6B)]);
    assert_eq!(set_of("(?i:1)"), vec![(0x31, 0x31)]);
    assert_eq!(set_with("[^1]", &i), complement(&[(0x31, 0x31)]));
    // ß: no simple folding to "ss", but U+1E9E (LATIN CAPITAL LETTER SHARP
    // S) has an S mapping to it.
    let sharp = CodePointSet::from_ranges(&set_of("(?i:\u{DF})"));
    assert!(sharp.contains(0xDF) && sharp.contains(0x1E9E) && !sharp.contains(u32::from('s')));
    // \w is WordCharacters, which under `i` holds U+017F and U+212A, and
    // \W its complement.
    assert_eq!(set_of(r"(?i:\w)"), set::WORD_IGNORE_CASE);
    assert_eq!(set_of(r"(?i:\W)"), complement(set::WORD_IGNORE_CASE));
    assert_eq!(set_of(r"(?i:[^\W])"), set::WORD_IGNORE_CASE);
    assert_eq!(set_with(r"[\w]", &i), set::WORD_IGNORE_CASE);
    // Properties are closed too: \P{Lu} holds the lower case letters,
    // whose upper case partners join them.
    let not_lu = CodePointSet::from_ranges(&set_of(r"(?i:\P{Lu})"));
    assert!(not_lu.contains(u32::from('A')));
    let lower = CodePointSet::from_ranges(&set_of(r"(?i:\p{Ll})"));
    assert!(lower.contains(u32::from('A')) && lower.contains(0x212A));
    // The assertions.
    let assert_of = |p: &str, o: &Options| match root(&lower_with(p, o).unwrap()) {
        IrKind::Assert(a) => a,
        k => panic!("{p:?}: {k:?}"),
    };
    let d = Options::default();
    assert_eq!(assert_of(r"(?i:\b)", &d), Assertion::WordBoundaryIgnoreCase);
    assert_eq!(assert_of(r"\B", &i), Assertion::NotWordBoundaryIgnoreCase);
    assert_eq!(assert_of(r"(?-i:\b)", &i), Assertion::WordBoundary);
    // Only lookarounds and backreferences wait for a later stage now.
    assert!(ir("(?i-m:a)").class == PatternClass::Regular);
    assert_eq!(
        lower_with("a{", &i).unwrap_err().kind(),
        ErrorKind::AnnexB(crate::AnnexB::LoneBrace)
    );
}

/// Deep nesting lowers without recursion.
#[test]
fn deep_nesting_lowers() {
    let mut o = Options::new();
    o.max_nesting_depth = u32::MAX;
    o.max_groups = u32::MAX;
    o.max_expanded_size = u32::MAX;
    let d = 200_000;
    let p = format!("{}a{}", "(".repeat(d), ")".repeat(d));
    let r = lower_with(&p, &o).unwrap();
    assert_eq!(r.expanded_size, 200_001);
    let p = format!("{}a{}", "(?:".repeat(d), ")*".repeat(d));
    let r = lower_with(&p, &o).unwrap();
    assert_eq!(r.expanded_size, 400_001 - d as u32);
    let p = format!("{}a{}", "(?=".repeat(d), ")".repeat(d));
    o.max_lookarounds = u32::MAX;
    assert_eq!(lower_with(&p, &o).unwrap().lookarounds, d as u32);
}

/// Lowering keeps a running lower bound on E, the sizes of the subtrees
/// whose parents are not built yet, and refuses as soon as it passes the
/// limit: a flat list over it is refused at the child that passes it, not
/// at the list once every child is built.
#[test]
fn expanded_size_refused_at_the_child_that_passes_it() {
    let max = ErrorKind::ExpandedSizeTooLarge { max: 100_000 };
    // Each alternative is within the limit; the second takes the sum past.
    let p = "(?:a{60000}|b{60000}|c{60000})";
    let e = err(p);
    assert_eq!(e.kind(), max);
    assert_eq!(e.span(), 12..20, "the second alternative, `b{{60000}}`");
    // The same in a concatenation, and nested inside a group.
    let e = err("x(a{50000})(b{50000})");
    assert_eq!(e.kind(), max);
    assert_eq!(e.span(), 12..20);
    // At the limit exactly: accepted.
    let r = ir("(?:a{49998}|b{49999})");
    assert_eq!(r.expanded_size, 100_000);
    r.check_invariants(21);
}

/// The intervals of all the sets together have a limit of their own,
/// since E counts a set as 1 however many intervals it has.
#[test]
fn set_ranges_limit() {
    let mut o = Options::new();
    assert_eq!(o.max_set_ranges, 1 << 20);
    o.max_set_ranges = 5;
    // `.` is five intervals, `[ace]` three, a literal one.
    lower_with(".", &o).unwrap();
    lower_with("[ace][gi]", &o).unwrap();
    let e = lower_with("[ace][gik]", &o).unwrap_err();
    assert_eq!(e.kind(), ErrorKind::TooManySetRanges { max: 5 });
    assert!(e.kind().is_limit());
    assert_eq!(e.span(), 5..10);
    assert!(format!("{e}").contains("max_set_ranges"));
    // A repetition does not copy its body's sets.
    let r = lower_with("(?:[ace]){1000}x", &o).unwrap();
    assert_eq!(r.ranges.len(), 4);
    // An empty set holds no interval.
    lower_with("[ace][gi][]\\uD800", &o).unwrap();

    // The review's shape: a class of alternating code points, ~2.6x10^5
    // intervals in 1 MiB, repeated 99,999 times, has E = 100,000; its
    // intervals are counted once.
    let mut class = String::from("[");
    let mut cp = 0x800; // three-byte characters
    while class.len() + 4 < 1 << 20 {
        if let Some(c) = char::from_u32(cp) {
            class.push(c);
        }
        cp += 2;
    }
    class.push(']');
    let n = class.chars().count() - 2;
    let p = format!("(?:{class}){{99999}}");
    let mut big = Options::new();
    big.max_pattern_len = 2 << 20;
    let r = lower_with(&p, &big).unwrap();
    assert_eq!(r.expanded_size, 100_000);
    assert_eq!(r.ranges.len(), n);
    assert!(n > 250_000, "{n}");
    // Five such classes pass the default limit of 1,048,576 intervals.
    big.max_pattern_len = 8 << 20;
    let e = lower_with(&class.repeat(5), &big).unwrap_err();
    assert_eq!(e.kind(), ErrorKind::TooManySetRanges { max: 1 << 20 });
    // Equal sets share one slot, but each node still counts its intervals,
    // since the later stages read a set once per node that holds it.
    big.max_set_ranges = u32::MAX;
    assert_eq!(lower_with(&class.repeat(5), &big).unwrap().ranges.len(), n);
}

/// Every IR keeps its invariants, on the patterns of every test above.
#[test]
fn invariants_hold() {
    for p in [
        "",
        "a",
        "a|b|",
        "(a)(?:b)(?<n>c)\\1\\k<n>",
        "[^\\W\\d][a-z]{2,}?",
        "(?=a(?!b))(?<=c)(?<!d)",
        "(?:(?:a{3}){2}|b*)+c?",
        "^(?m:^x$)$\\b\\B",
        "(?s:.)(?-s:.).",
        "(?:(?<a>x)|(?<a>y))\\k<a>",
        "\\uD800[\\uD800-\\uDFFF][^\\uD800]",
        "(?i:[\\s\\S][\\S\\s].)[\\s\\S]a(?i:a)a\\p{L}[\\p{L}](?i:\\p{L})",
        "(a)(?i:\\1(?-i:\\1))",
    ] {
        ir(p).check_invariants(p.len());
    }
}

/// BackreferenceMatcher (§22.2.2.7.2) canonicalizes under the flags in
/// force at the reference, whatever they were at the group: `^(a)(?i:\1)$`
/// matches `aA`, `^(a)\1$` does not, so the two must lower differently.
#[test]
fn backreferences_carry_ignore_case() {
    let refs = |p: &str, o: &Options| -> Vec<bool> {
        let r = lower_with(p, o).unwrap_or_else(|e| panic!("{p:?}: {e}"));
        r.check_invariants(p.len());
        r.nodes
            .iter()
            .filter_map(|n| match n.kind {
                IrKind::Backref { ignore_case, .. } => Some(ignore_case),
                _ => None,
            })
            .collect()
    };
    let d = Options::new();
    let mut i = Options::new();
    i.ignore_case = true;
    assert_eq!(refs("^(a)(?i:\\1)$", &d), [true]);
    assert_eq!(refs("^(a)\\1$", &d), [false]);
    // The flags at the group do not count.
    assert_eq!(refs("^(?i:(a))\\1$", &d), [false]);
    assert_eq!(refs("^(a)\\1$", &i), [true]);
    assert_eq!(refs("^(a)(?-i:\\1)\\1$", &i), [false, true]);
    // Named references alike.
    assert_eq!(refs("(?<n>a)(?i:\\k<n>)\\k<n>", &d), [true, false]);
}

/// The work of building the sets is counted and memoised (the review of
/// stage E5): under `i`, closing a wide set visits the whole folding table,
/// and a class's escapes are decoded and copied before they merge, none of
/// which the set's own intervals show. Repeats share the first one's slot
/// and cost nothing more; what is built is counted against
/// `max_set_ranges`.
#[test]
fn set_work_is_counted_and_memoised() {
    // (a) 99,990 `.` under `(?i:` (100 KB, E = 99,991): one closure.
    let p = format!("(?i:{})", ".".repeat(99_990));
    let start = std::time::Instant::now();
    let r = ir(&p);
    let lowered = start.elapsed();
    assert!(r.set_work < 4_000, "{}", r.set_work);
    assert_eq!(r.ranges.len(), 5, "one slot for every `.`");
    r.check_invariants(p.len());
    let start = std::time::Instant::now();
    crate::Regex::new(&p).unwrap();
    let compiled = start.elapsed();
    std::println!(
        "(?i:.{{99990}}) as written out: set work {}, lowered in {lowered:?}, \
         compiled in {compiled:?}",
        r.set_work
    );
    assert!(lowered.as_millis() < 500, "{lowered:?}");
    // The other wide sets, each spelled many times.
    for wide in [r"\W", r"\D", r"\S", r"\p{Any}", r"\P{ASCII}", r"[\s\S]"] {
        let p = format!("(?i:{})", wide.repeat(10_000));
        let r = ir(&p);
        assert!(r.set_work < 4_000, "{wide}: {}", r.set_work);
        r.check_invariants(p.len());
    }
    // Different spellings of one set before closure are closed once.
    let one = ir(r"(?i:[\s\S])").set_work;
    let r = ir(r"(?i:[\s\S][\S\s][\S\sa]\p{Any})");
    assert_eq!(r.ranges.len(), 2);
    assert!(r.set_work < one + 100, "{} against {one}", r.set_work);

    // (b) 80,000 copies of `[\p{L}\P{L}]` (1,040,000 bytes): L decoded
    // once, its complement taken once, the class built once.
    let p = r"[\p{L}\P{L}]".repeat(80_000);
    let start = std::time::Instant::now();
    let r = ir(&p);
    let lowered = start.elapsed();
    assert!(r.set_work < 10_000, "{}", r.set_work);
    assert_eq!(r.ranges, ALL);
    std::println!(
        "[\\p{{L}}\\P{{L}}] x 80,000: set work {}, lowered in {lowered:?}",
        r.set_work
    );
    assert!(lowered.as_millis() < 500, "{lowered:?}");
    // Its parts, each once: the leaves of L decoded, then copied into the
    // class with L's complement.
    let l = ir(r"\p{L}").ranges.len() as u64;
    assert!(r.set_work >= 3 * l, "{} against L's {l}", r.set_work);

    // The work is charged against `max_set_ranges`, so a set with few
    // intervals is refused when building it takes more than the limit:
    // closing `.` visits about 3,000 folding entries for 5 intervals.
    let mut o = Options::new();
    o.max_set_ranges = 1_000;
    lower_with(".", &o).unwrap();
    let e = lower_with("(?i:.)", &o).unwrap_err();
    assert_eq!(e.kind(), ErrorKind::TooManySetRanges { max: 1_000 });
    assert_eq!(e.span(), 4..5);
    // As is a class whose escapes decode to more: L has about 1,950
    // intervals before it merges into 2.
    let e = lower_with(r"[\p{L}\P{L}]", &o).unwrap_err();
    assert_eq!(e.kind(), ErrorKind::TooManySetRanges { max: 1_000 });
    // Distinct wide sets under `i` each cost a closure, and are refused
    // once their work passes the default limit: about 3,000 entries each.
    let mut p = String::from("(?i:");
    for c in 0..400u32 {
        p.push_str(&format!("[\\u{{0}}-\\u{{{:X}}}]", 0x10_FE00 + c));
    }
    p.push(')');
    let e = err(&p);
    assert_eq!(e.kind(), ErrorKind::TooManySetRanges { max: 1 << 20 });
}
