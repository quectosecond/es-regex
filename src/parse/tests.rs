//! The parser against the grammar of ECMA-262 2026 §22.2.1 under `u`: each
//! production, each early error, each form only Annex B allows, the spans,
//! and the limits.

use super::*;
use alloc::format;
use alloc::string::ToString;
use alloc::vec;

fn opts() -> Options {
    Options::default()
}

// Escape texts, built from pieces so that the source holds a backslash, a
// `u` and the hex digits, never a decoded character: backslash-u-0041
// (A, a HexNonSurrogate) and the surrogate pair backslash-u-D83D
// backslash-u-DE00 (U+1F600).
const HEX_A: &str = concat!("\\", "u0041");
const PAIR: &str = concat!("\\", "uD83D", "\\", "uDE00");

fn ok(p: &str) -> Ast {
    parse(p, &opts()).unwrap_or_else(|e| panic!("{p:?} refused: {e}"))
}

fn err(p: &str) -> Error {
    match parse(p, &opts()) {
        Ok(_) => panic!("{p:?} accepted"),
        Err(e) => e,
    }
}

fn kind(p: &str) -> ErrorKind {
    err(p).kind()
}

fn root(a: &Ast) -> NodeKind {
    a.nodes[a.root as usize].kind
}

/// The code points of a pattern that is a sequence of characters.
fn chars(p: &str) -> Vec<u32> {
    let a = ok(p);
    let ids: Vec<NodeId> = match root(&a) {
        NodeKind::Concat { first, len } => a.list(first, len).to_vec(),
        _ => vec![a.root],
    };
    ids.iter()
        .map(|&i| match a.nodes[i as usize].kind {
            NodeKind::Char(c) => c,
            k => panic!("{p:?}: not a character: {k:?}"),
        })
        .collect()
}

/// The items of a pattern that is one class.
fn class(p: &str) -> (bool, Vec<ClassItem>) {
    let a = ok(p);
    match root(&a) {
        NodeKind::Class {
            negated,
            first,
            len,
        } => (negated, a.items(first, len).to_vec()),
        k => panic!("{p:?}: not a class: {k:?}"),
    }
}

#[test]
fn accepts_every_production() {
    for p in [
        // Disjunction, Alternative (empty ones too).
        "",
        "a",
        "ab",
        "a|b",
        "|",
        "a|",
        "|a",
        "a||b",
        "(|)",
        "(?:)",
        // Assertions.
        "^",
        "$",
        "^a$",
        r"\b",
        r"\B",
        "(?=a)",
        "(?!a)",
        "(?<=a)",
        "(?<!a)",
        "(?=)",
        // Quantifiers, greedy and lazy.
        "a*",
        "a+",
        "a?",
        "a*?",
        "a+?",
        "a??",
        "a{2}",
        "a{2,}",
        "a{2,3}",
        "a{2}?",
        "a{0}",
        "a{0,0}",
        "a{00,01}",
        "(ab)*",
        "[a]+",
        ".?",
        r"\d{3}",
        r"\1*(a)",
        // Atoms.
        ".",
        "-",
        "/",
        ",",
        "=",
        "!",
        ":",
        "<",
        ">",
        "'",
        "\"",
        "#",
        "&",
        "~",
        "`",
        "@",
        " ",
        "\n",
        "\u{2028}",
        "é",
        "😀",
        "\u{0}",
        // Groups.
        "(a)",
        "(?:a)",
        "(?<n>a)",
        "((a))",
        "(?<a1>a)(?<b_$>b)",
        // Modifiers (ES2025).
        "(?i:a)",
        "(?m:a)",
        "(?s:a)",
        "(?ims:a)",
        "(?-i:a)",
        "(?-ims:a)",
        "(?i-m:a)",
        "(?ms-i:a)",
        "(?ims-:a)",
        "(?s-m:)",
        // Escapes.
        r"\f\n\r\t\v",
        r"\cA\cz\cM",
        r"\0",
        r"\0a",
        r"\x41",
        r"\xfF",
        HEX_A,
        r"\u{41}",
        r"\u{0}",
        r"\u{10FFFF}",
        r"\u{000000000041}",
        PAIR,
        r"\uD800",
        r"\uDC00",
        r"\^\$\\\.\*\+\?\(\)\[\]\{\}\|\/",
        r"\d\D\s\S\w\W",
        r"\p{L}",
        r"\P{L}",
        r"\p{gc=Lu}",
        r"\p{Script=Latin}",
        r"\p{Cased_Letter}",
        r"\p{ASCII}",
        // Backreferences, forward ones included.
        r"(a)\1",
        r"\1(a)",
        r"(?<n>a)\k<n>",
        r"\k<n>(?<n>a)",
        r"(a)(b)(c)(d)(e)(f)(g)(h)\8",
        // Classes.
        "[]",
        "[^]",
        "[a]",
        "[^a]",
        "[abc]",
        "[a-z]",
        "[a-a]",
        "[-]",
        "[a-]",
        "[-a]",
        "[--a]",
        "[a-b-c]",
        "[\\d-]",
        "[-\\d]",
        "[\\d\\s]",
        "[\\b]",
        "[\\-]",
        "[[]",
        "[(]",
        "[)]",
        "[{]",
        "[}]",
        "[|]",
        "[.]",
        "[*]",
        "[$^]",
        "[\\]]",
        "[\\^]",
        "[\\/]",
        "[\\0]",
        "[\\cA]",
        "[\\x41-\\x5A]",
        "[\\u{1F600}-\\u{1F64F}]",
        "[\\uD83D\\uDE00-\\uD83D\\uDE4F]",
        "[😀-😏]",
        "[\\p{L}\\P{N}]",
        "[^\\D]",
    ] {
        ok(p);
    }
}

#[test]
fn grammar_errors() {
    for (p, k) in [
        ("\\", ErrorKind::TrailingBackslash),
        ("a\\", ErrorKind::TrailingBackslash),
        ("[\\", ErrorKind::TrailingBackslash),
        ("(", ErrorKind::UnclosedGroup),
        ("(a", ErrorKind::UnclosedGroup),
        ("(?:a", ErrorKind::UnclosedGroup),
        ("(?=a", ErrorKind::UnclosedGroup),
        ("((a)", ErrorKind::UnclosedGroup),
        (")", ErrorKind::UnmatchedCloseParen),
        ("a)", ErrorKind::UnmatchedCloseParen),
        ("(a))", ErrorKind::UnmatchedCloseParen),
        ("[", ErrorKind::UnclosedClass),
        ("[a", ErrorKind::UnclosedClass),
        ("[a-", ErrorKind::UnclosedClass),
        ("[^", ErrorKind::UnclosedClass),
        ("*", ErrorKind::NothingToRepeat),
        ("+a", ErrorKind::NothingToRepeat),
        ("?", ErrorKind::NothingToRepeat),
        ("a|*", ErrorKind::NothingToRepeat),
        ("(*)", ErrorKind::NothingToRepeat),
        ("a**", ErrorKind::NothingToRepeat),
        ("a*+", ErrorKind::NothingToRepeat),
        ("a???", ErrorKind::NothingToRepeat),
        ("{1}", ErrorKind::NothingToRepeat),
        ("{2,}", ErrorKind::NothingToRepeat),
        ("{2,3}", ErrorKind::NothingToRepeat),
        ("a{1}{2}", ErrorKind::NothingToRepeat),
        ("a{1000}{1000}", ErrorKind::NothingToRepeat),
        ("^*", ErrorKind::QuantifiedAssertion),
        ("$+", ErrorKind::QuantifiedAssertion),
        ("\\b?", ErrorKind::QuantifiedAssertion),
        ("\\B{2}", ErrorKind::QuantifiedAssertion),
        ("(?<=a)*", ErrorKind::QuantifiedAssertion),
        ("(?<!a){2,3}", ErrorKind::QuantifiedAssertion),
        ("(?", ErrorKind::InvalidGroup),
        ("(?a)", ErrorKind::InvalidGroup),
        ("(?i)", ErrorKind::InvalidGroup),
        ("(?i-)", ErrorKind::InvalidGroup),
        ("(?-s)", ErrorKind::InvalidGroup),
        ("(?ms-i)", ErrorKind::InvalidGroup),
        ("(?x:a)", ErrorKind::InvalidGroup),
        ("(?I:a)", ErrorKind::InvalidGroup),
        ("(?ig:a)", ErrorKind::InvalidGroup),
        ("(?i--m:a)", ErrorKind::InvalidGroup),
        ("(?i-m-s:a)", ErrorKind::InvalidGroup),
        ("(?\\u0069:a)", ErrorKind::InvalidGroup),
        ("(?ſ:a)", ErrorKind::InvalidGroup),
        ("(?<", ErrorKind::InvalidGroupName),
        ("(?<>a)", ErrorKind::InvalidGroupName),
        ("(?<a", ErrorKind::InvalidGroupName),
        ("(?<aa)", ErrorKind::InvalidGroupName),
        ("(?<1a>a)", ErrorKind::InvalidGroupName),
        ("(?<a-b>a)", ErrorKind::InvalidGroupName),
        ("(?<a:>a)", ErrorKind::InvalidGroupName),
        ("(?<:a>a)", ErrorKind::InvalidGroupName),
        ("(?<a\\>.)", ErrorKind::InvalidGroupName),
        ("(?<\\>.)", ErrorKind::InvalidGroupName),
        ("(?<a\\x41>a)", ErrorKind::InvalidGroupName),
        ("(?<a\\u{110000}>.)", ErrorKind::InvalidGroupName),
        ("(?<a\\uD801>.)", ErrorKind::InvalidGroupName),
        ("(?<a\\uDCA4>.)", ErrorKind::InvalidGroupName),
        ("(?<\\u0031>a)", ErrorKind::InvalidGroupName),
        ("(?<\\u200C>a)", ErrorKind::InvalidGroupName),
        // With a named group in the pattern; without one these are Annex B
        // forms (B.1.2.9).
        ("(?<a>.)\\k<", ErrorKind::InvalidGroupName),
        ("(?<a>.)\\k<>", ErrorKind::InvalidGroupName),
        ("(?<a>.)\\k<a", ErrorKind::InvalidGroupName),
        ("\\k<1>(?<a>.)", ErrorKind::InvalidGroupName),
        ("\\p{", ErrorKind::InvalidPropertyEscape),
        ("\\p{}", ErrorKind::InvalidPropertyEscape),
        ("\\p{=}", ErrorKind::InvalidPropertyEscape),
        ("\\p{=L}", ErrorKind::InvalidPropertyEscape),
        ("\\p{gc=}", ErrorKind::InvalidPropertyEscape),
        ("\\p{L", ErrorKind::InvalidPropertyEscape),
        ("\\p{ L }", ErrorKind::InvalidPropertyEscape),
        ("\\p{gc:L}", ErrorKind::InvalidPropertyEscape),
        ("\\p{^L}", ErrorKind::InvalidPropertyEscape),
        ("\\p{a-b}", ErrorKind::InvalidPropertyEscape),
        ("\\p{a1=b}", ErrorKind::InvalidPropertyEscape),
        ("\\p{a=b=c}", ErrorKind::InvalidPropertyEscape),
        ("[\\p{}]", ErrorKind::InvalidPropertyEscape),
    ] {
        assert_eq!(kind(p), k, "{p:?}");
    }
}

#[test]
fn early_errors() {
    for (p, k) in [
        // QuantifierPrefix :: { DecimalDigits , DecimalDigits }.
        ("a{2,1}", ErrorKind::QuantifierOutOfOrder),
        ("a{0100,99}", ErrorKind::QuantifierOutOfOrder),
        (
            "a{99999999999999999999999,99999999999999999999998}",
            ErrorKind::QuantifierOutOfOrder,
        ),
        ("a{18446744073709551616,1}", ErrorKind::QuantifierOutOfOrder),
        // NonemptyClassRanges.
        ("[z-a]", ErrorKind::RangeOutOfOrder),
        ("[a--]", ErrorKind::RangeOutOfOrder),
        ("[\\u{1F600}-\\u{1F5FF}]", ErrorKind::RangeOutOfOrder),
        ("[a-\\b]", ErrorKind::RangeOutOfOrder),
        // Modifiers.
        ("(?ii:a)", ErrorKind::ModifierRepeated),
        ("(?imsi:a)", ErrorKind::ModifierRepeated),
        ("(?-ii:a)", ErrorKind::ModifierRepeated),
        ("(?ii-:a)", ErrorKind::ModifierRepeated),
        ("(?i-i:a)", ErrorKind::ModifierAddedAndRemoved),
        ("(?m-ims:a)", ErrorKind::ModifierAddedAndRemoved),
        ("(?ims-m:a)", ErrorKind::ModifierAddedAndRemoved),
        ("(?-:a)", ErrorKind::ModifiersEmpty),
        // Group names.
        ("(?<a>a)(?<a>a)", ErrorKind::DuplicateGroupName),
        ("(?<a>a)(?<b>b)(?<a>a)", ErrorKind::DuplicateGroupName),
        ("(?<a>(?<a>a))", ErrorKind::DuplicateGroupName),
        ("(?:(?<a>x)|y)(?<a>z)", ErrorKind::DuplicateGroupName),
        ("(?<a>x)|(?<a>y)(?<a>z)", ErrorKind::DuplicateGroupName),
        ("((?<a>1)|(?<a>2))(?<a>3)", ErrorKind::DuplicateGroupName),
        ("(?<a>x)*(?<a>y)", ErrorKind::DuplicateGroupName),
        ("(?=(?<a>x))(?<a>y)", ErrorKind::DuplicateGroupName),
        ("(?<a>x)(?<\\u0061>y)", ErrorKind::DuplicateGroupName),
        ("(?<a>.)\\k<b>", ErrorKind::UndefinedGroupName),
        ("(?<ab>a)\\k<a>", ErrorKind::UndefinedGroupName),
        ("(?<a>a)\\k<ab>", ErrorKind::UndefinedGroupName),
        ("\\k<a>(?<ab>a)", ErrorKind::UndefinedGroupName),
        // `\k` in a pattern with a named group: an error with or without
        // `u`, since Annex B then parses with NamedCaptureGroups (B.1.2.9).
        ("(?<a>.)\\k", ErrorKind::KWithoutGroupName),
        ("(?<a>.)\\ka", ErrorKind::KWithoutGroupName),
        ("(?<a>.)[\\k]", ErrorKind::KWithoutGroupName),
        ("\\k(?<a>.)", ErrorKind::KWithoutGroupName),
        ("[\\k](?<a>.)", ErrorKind::KWithoutGroupName),
        ("(?<a>.)|\\k", ErrorKind::KWithoutGroupName),
        // Property escapes: the name of `name=value` must be one of Table
        // 64's, exactly as spelled.
        ("\\p{Foo=Bar}", ErrorKind::UnknownPropertyName),
        ("\\P{Foo=Bar}", ErrorKind::UnknownPropertyName),
        ("[\\p{Foo=Bar}]", ErrorKind::UnknownPropertyName),
        ("\\p{general_category=Lu}", ErrorKind::UnknownPropertyName),
        ("\\p{GC=Lu}", ErrorKind::UnknownPropertyName),
        ("\\p{Scx=Latn}", ErrorKind::UnknownPropertyName),
        (
            "\\p{script_extensions=Latn}",
            ErrorKind::UnknownPropertyName,
        ),
        ("\\p{ASCII=Y}", ErrorKind::UnknownPropertyName),
        ("\\p{Basic_Emoji=Y}", ErrorKind::UnknownPropertyName),
        // ... and a lone name must not be a property of strings without `v`
        // (Table 66).
        ("\\p{Basic_Emoji}", ErrorKind::PropertyOfStrings),
        ("\\p{Emoji_Keycap_Sequence}", ErrorKind::PropertyOfStrings),
        (
            "\\p{RGI_Emoji_Modifier_Sequence}",
            ErrorKind::PropertyOfStrings,
        ),
        ("\\p{RGI_Emoji_Flag_Sequence}", ErrorKind::PropertyOfStrings),
        ("\\p{RGI_Emoji_Tag_Sequence}", ErrorKind::PropertyOfStrings),
        ("\\p{RGI_Emoji_ZWJ_Sequence}", ErrorKind::PropertyOfStrings),
        ("\\p{RGI_Emoji}", ErrorKind::PropertyOfStrings),
        ("\\P{RGI_Emoji}", ErrorKind::PropertyOfStrings),
        ("[\\p{RGI_Emoji}]", ErrorKind::PropertyOfStrings),
        ("[^\\P{Basic_Emoji}]", ErrorKind::PropertyOfStrings),
        // ... and the value, or the lone name, must be one ECMA-262 accepts,
        // spelled exactly as in PropertyValueAliases.txt and Table 65.
        ("\\p{gc=NoSuchValue}", ErrorKind::UnknownPropertyValue),
        ("\\p{UnknownProperty}", ErrorKind::UnknownPropertyValue),
        ("\\p{RGI_Emoji_Extra}", ErrorKind::UnknownPropertyValue),
        ("\\p{rgi_emoji}", ErrorKind::UnknownPropertyValue),
        ("\\p{L_1}", ErrorKind::UnknownPropertyValue),
        ("\\p{lu}", ErrorKind::UnknownPropertyValue),
        ("\\p{Uppercase_letter}", ErrorKind::UnknownPropertyValue),
        ("\\p{IsLu}", ErrorKind::UnknownPropertyValue),
        ("\\p{gc=uppercaseletter}", ErrorKind::UnknownPropertyValue),
        ("\\p{Script=latin}", ErrorKind::UnknownPropertyValue),
        ("\\p{sc=Latin_}", ErrorKind::UnknownPropertyValue),
        ("\\p{scx=Zzz}", ErrorKind::UnknownPropertyValue),
        // A script is no lone name, a category no script, a binary property
        // no value of either.
        ("\\p{Latin}", ErrorKind::UnknownPropertyValue),
        ("\\p{Script=Lu}", ErrorKind::UnknownPropertyValue),
        ("\\p{gc=Alphabetic}", ErrorKind::UnknownPropertyValue),
        // `WSpace` is White_Space's alias in PropertyAliases.txt but not in
        // Table 65; properties outside the table are refused, binary or not.
        ("\\p{WSpace}", ErrorKind::UnknownPropertyValue),
        ("\\p{Hyphen}", ErrorKind::UnknownPropertyValue),
        ("\\p{Other_Alphabetic}", ErrorKind::UnknownPropertyValue),
        ("\\p{InCB}", ErrorKind::UnknownPropertyValue),
        ("[\\P{Nope}]", ErrorKind::UnknownPropertyValue),
    ] {
        let e = err(p);
        assert_eq!(e.kind(), k, "{p:?}");
        // Errors with or without `u`: the message must not say otherwise.
        let msg = format!("{e}");
        assert!(!msg.contains("only without the u flag"), "{p:?}: {msg}");
        assert!(!e.kind().is_annex_b() && !e.kind().is_backreference() && !e.kind().is_limit());
    }
    // The spans: the whole escape.
    assert_eq!(err("x\\p{Foo=Bar}y").span(), 1..12);
    assert_eq!(err("x\\p{RGI_Emoji}y").span(), 1..14);
    assert_eq!(err("x\\p{gc=Nope}y").span(), 1..12);
    assert_eq!(err("x[\\P{Nope}]").span(), 2..10);
    assert_eq!(err("(?<a>.)\\ka").span(), 7..9);
    assert_eq!(err("(?<a>.)[\\k]").span(), 8..10);
}

/// Property escapes resolve to the value they name, through every alias,
/// exactly as spelled.
#[test]
fn property_escapes_resolve() {
    use crate::unicode::Property as P;
    let value = |p: &str| {
        let a = ok(p);
        let found = a.nodes.iter().find_map(|n| match n.kind {
            NodeKind::Property(x) => Some(x),
            _ => None,
        });
        found.unwrap_or_else(|| panic!("{p:?}: no property node"))
    };
    let lu = value("\\p{Lu}");
    assert!(matches!(lu.value, P::GeneralCategory(_)) && !lu.negated);
    for p in [
        "\\p{General_Category=Lu}",
        "\\p{gc=Lu}",
        "\\p{gc=Uppercase_Letter}",
        "\\p{Uppercase_Letter}",
    ] {
        assert_eq!(value(p), lu, "{p:?}");
    }
    assert!(value("\\P{Lu}").negated);
    assert!(matches!(value("\\p{L}").value, P::GeneralCategory(30..)));
    assert_eq!(value("\\p{digit}"), value("\\p{Nd}"));
    assert_eq!(value("\\p{punct}"), value("\\p{gc=P}"));
    assert_eq!(value("\\p{Combining_Mark}"), value("\\p{M}"));
    let latn = value("\\p{Script=Latin}");
    assert!(matches!(latn.value, P::Script(_)));
    assert_eq!(value("\\p{sc=Latn}"), latn);
    let scx = value("\\p{scx=Latn}");
    assert!(matches!(scx.value, P::ScriptExtensions(_)));
    assert_eq!(value("\\p{Script_Extensions=Latin}"), scx);
    assert_eq!(value("\\p{sc=Qaac}"), value("\\p{sc=Coptic}"));
    assert_eq!(value("\\p{sc=Zinh}"), value("\\p{Script=Qaai}"));
    let ws = value("\\p{White_Space}");
    assert!(matches!(ws.value, P::Binary(_)));
    assert_eq!(value("\\p{space}"), ws);
    assert_eq!(value("\\p{Alpha}"), value("\\p{Alphabetic}"));
    for p in [
        "\\p{ASCII}",
        "\\p{Any}",
        "\\p{Assigned}",
        "\\p{Emoji}",
        "\\p{ExtPict}",
        "\\p{CWKCF}",
        "\\p{Bidi_M}",
        "[\\P{Any}]",
        "\\p{Script=Katakana_Or_Hiragana}",
    ] {
        ok(p);
    }
}

/// Duplicate names are allowed only where MightBothParticipate is false
/// (ES2025, §22.2.1.4).
#[test]
fn duplicate_names_in_different_alternatives() {
    for p in [
        "(?<a>x)|(?<a>y)",
        "(?<a>x)|(?<a>y)|(?<a>z)",
        "(?:(?<a>x)|(?<a>y))\\k<a>",
        "(?:(?<a>x)|(?<a>y))*",
        "((?<a>x)|(?<b>y))|(?<a>z)",
        "(?<a>x)|(?:(?<b>y)|(?<a>z))",
        "(?<a>x)(?<b>y)|(?<b>z)(?<a>w)",
        "(?<a>a)|(?<a>b)|(?:(?<b>c)|(?<b>d))",
    ] {
        ok(p);
    }
    // `\k<a>` refers to every group of the name, in index order.
    let a = ok("(?:(?<a>x)|(?<b>y)|(?<a>z))\\k<a>");
    let refs: Vec<_> = a
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            NodeKind::NamedBackref { first, len } => {
                Some(a.named(first, len).iter().map(|n| n.1).collect::<Vec<_>>())
            }
            _ => None,
        })
        .collect();
    assert_eq!(refs, vec![vec![1, 3]]);
    assert_eq!(
        a.names,
        vec![
            ("a".to_string(), 1),
            ("a".to_string(), 3),
            ("b".to_string(), 2)
        ]
    );
}

/// Every form Annex B allows only without `u` is an error under `u`, with
/// a message that says so.
#[test]
fn annex_b_forms_are_refused_with_the_reason() {
    use AnnexB as B;
    for (p, form) in [
        ("\\a", B::IdentityEscape),
        ("\\-", B::IdentityEscape),
        ("\\M", B::IdentityEscape),
        ("\\e", B::IdentityEscape),
        ("\\z", B::IdentityEscape),
        ("\\ ", B::IdentityEscape),
        ("\\é", B::IdentityEscape),
        ("\\_", B::IdentityEscape),
        ("[\\a]", B::IdentityEscape),
        ("[\\B]", B::IdentityEscape),
        ("[\\k]", B::IdentityEscape),
        ("[\\8]", B::IdentityEscape),
        ("[\\_]", B::IdentityEscape),
        ("\\c", B::ControlEscape),
        ("\\c0", B::ControlEscape),
        ("\\c_", B::ControlEscape),
        ("[\\c_]", B::ControlEscape),
        ("[\\c1]", B::ControlEscape),
        ("\\00", B::LegacyOctal),
        ("\\01", B::LegacyOctal),
        ("\\07", B::LegacyOctal),
        ("[\\00]", B::LegacyOctal),
        ("[\\1]", B::LegacyOctal),
        ("[\\7]", B::LegacyOctal),
        ("\\1", B::BackreferenceBeyondGroups),
        ("\\8", B::BackreferenceBeyondGroups),
        ("\\9", B::BackreferenceBeyondGroups),
        ("(a)\\2", B::BackreferenceBeyondGroups),
        ("(a)\\10", B::BackreferenceBeyondGroups),
        ("(?:a)\\1", B::BackreferenceBeyondGroups),
        ("\\u", B::UnicodeEscape),
        ("\\u12", B::UnicodeEscape),
        ("\\u12G4", B::UnicodeEscape),
        ("\\u{}", B::UnicodeEscape),
        ("\\u{110000}", B::UnicodeEscape),
        ("\\u{1F_639}", B::UnicodeEscape),
        ("\\u{1,}", B::UnicodeEscape),
        ("\\u{41", B::UnicodeEscape),
        ("[\\u{110000}]", B::UnicodeEscape),
        ("\\x", B::HexEscape),
        ("\\x1", B::HexEscape),
        ("\\xG0", B::HexEscape),
        // `\k` in a pattern with no named group, which Annex B parses
        // without NamedCaptureGroups (B.1.2.9): an identity escape there.
        ("\\k", B::BareK),
        ("\\ka", B::BareK),
        ("\\k<a>", B::BareK),
        ("\\k<", B::BareK),
        ("\\k<>", B::BareK),
        ("\\k<a", B::BareK),
        ("\\k<1>", B::BareK),
        ("(a)\\k<a>", B::BareK),
        ("(?:a)(?=b)(?<=c)(?<!d)\\k<a>", B::BareK),
        ("[(?<a>)]\\k", B::BareK),
        ("\\(?<a>\\)\\k", B::BareK),
        ("\\p", B::PropertyEscapeWithoutBraces),
        ("\\pL", B::PropertyEscapeWithoutBraces),
        ("\\P}", B::PropertyEscapeWithoutBraces),
        ("[\\p]", B::PropertyEscapeWithoutBraces),
        ("{", B::LoneBrace),
        ("a{", B::LoneBrace),
        ("a{,1}", B::LoneBrace),
        ("a{1", B::LoneBrace),
        ("a{1,", B::LoneBrace),
        ("a{1,2", B::LoneBrace),
        ("a{a}", B::LoneBrace),
        ("a{ 1}", B::LoneBrace),
        ("}", B::LoneCloseBrace),
        ("a}", B::LoneCloseBrace),
        ("]", B::LoneCloseBracket),
        ("a]", B::LoneCloseBracket),
        ("(?=a)*", B::QuantifiedLookahead),
        ("(?!a)+", B::QuantifiedLookahead),
        ("(?=a)?", B::QuantifiedLookahead),
        (".(?=.){2,3}", B::QuantifiedLookahead),
        ("[\\d-a]", B::ClassEscapeInRange),
        ("[a-\\d]", B::ClassEscapeInRange),
        ("[\\s-\\d]", B::ClassEscapeInRange),
        ("[%-\\d]", B::ClassEscapeInRange),
        ("[--\\d]", B::ClassEscapeInRange),
        ("[\\p{L}-a]", B::ClassEscapeInRange),
        ("[a-\\P{L}]", B::ClassEscapeInRange),
    ] {
        let e = err(p);
        assert_eq!(e.kind(), ErrorKind::AnnexB(form), "{p:?}");
        let msg = format!("{e}");
        assert!(msg.contains("only without the u flag"), "{p:?}: {msg}");
        assert!(e.kind().is_annex_b() && !e.kind().is_backreference() && !e.kind().is_limit());
    }
    // Every invalid identity escape of ASCII outside a class, and inside one
    // (where `-` is allowed too), as test262's
    // `unicode_restricted_identity_escape.js` checks.
    for b in 0u8..0x80 {
        let c = char::from(b);
        let allowed = "^$\\.*+?()[]{}|/".contains(c);
        let meaning = "bBdDsSwWfnrtvcxukpP0123456789".contains(c);
        if allowed || meaning {
            continue;
        }
        let p = format!("\\{c}");
        assert_eq!(kind(&p), ErrorKind::AnnexB(B::IdentityEscape), "{p:?}");
        if c != '-' {
            let p = format!("[\\{c}]");
            assert_eq!(kind(&p), ErrorKind::AnnexB(B::IdentityEscape), "{p:?}");
        }
    }
}

#[test]
fn escapes_and_code_points() {
    assert_eq!(chars(r"\f\n\r\t\v"), [0x0C, 0x0A, 0x0D, 0x09, 0x0B]);
    assert_eq!(chars(r"\cA\cz\cJ"), [1, 26, 10]);
    assert_eq!(chars(r"\0"), [0]);
    assert_eq!(chars(r"\x41\xfF"), [0x41, 0xFF]);
    // HexNonSurrogate: `\u` and four hex digits, as an atom of its own.
    assert_eq!(chars(HEX_A), [0x41]);
    assert_eq!(
        chars(&[HEX_A, r"\u{1F600}\u{0000000041}"].concat()),
        [0x41, 0x1F600, 0x41]
    );
    let hex_e9 = ["\\", "u00e9"].concat(); // lower-case hex digits
    assert_eq!(chars(&hex_e9), [0xE9]);
    let hex_fffd = ["\\", "uFFFD"].concat();
    assert_eq!(chars(&["a", &hex_fffd, "b"].concat()), [0x61, 0xFFFD, 0x62]);
    // A surrogate pair of escapes is one code point; a lone surrogate is
    // kept as one; `\u{...}` never pairs.
    assert_eq!(chars(PAIR), [0x1F600]);
    assert_eq!(chars(&[PAIR, PAIR].concat()), [0x1F600, 0x1F600]);
    assert_eq!(chars(r"\uD83D"), [0xD83D]);
    assert_eq!(chars(r"\uDE00\uD83D"), [0xDE00, 0xD83D]);
    assert_eq!(chars(r"\uD83D\u{DE00}"), [0xD83D, 0xDE00]);
    assert_eq!(chars(r"\u{D83D}\uDE00"), [0xD83D, 0xDE00]);
    // A lead surrogate followed by a pair: the lead stays alone and the pair
    // that follows is one code point.
    assert_eq!(chars(&[r"\uD83D", PAIR].concat()), [0xD83D, 0x1F600]);
    // A lead surrogate followed by a literal supplementary character.
    assert_eq!(chars(r"\uD83D😀"), [0xD83D, 0x1F600]);
    assert_eq!(chars(r"\uD83Da"), [0xD83D, 0x61]);
    assert_eq!(chars("😀é"), [0x1F600, 0xE9]);
    assert_eq!(chars(r"\u{10FFFF}"), [0x10_FFFF]);
    assert_eq!(chars(r"\/\^"), [0x2F, 0x5E]);
    // A surrogate pair, and a HexNonSurrogate, quantified as one atom: the
    // quantifier's body is one character node spanning the whole escape.
    for (p, cp) in [
        ([PAIR, "+"].concat(), 0x1F600),
        ([HEX_A, "+"].concat(), 0x41),
    ] {
        let a = ok(&p);
        match root(&a) {
            NodeKind::Repeat {
                min: 1,
                max: None,
                body,
                ..
            } => {
                let b = a.nodes[body as usize];
                assert_eq!(b.kind, NodeKind::Char(cp), "{p:?}");
                assert_eq!((b.start, b.end), (0, p.len() as u32 - 1), "{p:?}");
            }
            k => panic!("{p:?}: {k:?}"),
        }
    }
    // `x` then the pair quantified: the quantifier takes the whole pair, not
    // its trail half.
    let p = ["x", PAIR, "{2}"].concat();
    let a = ok(&p);
    match root(&a) {
        NodeKind::Concat { first, len } => {
            let kids = a.list(first, len);
            assert_eq!(kids.len(), 2);
            match a.nodes[kids[1] as usize].kind {
                NodeKind::Repeat {
                    min: 2,
                    max: Some(2),
                    body,
                    ..
                } => assert_eq!(a.nodes[body as usize].kind, NodeKind::Char(0x1F600)),
                k => panic!("{k:?}"),
            }
        }
        k => panic!("{k:?}"),
    }
}

#[test]
fn classes() {
    use ClassItem::{Char, Perl as P, Range};
    assert_eq!(class("[]"), (false, vec![]));
    assert_eq!(class("[^]"), (true, vec![]));
    assert_eq!(class("[a-c]"), (false, vec![Range(0x61, 0x63)]));
    assert_eq!(class("[a-]"), (false, vec![Char(0x61), Char(0x2D)]));
    assert_eq!(class("[-a]"), (false, vec![Char(0x2D), Char(0x61)]));
    assert_eq!(class("[--a]"), (false, vec![Range(0x2D, 0x61)]));
    assert_eq!(
        class("[a-b-c]"),
        (false, vec![Range(0x61, 0x62), Char(0x2D), Char(0x63)])
    );
    assert_eq!(
        class("[ab-c]"),
        (false, vec![Char(0x61), Range(0x62, 0x63)])
    );
    assert_eq!(class("[\\d-]"), (false, vec![P(Perl::Digit), Char(0x2D)]));
    assert_eq!(class("[\\b\\-]"), (false, vec![Char(8), Char(0x2D)]));
    assert_eq!(
        class("[\\uD83D\\uDE00-\\uD83D\\uDE4F]"),
        (false, vec![Range(0x1F600, 0x1F64F)])
    );
    assert_eq!(class("[😀-😏]"), (false, vec![Range(0x1F600, 0x1F60F)]));
    assert_eq!(class("[^\\W]"), (true, vec![P(Perl::NotWord)]));
    assert_eq!(class("[\\uD800]"), (false, vec![Char(0xD800)]));
}

#[test]
fn quantifier_bounds() {
    let rep = |p: &str| match root(&ok(p)) {
        NodeKind::Repeat {
            min, max, greedy, ..
        } => (min, max, greedy),
        k => panic!("{p:?}: {k:?}"),
    };
    assert_eq!(rep("a*"), (0, None, true));
    assert_eq!(rep("a+?"), (1, None, false));
    assert_eq!(rep("a?"), (0, Some(1), true));
    assert_eq!(rep("a{3}"), (3, Some(3), true));
    assert_eq!(rep("a{3,}?"), (3, None, false));
    assert_eq!(rep("a{3,5}"), (3, Some(5), true));
    assert_eq!(rep("a{007,0010}"), (7, Some(10), true));
    // Any number of digits parses; values past u64 saturate.
    assert_eq!(
        rep("a{99999999999999999999}"),
        (u64::MAX, Some(u64::MAX), true)
    );
    assert_eq!(rep("a{1,99999999999999999999}"), (1, Some(u64::MAX), true));
    assert_eq!(
        rep("a{99999999999999999998,99999999999999999999}"),
        (u64::MAX, Some(u64::MAX), true)
    );
    // test262's quantifier-integer-limit.js: 2^53 - 1.
    assert_eq!(
        rep("b{9007199254740991}"),
        (9_007_199_254_740_991, Some(9_007_199_254_740_991), true)
    );
}

#[test]
fn modifiers() {
    let m = |p: &str| match root(&ok(p)) {
        NodeKind::Modified { add, remove, .. } => (add, remove),
        k => panic!("{p:?}: {k:?}"),
    };
    assert_eq!(m("(?i:a)"), (FLAG_I, 0));
    assert_eq!(m("(?sm:a)"), (FLAG_S | FLAG_M, 0));
    assert_eq!(m("(?-i:a)"), (0, FLAG_I));
    assert_eq!(m("(?m-is:a)"), (FLAG_M, FLAG_I | FLAG_S));
    assert_eq!(m("(?ims-:a)"), (FLAG_I | FLAG_M | FLAG_S, 0));
    assert!(matches!(
        root(&ok("(?:a)")),
        NodeKind::Group { capture: None, .. }
    ));
}

#[test]
fn group_names() {
    let names = |p: &str| ok(p).names;
    assert_eq!(names("(?<a>x)"), vec![("a".to_string(), 1)]);
    assert_eq!(names("(x)(?<$_A9>y)"), vec![("$_A9".to_string(), 2)]);
    assert_eq!(names("(?<\\u0061b>x)"), vec![("ab".to_string(), 1)]);
    assert_eq!(names("(?<a\\u{62}>x)\\k<ab>"), vec![("ab".to_string(), 1)]);
    assert_eq!(names("(?<_>x)\\k<\\u005F>"), vec![("_".to_string(), 1)]);
    // ZWNJ and ZWJ are IdentifierPartChar, not IdentifierStartChar.
    assert_eq!(
        names("(?<a\u{200C}\\u200D>x)"),
        vec![("a\u{200C}\u{200D}".to_string(), 1)]
    );
    assert_eq!(kind("(?<\u{200C}a>x)"), ErrorKind::InvalidGroupName);
    // Other code points by ID_Start and ID_Continue, written as themselves
    // or as escapes (a surrogate pair escape is one code point).
    assert_eq!(names("(?<π>x)"), vec![("π".to_string(), 1)]);
    assert_eq!(names("(?<\\u03C0>x)\\k<π>"), vec![("π".to_string(), 1)]);
    assert_eq!(
        names("(?<a\\uD835\\uDC9C>x)"),
        vec![("a\u{1D49C}".to_string(), 1)]
    );
    assert_eq!(names("(?<日本>x)"), vec![("日本".to_string(), 1)]);
    // U+0661 ARABIC-INDIC DIGIT ONE and U+00B7 MIDDLE DOT are ID_Continue
    // but not ID_Start; U+2118 (SCRIPT CAPITAL P) is ID_Start through
    // Other_ID_Start.
    assert_eq!(names("(?<a\u{661}\u{B7}>x)").len(), 1);
    assert_eq!(names("(?<\u{2118}>x)").len(), 1);
    for p in [
        "(?<\u{661}>x)",
        "(?<\\u0661>x)",
        "(?<\u{B7}>x)",
        "(?<a😀>x)",
        "(?<😀>x)",
        "(?<a\u{2028}>x)",
        "(?<a\\uD835>x)",
        "(?<a-b>x)",
    ] {
        assert_eq!(kind(p), ErrorKind::InvalidGroupName, "{p:?}");
    }
    // An escaped astral ID_Start as the first code point, U+1D49C
    // MATHEMATICAL SCRIPT CAPITAL A, in both forms: a surrogate pair
    // escape and a braced one.
    let astral = "\u{1D49C}".to_string();
    assert_eq!(
        names(concat!("(?<", "\\", "uD835", "\\", "uDC9C>x)")),
        vec![(astral.clone(), 1)]
    );
    assert_eq!(
        names(concat!("(?<", "\\", "u{1D49C}>x)")),
        vec![(astral, 1)]
    );
    // ZWJ written as an escape after the first code point.
    assert_eq!(
        names(concat!("(?<a", "\\", "u200D>x)")),
        vec![("a\u{200D}".to_string(), 1)]
    );
    // U+2E2F VERTICAL TILDE is Lm but Pattern_Syntax, so neither ID_Start
    // nor ID_Continue: refused as itself and as an escape, first or not.
    for p in [
        "(?<\u{2E2F}>x)",
        concat!("(?<", "\\", "u2E2F>x)"),
        concat!("(?<", "\\", "u{2E2F}>x)"),
        "(?<a\u{2E2F}>x)",
    ] {
        assert_eq!(kind(p), ErrorKind::InvalidGroupName, "{p:?}");
    }
    assert_eq!(kind("(?<π>x)("), ErrorKind::UnclosedGroup);
    assert_eq!(kind("(?<π>x)\\k<p>"), ErrorKind::UndefinedGroupName);
    assert_eq!(kind("(?<π>x)(?<π>y)"), ErrorKind::DuplicateGroupName);
    ok("(?<π>x)\\k<\\u{3C0}>");
}

#[test]
fn group_numbers_and_backreferences() {
    let a = ok("(a)(?:b)(?<n>c)((d))(?=(e))\\5\\k<n>");
    assert_eq!(a.group_count, 5);
    let caps: Vec<u32> = a
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            NodeKind::Group { capture, .. } => capture,
            _ => None,
        })
        .collect();
    // Nodes are created as groups close: inner ones first.
    assert_eq!(caps, vec![1, 2, 4, 3, 5]);
    assert!(a.nodes.iter().any(|n| n.kind == NodeKind::Backref(5)));
    // `\10` is one escape: group 10 when there are ten groups.
    let a = ok("(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)\\10");
    assert!(a.nodes.iter().any(|n| n.kind == NodeKind::Backref(10)));
}

#[test]
fn tree_invariants() {
    // Children before parents, the root last with no parent, every other
    // node's parent naming it as a child.
    for p in [
        "a(b|c)*d",
        "(?<x>a)|(?<x>b)",
        "[a-z]+(?=x)(?<!y)\\1(a)",
        "((((a))))|b||",
        "(?i-m:x)|(?:)",
    ] {
        let a = ok(p);
        assert_eq!(a.root as usize, a.nodes.len() - 1, "{p:?}");
        assert_eq!(a.nodes[a.root as usize].parent, NO_PARENT);
        for (i, n) in a.nodes.iter().enumerate() {
            assert!(n.start <= n.end && n.end as usize <= p.len(), "{p:?}");
            if i as u32 != a.root {
                assert!(n.parent as usize > i, "{p:?}: node {i}");
            }
            let kids: Vec<NodeId> = match n.kind {
                NodeKind::Concat { first, len } | NodeKind::Alt { first, len } => {
                    a.list(first, len).to_vec()
                }
                NodeKind::Group { body, .. }
                | NodeKind::Modified { body, .. }
                | NodeKind::Look { body, .. }
                | NodeKind::Repeat { body, .. } => vec![body],
                _ => vec![],
            };
            for k in kids {
                assert_eq!(a.nodes[k as usize].parent, i as u32, "{p:?}");
            }
        }
    }
}

#[test]
fn spans() {
    let span = |p: &str| err(p).span();
    assert_eq!(span("ab{"), 2..3);
    assert_eq!(span("ab}"), 2..3);
    assert_eq!(span("é]"), 2..3);
    assert_eq!(span("ab)"), 2..3);
    assert_eq!(span("a(b(c)"), 1..2);
    assert_eq!(span("a[bc"), 1..2);
    assert_eq!(span("a**"), 2..3);
    assert_eq!(span("a{2}{3}"), 4..7);
    assert_eq!(span("a{3,2}"), 1..6);
    assert_eq!(span("x[é-a]"), 2..6);
    assert_eq!(span("x\\é"), 1..4);
    assert_eq!(span("x\\-"), 1..3);
    assert_eq!(span("x\\c0"), 1..3);
    assert_eq!(span("x\\01"), 1..4);
    assert_eq!(span("(a)\\2b"), 3..5);
    assert_eq!(span("x\\u{110000}"), 1..10);
    assert_eq!(span("x(?=a)*"), 6..7);
    assert_eq!(span("x[\\d-z]"), 2..6);
    assert_eq!(span("(?<a>x)(?<a>y)"), 7..12);
    assert_eq!(span("x\\k<b>"), 1..6);
    assert_eq!(span("(?ii:a)"), 3..4);
    assert_eq!(span("(?i-i:a)"), 0..6);
    assert_eq!(span("(?-:a)"), 0..4);
    assert_eq!(span("(?x:a)"), 0..3);
    assert_eq!(span("(?<😀>x)"), 3..7);
    assert_eq!(span("x\\"), 1..2);
    assert_eq!(span("\\p{L"), 0..4);
    assert_eq!(span("\\pL"), 0..2);
}

/// Error spans lie within the pattern on character boundaries, no input
/// panics, and every accepted pattern lowers into an IR that keeps its
/// invariants ([`crate::ir::Ir::check_invariants`]) or is refused by
/// lowering only over a limit, and whose backreference product, if it has
/// backreferences, keeps a product's invariants or is refused for the
/// class or over a limit: patterns drawn from
/// a fixed pseudo-random sequence over the grammar's characters, multi-byte
/// ones included.
#[test]
fn no_panics_and_spans_in_bounds() {
    const ALPHABET: &[&str] = &[
        "(", ")", "[", "]", "{", "}", "|", "*", "+", "?", "^", "$", ".", "\\", "-", ",", "<", ">",
        "=", "!", ":", "a", "b", "0", "1", "9", "i", "m", "s", "k", "p", "P", "u", "x", "c", "d",
        "D", "{2}", "{1,3}", "(?<a>", "(?<b>", "(?:", "(?=", "(?<=", "\\u{", "\\uD83D", "\\uDE00",
        "é", "😀", "π", "\u{2028}", "\\k<a>", "\\1", "(?m:", "(?-s:", "[^", "\\w", "\\S", "{0}",
    ];
    let mut seed = 0x2545_F491_4F6C_DD1D_u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let (mut accepted, mut refused, mut lowered, mut products) = (0, 0, 0, 0);
    for _ in 0..20_000 {
        let mut p = String::new();
        for _ in 0..(next() % 12) {
            p.push_str(ALPHABET[(next() % ALPHABET.len() as u64) as usize]);
        }
        let in_bounds = |e: &Error| {
            let s = e.span();
            assert!(s.start <= s.end && s.end <= p.len(), "{p:?}: {e:?}");
            assert!(
                p.is_char_boundary(s.start) && p.is_char_boundary(s.end),
                "{p:?}"
            );
            let _ = format!("{e}");
        };
        match parse(&p, &opts()) {
            Ok(a) => {
                accepted += 1;
                for n in &a.nodes {
                    assert!(n.start <= n.end && n.end as usize <= p.len(), "{p:?}");
                    assert!(p.is_char_boundary(n.start as usize), "{p:?}");
                    assert!(p.is_char_boundary(n.end as usize), "{p:?}");
                }
                match crate::ir::lower(&a, &opts()) {
                    Ok(ir) => {
                        lowered += 1;
                        ir.check_invariants(p.len());
                        // A pattern with backreferences: its product keeps
                        // the product's invariants, or the pattern is
                        // refused for the class or by a limit.
                        if ir.class == crate::ir::PatternClass::Backreference {
                            match crate::backref::product(
                                &ir,
                                &opts(),
                                crate::backref::Readers::Read,
                            ) {
                                Ok(prod) => {
                                    products += 1;
                                    prod.ir.check_product_invariants(p.len());
                                }
                                Err(e) => {
                                    assert!(
                                        e.kind().is_backreference() || e.kind().is_limit(),
                                        "{p:?}: {e}"
                                    );
                                    in_bounds(&e);
                                }
                            }
                        }
                    }
                    Err(e) => {
                        assert!(e.kind().is_limit(), "{p:?}: {e}");
                        in_bounds(&e);
                    }
                }
            }
            Err(e) => {
                refused += 1;
                in_bounds(&e);
            }
        }
    }
    assert!(
        accepted > 100 && refused > 1_000 && lowered > 100 && products >= 3,
        "{accepted} {refused} {lowered} {products}"
    );
}

/// The duplicate-name check agrees with MightBothParticipate computed
/// naively, over every pair of same-name groups rather than adjacent ones
/// and by walking parents rather than by the pre-order walk, on patterns
/// drawn from a fixed pseudo-random sequence of groups and alternatives.
#[test]
fn duplicate_name_check_agrees_with_the_naive_rule() {
    const OPEN: &[&str] = &["(?<a>", "(?<b>", "(?<a>", "(", "(?:", "(?=", "(?m:"];
    let mut seed = 0x9E37_79B9_7F4A_7C15_u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let o = opts();
    let (mut duplicates, mut refused) = (0, 0);
    for _ in 0..20_000 {
        // Balanced groups, alternatives, atoms and quantifiers.
        let mut p = String::new();
        let mut depth = 0;
        for _ in 0..(next() % 20) {
            match next() % 8 {
                0 | 1 => {
                    p.push_str(OPEN[(next() % OPEN.len() as u64) as usize]);
                    depth += 1;
                }
                2 | 3 if depth > 0 => {
                    p.push(')');
                    depth -= 1;
                }
                4 => p.push('|'),
                5 if p.ends_with('x') => p.push('*'),
                6 if p.ends_with(')') => p.push_str("{2}"),
                _ => p.push('x'),
            }
        }
        p.push_str(&")".repeat(depth));
        let mut ps = parser(&p, &o);
        if ps.run().is_err() {
            continue;
        }
        let Ok(root) = ps.finish_disjunction(p.len()) else {
            continue;
        };
        let mut named = core::mem::take(&mut ps.named);
        named.sort_by(|a, b| a.name.cmp(&b.name).then(a.index.cmp(&b.index)));
        if named.windows(2).any(|w| w[0].name == w[1].name) {
            duplicates += 1;
        }
        // The naive rule: the group node of each index, its ancestors, and
        // for every pair of one name their lowest common ancestor.
        let node_of = |g: u32| {
            ps.nodes
                .iter()
                .position(|n| matches!(n.kind, NodeKind::Group { capture: Some(c), .. } if c == g))
                .unwrap() as NodeId
        };
        let ancestors = |mut x: NodeId| {
            let mut v = vec![x];
            while ps.nodes[x as usize].parent != NO_PARENT {
                x = ps.nodes[x as usize].parent;
                v.push(x);
            }
            v
        };
        // The first group, in the sorted names, that might participate
        // together with an earlier one of its name.
        let naive_bad = named.iter().enumerate().find_map(|(j, y)| {
            let ay = ancestors(node_of(y.index));
            named[..j]
                .iter()
                .filter(|x| x.name == y.name)
                .any(|x| {
                    let ax = ancestors(node_of(x.index));
                    let lca = *ax.iter().find(|a| ay.contains(a)).unwrap();
                    !matches!(ps.nodes[lca as usize].kind, NodeKind::Alt { .. })
                })
                .then_some(j)
        });
        let fast = ps.check_duplicate_names(root, &named);
        assert_eq!(fast.is_err(), naive_bad.is_some(), "{p:?}");
        if let (Err(e), Some(j)) = (fast, naive_bad) {
            refused += 1;
            assert_eq!(e.kind(), ErrorKind::DuplicateGroupName);
            // The group reported is that first one.
            assert_eq!(e.span(), named[j].start..named[j].end, "{p:?}");
        }
    }
    assert!(
        duplicates > 1_000 && refused > 100,
        "{duplicates} {refused}"
    );
}

/// The duplicate-name check costs O(n + g log d): the review's shape, with
/// the nesting at the default limit and then far past it, where a walk to
/// the common ancestor for each pair of groups would take some 10^9 steps.
#[test]
fn duplicate_name_check_on_deep_nesting_is_fast() {
    let side = |depth: usize, names: usize| {
        let mut s = "(?:".repeat(depth);
        for i in 1..=names {
            s.push_str(&format!("(?<n{i}>.)"));
        }
        s.push_str(&")".repeat(depth));
        s
    };
    let p = format!("{}|{}", side(999, 24_000), side(999, 24_000));
    assert_eq!(ok(&p).group_count, 48_000);
    let mut o = opts();
    o.max_nesting_depth = 100_000;
    o.max_expanded_size = u32::MAX;
    o.max_pattern_len = 1 << 24;
    let p = format!("{}|{}", side(50_000, 24_000), side(50_000, 24_000));
    let a = parse(&p, &o).unwrap();
    assert_eq!(a.names.len(), 48_000);
    // The same without `|`: every name is duplicated in one alternative,
    // and the first pair in name order is reported, at its later group.
    let first = side(50_000, 24_000);
    let p = format!("{first}{first}");
    let e = parse(&p, &o).unwrap_err();
    assert_eq!(e.kind(), ErrorKind::DuplicateGroupName);
    let at = first.len() + 3 * 50_000;
    assert_eq!(e.span(), at..at + "(?<n1>".len());
}

/// `\k<name>` points at its name's run of the sorted names: no copy per
/// reference, so many references to a name of many groups stay small. The
/// review's shape, which copied every group per reference (about 10^9
/// entries), inside the default limits.
#[test]
fn named_backreferences_share_the_name_run() {
    let p = format!("(?:{}(?<a>.))", "(?<a>.)|".repeat(19_999)) + &"\\k<a>".repeat(50_000);
    let a = ok(&p);
    assert_eq!(a.names.len(), 20_000);
    let mut refs = 0;
    for n in &a.nodes {
        if let NodeKind::NamedBackref { first, len } = n.kind {
            refs += 1;
            assert_eq!((first, len), (0, 20_000));
        }
    }
    assert_eq!(refs, 50_000);
    let side = a.children.len() + a.class_items.len() + a.names.len();
    assert!(side <= p.len(), "{side} side entries for {} bytes", p.len());
    // Two names: each reference points at its own run.
    let a = ok("(?:(?<b>x)|(?<a>y)|(?<b>z))\\k<a>\\k<b>");
    let runs: Vec<Vec<u32>> = a
        .nodes
        .iter()
        .filter_map(|n| match n.kind {
            NodeKind::NamedBackref { first, len } => {
                Some(a.named(first, len).iter().map(|n| n.1).collect())
            }
            _ => None,
        })
        .collect();
    assert_eq!(runs, vec![vec![2], vec![1, 3]]);
}

/// Whether a pattern has a GroupSpecifier decides Annex B's reading of `\k`
/// (B.1.2.9).
#[test]
fn group_name_scan() {
    for (p, want) in [
        ("(?<a>x)", true),
        ("x(?<a", true),
        ("(?<", true),
        ("(?<=a)", false),
        ("(?<!a)", false),
        ("(?:a)(a)", false),
        ("[(?<a>)]", false),
        ("[\\](?<a>)]", false),
        ("[a](?<a>)", true),
        ("\\(?<a>)", false),
        ("\\\\(?<a>)", true),
        ("é(?<a>)", true),
        ("", false),
    ] {
        assert_eq!(has_group_name(p), want, "{p:?}");
    }
}

/// The parser keeps a running lower bound on E (every node but
/// non-capturing and modifier groups) and refuses as soon as it passes the
/// limit, not after building the whole tree.
#[test]
fn expanded_size_lower_bound_while_parsing() {
    let max = ErrorKind::ExpandedSizeTooLarge { max: 100_000 };
    // 99,999 characters and their concatenation: E = 100,000.
    ok(&"a".repeat(99_999));
    // One more: the concatenation is the 100,001st node.
    let p = "a".repeat(100_000);
    assert_eq!(err(&p).kind(), max);
    assert_eq!(err(&p).span(), 0..100_000);
    // Far more: refused at the 100,001st character, not at the end.
    let p = "a".repeat(1 << 20);
    assert_eq!(err(&p).kind(), max);
    assert_eq!(err(&p).span(), 100_000..100_001);
    // Non-capturing and modifier groups do not count; capturing ones do.
    ok(&"(?:a)".repeat(99_999));
    ok(&"(?m:a)".repeat(99_999));
    ok(&"(a)".repeat(49_999));
    assert_eq!(err(&"(a)".repeat(50_000)).kind(), max);
    // Empty nodes count.
    assert_eq!(err(&"|".repeat(100_000)).kind(), max);
    let mut o = opts();
    o.max_expanded_size = 3;
    parse("ab", &o).unwrap();
    assert!(parse("abc", &o).is_err());
}

#[test]
fn limits() {
    // Nesting: exactly the limit is accepted, one more is refused, and a
    // depth far past it is refused without recursing.
    let nest = |d: usize| format!("{}a{}", "(".repeat(d), ")".repeat(d));
    ok(&nest(1_000));
    assert_eq!(
        err(&nest(1_001)).kind(),
        ErrorKind::NestingTooDeep { max: 1_000 }
    );
    assert_eq!(err(&nest(1_001)).span(), 1_000..1_001);
    assert_eq!(
        kind(&"(".repeat(500_000)),
        ErrorKind::NestingTooDeep { max: 1_000 }
    );
    let mut o = opts();
    o.max_nesting_depth = u32::MAX;
    o.max_groups = u32::MAX;
    o.max_expanded_size = u32::MAX;
    // 200,000 levels: a recursive parser would overflow its stack here.
    let deep = nest(200_000);
    let a = parse(&deep, &o).unwrap();
    assert_eq!(a.group_count, 200_000);
    let deep = format!("{}a{}", "(?:".repeat(200_000), ")".repeat(200_000));
    parse(&deep, &o).unwrap();

    // Groups.
    let groups = |n: usize| "(a)".repeat(n);
    let mut o = opts();
    o.max_groups = 10;
    parse(&groups(10), &o).unwrap();
    assert_eq!(
        parse(&groups(11), &o).unwrap_err().kind(),
        ErrorKind::TooManyGroups { max: 10 }
    );
    assert_eq!(parse(&groups(11), &o).unwrap_err().span(), 30..31);
    // Non-capturing groups and lookarounds do not count.
    parse(&"(?:a)(?=a)".repeat(20), &o).unwrap();
    o.max_groups = 0;
    assert!(parse("(?<a>x)", &o).is_err());
    parse("(?:x)", &o).unwrap();

    // Length.
    let mut o = opts();
    o.max_pattern_len = 4;
    parse("abcd", &o).unwrap();
    assert_eq!(
        parse("abcde", &o).unwrap_err().kind(),
        ErrorKind::PatternTooLong { max: 4 }
    );
    assert_eq!(parse("abcde", &o).unwrap_err().span(), 0..0);
    // Bytes, not characters.
    assert!(parse("ééé", &o).is_err());
}

#[test]
fn decimal_comparison() {
    assert_eq!(cmp_decimal("10", "9"), Ordering::Greater);
    assert_eq!(cmp_decimal("0010", "10"), Ordering::Equal);
    assert_eq!(cmp_decimal("000", "0"), Ordering::Equal);
    assert_eq!(cmp_decimal("123", "124"), Ordering::Less);
    assert_eq!(
        cmp_decimal("99999999999999999999999", "99999999999999999999998"),
        Ordering::Greater
    );
}
