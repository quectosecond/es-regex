# Regular-expression derivatives, bounded repetition (counting) and ReDoS, for a safe-Rust ECMA-262 matcher (ecma-regex)

Notes compiled 2026-11-07. Provenance tags used below:
- **[primary, read]**: the primary source (paper PDF or project page) was read directly, page by page.
- **[primary, summary]**: primary source, read only through a fetch tool's summary.
- **[secondary]**: aggregator, search-result summary, or another paper's account of the work. Not checked against the primary.
- **[self-reported]**: benchmark numbers published by a project's own authors, not independently reproduced.

Scope: derivative-based matching as a lazy DFA construction, counted repetition, and ReDoS, read against ecma-regex's requirements: ECMA-262 syntax and semantics, unanchored is-match search over mostly short strings, untrusted patterns and strings, compile once and match many times, `forbid(unsafe_code)`, zero dependencies, stable Rust, `no_std` + `alloc` if practical, and a stated worst-case time bound. Nothing was built or run. Licences are given where they were checked; the project takes ideas, never code.

---

## 1. Classical derivatives: Brzozowski, Antimirov, and Owens-Reppy-Turon (lazy DFA construction and the similarity rules that bound the state count)

### Takeaway
A derivative is the residual expression left after consuming one character. A DFA's states are expressions, built lazily as input demands them. Finiteness needs only associativity, commutativity and idempotence (ACI) of alternation, but ACI alone gives very large machines. A richer set of simplifications, applied in smart constructors, gives the minimal DFA in most of the cases Owens, Reppy and Turon measured. Exact equivalence is never decided. Antimirov's partial derivatives give an NFA with at most one state more than the number of letter occurrences. That NFA is the natural bounded fallback when a lazy DFA grows too large, and .NET uses it that way (section 2). For large alphabets, a derivative is computed once per class of a partition of the alphabet, not once per character.

### Cited findings
- Brzozowski defined derivatives of regular expressions and a construction of state diagrams from them. [secondary, bibliographic records; original not read] — [J. A. Brzozowski, "Derivatives of regular expressions", JACM 11(4):481-494, 1964, DOI 10.1145/321239.321249](https://doi.org/10.1145/321239.321249)
- ORT §3.3: DFA states are expression equivalence classes and the transition function is the derivative. §4 gives the obstacle: "deciding language equality for regular expressions with intersection and complement operators is of non-elementary complexity". So §4.1 replaces equivalence with a similarity relation ≈. Only three rules (r+r≈r, r+s≈s+r, (r+s)+t≈r+(s+t)) are needed for finiteness. The full relation adds rules for `&`, `¬`, concatenation and star (∅·r≈∅, ε·r≈r, (r*)*≈r*, ¬(¬r)≈r and others). "In our experience, including only the marked rules results in very large machines, but using the full set yields the minimal machine in most cases". [primary, read] — [S. Owens, J. Reppy, A. Turon, "Regular-expression derivatives re-examined", JFP 19(2):173-190, 2009, DOI 10.1017/S0956796808007090](https://www.khoury.northeastern.edu/home/turon/re-deriv.pdf)
- ORT §4.1 describes the implementation. Every expression is kept in ≈-canonical form by smart constructors. The commutative operators are normalised by sorting subterms in a lexical order. The state set is a finite map keyed by expression, so a state lookup is a map lookup. [primary, read] — [ORT 2009](https://www.khoury.northeastern.edu/home/turon/re-deriv.pdf)
- ORT §4.2, large alphabets: iterating over Σ is impractical for Unicode ("over 1.1 million code points"). Characters with the same derivative form *derivative classes* (Def. 4.2). These are approximated by structural recursion: C(r·s) = C(r) if r is not nullable, else C(r)∧C(s); C(r+s) = C(r&s) = C(r)∧C(s); C(r*) = C(¬r) = C(r). One derivative is then computed per approximate class (Thm. 4.2, soundness). The approximation can over-partition: it gives five classes for a+b·a+c, where three are exact. [primary, read] — [ORT 2009](https://www.khoury.northeastern.edu/home/turon/re-deriv.pdf)
- ORT §5: two derivative-based scanner generators are in regular use (ml-ulex for SML/NJ, and PLT Scheme's). The authors report that "the use of RE derivatives produces smaller state machines than the algorithm used by tools like lex and ml-lex", comparing on 14 existing ml-lex specifications and three others (their Table 1 was not read). Complement shortens real specifications, for example C comments as `/*¬(Σ*\*/Σ*)*/`. The ml-ulex licence was not checked. [primary, read] — [ORT 2009](https://www.khoury.northeastern.edu/home/turon/re-deriv.pdf)
- Antimirov: a partial derivative is a *set* of expressions. The number of partial derivatives of r is at most one plus the number of letter occurrences in r, which bounds the states of the resulting NFA. [secondary] — [V. Antimirov, "Partial derivatives of regular expressions and finite automaton constructions", TCS 155(2):291-319, 1996, DOI 10.1016/0304-3975(95)00182-4](https://doi.org/10.1016/0304-3975(95)00182-4)
- Finiteness without commutativity: "Brzozowski proved that the set of derivatives of any regular expression is finite modulo associativity, idempotence and, notably, commutativity of the union operator." This paper proves finiteness in Lean 4 modulo associativity, deduplication and idempotence (ADI). Dropping commutativity keeps alternation ordered, so the result carries over to backtracking (leftmost-first) semantics. It covers lookarounds, intersection and negation over any effective Boolean algebra of characters, and is constructive (a finite overapproximation of all derivatives). The paper is CC-BY 4.0. Its source-code link returned 404 on 2026-11-07; the paper gives a Software Heritage archive identifier instead. [primary, read] — [E. Zhuchko, H. Maarand, M. Veanes, G. Ebner, "Finiteness of Symbolic Derivatives in Lean", ITP 2025, DOI 10.4230/LIPIcs.ITP.2025.16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol352-itp2025/LIPIcs.ITP.2025.16/LIPIcs.ITP.2025.16.pdf)

## 2. Symbolic derivatives and .NET's NonBacktracking engine (SRM, PLDI 2021, PLDI 2023)

### Takeaway
.NET 7 (November 2022) shipped a derivative-based backend with several properties at once:
- .NET's backtracking (leftmost-first) match semantics, anchors and counters, with a pen-and-paper correctness proof;
- a lazy DFA whose states are interned regex terms;
- an Antimirov-style NFA mode beyond a size threshold;
- a forward pass for the match end and a reverse pass for the start.

Whether a match exists needs only the forward pass. The engine rejects backreferences, lookarounds, atomic groups, conditionals, balancing groups, `\G`, `RightToLeft` and the `ECMAScript` option. Its selling point is consistency (no outliers), not peak speed. Per-pattern initialisation, mainly alphabet compression, is a measured cost.

### Cited findings
- SRM is a .NET matcher built on symbolic derivatives. It supports intersection and complement, works on full UTF-16, does not backtrack, and is thread safe. [secondary] — [O. Saarikivi, M. Veanes, T. Wan, E. Xu, "Symbolic Regex Matcher", TACAS 2019, DOI 10.1007/978-3-030-17462-0_24](https://doi.org/10.1007/978-3-030-17462-0_24). PLDI 2023 summarises SRM's limits. It "does not support anchors", ignores lazy loops and alternation order (so its results differ from .NET's), and its top-level matcher "needs three passes over the input to locate a match, instead of two". [primary, read] — [Moseley et al. 2023, §1, §8](https://microsoft.com/en-us/research/uploads/prod/2023/04/pldi23main-p249-final.pdf)
- Symbolic Boolean derivatives: this is presented as the first formalisation of derivatives that handles intersection and complement symbolically over an arbitrary character theory. "a construct for if-then-else is shown to be sufficient to obtain relevant closure properties". The implementation is built on Z3. [primary, summary] — [C. Stanford, M. Veanes, N. Bjørner, PLDI 2021](https://www.microsoft.com/en-us/research/publication/symbolic-boolean-derivatives-for-efficiently-solving-extended-regular-expression-constraints/). These if-then-else derivatives are the "transition regexes" that ITP 2025 formalises as transition trees [primary, read] and that the Rust RE# rewrite uses (section 3).
- **Location derivatives (PLDI 2023):** the derivative depends on the kinds of the previous and current character, which handles `\b`, `^` and `$`. Counted loops are kept symbolic: "Derivatives decrease counters by one, and thus loops such as a{0,n} end up being expanded fully only when the upper bound n has been reached in the given input". The paper also says "Use of large counters in general is an Achilles heel of all state-of-the-art nonbacktracking regex matchers". On semantics: "The existence of a match, i.e., IsMatch(x, R), is independent of backtracking semantics." [primary, read] — [D. Moseley, M. Nishio, J. Perez Rodriguez, O. Saarikivi, S. Toub, M. Veanes, T. Wan, E. Xu, "Derivative Based Nonbacktracking Real-World Regex Matching with Backtracking Semantics", PLDI 2023, DOI 10.1145/3591262, §1, §3.3](https://microsoft.com/en-us/research/uploads/prod/2023/04/pldi23main-p249-final.pdf)
- **Complexity and passes:** Theorem 5.3 gives O(|s|) for every s and every R in the supported class, because "MatchEnd runs at most twice over s": forward for the end, then reversed for the start. Captures take a third phase (a tagged NFA) that runs only when the pattern has groups. [primary, read] — [Moseley et al. 2023, §5.3, §5.5](https://microsoft.com/en-us/research/uploads/prod/2023/04/pldi23main-p249-final.pdf)
- **Implementation, §5.1-5.5:**
  - *Alphabet compression:* Unicode predicates are BDDs. The minterms of the pattern's predicates are computed once and become a k-bit bitvector algebra. Characters map to minterms through an array for ASCII and a multi-terminal BDD otherwise.
  - *Caches:* Der and Null are cached per (previous-character kind, regex, minterm).
  - *Rewriting:* rewrite rules in the constructors guarantee finiteness. Because full equivalence is PSPACE-hard, the rewrite system "need and should not be complete". Subsumption rules prevent O(n²) term growth for nullable chains such as `a?a?…a?`, with a recursion depth limit of 50.
  - *Interning:* the implementation "interns all regexes such that pointer equality coincides with structural equality". States are indices into flat arrays grown on demand.
  - *NFA mode:* past a state threshold ("This threshold is 10000 by default in .NET7") the state is split into an ordered set of alternatives, each corresponding to an Antimirov partial derivative.

  [primary, read] — [Moseley et al. 2023](https://microsoft.com/en-us/research/uploads/prod/2023/04/pldi23main-p249-final.pdf)
- **Current .NET limits:** `NfaNodeCountThreshold = 125_000` nodes before NFA mode, motivated by memory (the largest allocation for one regex is about 50 MB). `DefaultSymbolicRegexSafeSizeThreshold = 10_000` caps the estimated safe expansion size; beyond it a `NotSupportedException` is thrown. The cap can be overridden through `REGEX_NONBACKTRACKING_MAX_AUTOMATA_SIZE`. Licence MIT. [primary, summary] — [dotnet/runtime, SymbolicRegexThresholds.cs](https://github.com/dotnet/runtime/blob/main/src/libraries/System.Text.RegularExpressions/src/System/Text/RegularExpressions/Symbolic/SymbolicRegexThresholds.cs)
- **Unsupported constructs and the cost of laziness (2022-05-12):** atomic groups, backreferences, balancing groups, conditionals, lookarounds and `\G` are unsupported, and the option cannot be combined with `RightToLeft` or `ECMAScript`. Building the graph lazily is most of the cost. On `^(\w\d|\d\w){n}$` (n = 10 to 30), cold calls took about 0.09-0.17 ms and warm calls about 0.00-0.01 ms. `a.*b` on a matching input took 43.08 ns backtracking against 5,541.18 ns NonBacktracking; on a non-matching input, 44,888.64 ns against 5,514.10 ns. [primary, summary; self-reported] — [S. Toub, "Regular Expression Improvements in .NET 7"](https://devblogs.microsoft.com/dotnet/regular-expression-improvements-in-dotnet-7/)
- **Measured speed:** [self-reported]
  - On 15 patterns over Mark Twain's works across 16 languages' standard matchers, NonBacktracking ranked 3rd by average time. Rust would have been "a clear winner if not for the pattern `[a-q][^u-z]{13}x`" (a 2^13 state factor).
  - Word-phrase matching (184 patterns, 5 MB): geometric mean 4.7x and total 24x faster than .NET Compiled.
  - CredScan (188 repositories, 15 GB): 26% and 9% faster overall than the None and Compiled engines. On small repositories, though, None was faster because of initialisation overhead across hundreds of patterns: "We believe the alphabet compression step described in Section 5.1 to be the main contributor."

  [primary, read] — [Moseley et al. 2023, §7](https://microsoft.com/en-us/research/uploads/prod/2023/04/pldi23main-p249-final.pdf)
- On the RE# authors' baseline suite, each engine's slowdown against the best engine per benchmark (lower is better) is: rust/regex 2.54, dotnet NonBacktracking 9.14, re2 12.3. [primary, summary; self-reported] — [RE# arXiv 2407.20479, Fig. 5](https://arxiv.org/html/2407.20479v1)

## 3. RE# (POPL 2025) and its follow-ups: which lookarounds, why restricted, and what that means for ECMAScript patterns

### Takeaway
RE# adds intersection, complement and a *restricted* class of lookarounds to derivative matching.
- **Semantics:** leftmost-longest (POSIX), not ECMAScript's leftmost-first.
- **Complexity:** a single match is linear in the input. All-matches can be quadratic, which the 2026 Rust rewrite fixes behind an opt-in hardened mode. The state space can still be exponential in the pattern, and the paper has no NFA fallback.
- **Lookarounds:** a lookbehind may appear only as a prefix of the match and a lookahead only as a suffix, with no nesting.

The Rust rewrite (resharp, MIT, 2026) lifts most of the lookahead restriction. It still rejects nested lookarounds, lookarounds inside complement or a star, and ambiguous lookbehinds. For JSON Schema's is-match on anchored patterns, the common "several leading lookaheads, then a body" shape (password-style rules) maps exactly onto intersection, which derivatives handle natively. Arbitrary ECMAScript lookarounds (nested, inside quantifiers, holding captures used by backreferences) fall outside RE#'s class.

### Cited findings
- **Grammar and normal form (§4.1-4.2):** R ::= E | R1&R2 | (?<=E)·R | (?<!E)·R | R·(?=E) | R·(?!E), where E has no lookarounds. Theorem 1 gives a normal form (?<=B)·E·(?=A). Negative lookarounds are rewritten through complement and the anchors `\A`, `\z`. A lookahead inside the match is expressed with intersection: `(?=.*[a-z])\w*` becomes `.*[a-z].*&\w*`. The stated reason for the restriction is that lookbehinds "are only allowed to match context before the actual match". [primary, summary] — [I. E. Varatalu, M. Veanes, J. Ernits, "RE#: High Performance Derivative-Based Regex Matching with Intersection, Complement, and Restricted Lookarounds", POPL 2025, DOI 10.1145/3704837; arXiv 2407.20479](https://arxiv.org/html/2407.20479v1)
- **Algorithm (§4.7-4.9, §5):** LLMatch finds the leftmost start with a reverse pass, then the longest end with a forward pass. Theorem 4 makes it linear in |s|. All-matches "may in the worst case be quadratic". The DFA state space "can still grow exponentially with respect to the size of the regex in the worst case". `|` and `&` are treated as ACI, which keeps the state space finite. Lookahead offset sets are shared through a builder and compared by pointer, which the paper says makes a memory difference of "several orders of magnitude". There is no NFA fallback. Very small regexes are compiled to full DFAs. [primary, summary] — [RE#, arXiv 2407.20479](https://arxiv.org/html/2407.20479v1)
- **Counting in RE#:** E{m,n} = E{m}·(E|ε){n−m}, with δx(R{m}) = δx(R)·R{m−1}. There is no counter data structure. The authors call adapting counting sets to location derivatives "an intriguing open problem" (§7). Backreferences "fall outside the scope". Eliminating quadratic all-matches behaviour for lookaheads is left as future work (§6.2.6). [primary, summary] — [RE#](https://arxiv.org/html/2407.20479v1)
- **Evaluation:** Threadripper 3960X; slowdown versus the best engine per benchmark (lower is better). [self-reported]

  | Suite | RE# | rust/regex | hyperscan | .NET Compiled | pcre2/jit | .NET NonBacktracking | re2 |
  |---|---|---|---|---|---|---|---|
  | Baseline | 1.48 | 2.54 | 2.76 | 5.29 | 7.86 | 9.14 | 12.3 |
  | Extended | 1.09 | 29.5 | 3.77 | 41.3 | 20 | 10.7 | 48.9 |

  RE# was about 3x slower than rust/regex on a Russian literal-alternation benchmark. It uses vectorised prefilters and Teddy for literal sets of up to about 20 strings. [primary, summary] — [RE#, §5-6](https://arxiv.org/html/2407.20479v1). Earlier preprint: [arXiv 2309.14401](https://arxiv.org/abs/2309.14401).
- **resharp (Rust rewrite; licence MIT; v0.7.7, 2026-11-05):** dependencies are `resharp-algebra`, `resharp-parser`, `rustc-hash`, and optionally `bincode`, `pcre2` and `serde`. Per the author, the parser builds on `regex-syntax`. The author's blog post of 2026-03-08 describes:
  - symbolic derivatives with transition regexes instead of the F# version's minterm-compressed derivatives, so minterms "come for free";
  - character sets as 256-bit bitvectors over bytes (UTF-8 aware), and 16-bit state ids;
  - an error, not a silent fallback, when state capacity or lookahead context distance is exceeded;
  - lookahead restrictions lifted, "so you can use them freely".

  The post reports (Rust `regex` in parentheses) 505 MiB/s (0.03) on a case-insensitive dictionary and 13.8 GiB/s (39.0) on the literal "Sherlock Holmes"; a later update says the literal gaps have closed. [primary, summary; self-reported] — [blog](https://iev.ee/blog/symbolic-derivatives-and-the-rust-rewrite-of-resharp/); [crate](https://docs.rs/crate/resharp/latest); [repository](https://github.com/ieviev/resharp). The .NET implementation is also MIT. [primary, summary] — [resharp-dotnet](https://github.com/ieviev/resharp-dotnet)
- **resharp documentation, syntax:** "No nested lookarounds", "No lookarounds inside complement (`~(...)`) or stars `*`", "No ambiguous lookbehinds" (`(?<=A)abc|(?<=C)abcd` is rejected). Backreferences and lazy quantifiers are unsupported. `^` and `$` are multiline by default. `\w` and `\b` cover only U+0000..U+07FF by default; full Unicode needs `\p{..}` or `UnicodeMode::Full`. [primary, summary] — [docs/syntax.md](https://github.com/ieviev/resharp/blob/main/docs/syntax.md)
- **resharp documentation, features and README:** "`is_match` is **always linear** in the default engine too"; it stops at the first match and never runs the reverse pass. Hardened mode makes all match-collecting APIs O(N·S), with N the input length and S the DFA states. It was 3x to 8.7x slower on prose and up to about 1,125x faster on `.*[^A-Z]|[A-Z]` at 50,000 characters. `lookahead_context_max` defaults to 800. A README table (Ryzen 7 5800X) gives `^$` validation at 2.76 ns against `regex` at 18.05 ns. [primary, summary; self-reported] — [docs/features.md](https://github.com/ieviev/resharp/blob/main/docs/features.md); [README](https://docs.rs/crate/resharp/latest/source/README.md)
- **Formal follow-ups:**
  - A Lean 4 formalisation of a location-and-symbolic-derivative matcher with intersection, complement and lookarounds, proved correct against the standard semantics. [secondary] — [E. Zhuchko, M. Veanes, G. Ebner, CPP 2024, DOI 10.1145/3636501.3636959](https://doi.org/10.1145/3636501.3636959)
  - Decision procedures for ERE#, built on a normal-form theorem formalised in Lean. [secondary] — [I. E. Varatalu, M. Veanes, E. Zhuchko, J. Ernits, "Regex Decision Procedures in Extended RE#", CAV 2025, DOI 10.1007/978-3-031-98682-6_7](https://doi.org/10.1007/978-3-031-98682-6_7)
  - The Lean finiteness proof (ITP 2025) is in section 1.

### Inferences
- For is-match without backreferences, ECMAScript's ordered choice, greediness and capture rules change *which* match is reported, not *whether* one exists. That is what Moseley et al. prove for their class, which has no lookarounds and no backreferences. It stops being true once a backreference reads a capture set inside a lookaround or a quantifier.
- JSON Schema patterns carry no flags. For `^(?=X1)(?=X2)B$` with no backreferences in X1, X2 or B, each lookahead sees the same whole string that `B` must match, so the pattern equals `^(X1·Σ*) & (X2·Σ*) & B$`. Here Σ is any code point, including line terminators. That rewrite is exact and needs no lookaround machinery. Unanchored or mid-pattern lookarounds need RE#-style context handling, resharp's extension, or the oracle methods of section 4.

## 4. Lookahead and lookbehind beyond RE#: derivatives with lookahead, and linear-time lookarounds by oracles

### Takeaway
Derivatives extend to lookahead. Miyazaki and Minamide model a lookahead language as a finite union of A×B pairs of regular languages, and show finitely many derivatives up to an equivalence, hence a DFA. The linear-time results that cover *unrestricted* lookarounds do not use derivatives. They precompute an oracle (one pass per lookaround direction, an O(n) buffer, then a main NFA pass): Mamouras-Chattopadhyay (POPL 2024, with a Coq-verified version at CPP 2025) and Barrière-Pit-Claudel (PLDI 2024, ECMAScript-specific, partly merged into V8). The cost is losing streaming, which does not matter for short JSON strings.

### Cited findings
- Lookahead derivatives: two kinds of left quotient for languages with lookahead, finitely many derivatives up to an equivalence, conversion to DFAs. The work builds on Morihata's Thompson-style construction. [secondary] — [T. Miyazaki, Y. Minamide, "Derivatives of Regular Expressions with Lookahead", JIP 27:422-430, 2019, DOI 10.2197/ipsjjip.27.422](https://doi.org/10.2197/ipsjjip.27.422)
- Oracle NFAs: ε-transitions guarded by oracle queries that give each lookaround's truth value at each position; O(m·n) time. [secondary] — [K. Mamouras, A. Chattopadhyay, "Efficient Matching of Regular Expressions with Lookaround Assertions", POPL 2024](https://popl24.sigplan.org/details/POPL-2024-popl-research-papers/94/Efficient-Matching-of-Regular-Expressions-with-Lookaround-Assertions). A Rust `regex` discussion notes that with both lookahead and lookbehind the approach "no longer supports streaming": each direction needs its own pass plus an O(n) buffer. A streaming-lookbehind pull request was opened in May 2025. [primary, summary] — [rust-lang/regex discussion #1153](https://github.com/rust-lang/regex/discussions/1153)
- The verified follow-up gives a purely functional algorithm that "runs in time linear in both the size of the regular expression as well as the input string", with a Coq formalisation. Its repository holds Coq proofs and extracted Haskell and declares no licence. [primary, summary] — [A. Chattopadhyay, A. W. Li, K. Mamouras, "Verified and Efficient Matching of Regular Expressions with Lookaround", CPP 2025](https://popl25.sigplan.org/details/CPP-2025-papers/14/Verified-and-Efficient-Matching-of-Regular-Expressions-with-Lookaround); [Agnishom/lregex](https://github.com/Agnishom/lregex)
- JavaScript linear lookarounds: the paper claims "the first nonbacktracking algorithms for matching lookarounds in linear time".
  - One algorithm handles captureless lookbehinds in any regex language.
  - The other handles unrestricted JS lookaheads and lookbehinds using the "Capture Reset" property (§3.2: entering a quantifier resets the captures defined inside it).
  - Building the oracle costs O(|r|×|s|) time and O(ℓ(r)×|s|) extra space, where ℓ is the number of lookarounds.
  - Counted repetitions are supported "by repeating the sub-expression".
  - Before the paper's changes, V8's linear engine lacked backreferences and lookarounds; some of the algorithms were merged into V8.

  [primary, summary] — [A. Barrière, C. Pit-Claudel, "Linear Matching of JavaScript Regular Expressions", PLDI 2024, DOI 10.1145/3656431; arXiv 2311.17620](https://arxiv.org/html/2311.17620v2)
- V8's experimental linear engine (2021) excluded backreferences, lookarounds and large or deeply nested finite repetitions such as `/a{200,500}/`. It could be enabled as a fallback after 50,000 backtracks (the default threshold, behind a flag). Irregexp is "orders of magnitude faster than the new engine on most common patterns". [primary, summary] — [M. Bidlingmaier, "An additional non-backtracking RegExp engine", V8 blog, 2021-01-11](https://v8.dev/blog/non-backtracking-regexp)

## 5. Large Unicode alphabets in derivative engines: minterms, derivative classes, bytes

### Takeaway
There are three approaches in practice:
- per-state derivative classes (ORT);
- global minterms of the pattern's predicates, computed once at compile time (SRM and .NET, over UTF-16, with BDDs);
- byte-level automata over UTF-8 with byte classes (Rust `regex`; resharp's 256-bit sets).

The costs are per-pattern initialisation (the main CredScan overhead in .NET) and pattern size when Unicode classes are lowered to UTF-8 byte sequences. Rust `regex` warns that Unicode classes combined with counted repetition are slow. resharp narrows `\w` and `\b` to two-byte UTF-8 by default.

### Cited findings
- ORT derivative classes: section 1. .NET minterms, BDDs and CredScan initialisation cost: section 2. [primary, read]
- Rust `regex`: "Since \w is Unicode aware, this generates a regex that can match approximately 140,000 distinct codepoints". With `size_limit(45_000)`, `\w` fails to build. Unicode classes "can cause searches to be quite slow in some cases", "especially" with counted repetitions. Licence MIT OR Apache-2.0. [primary, summary] — [regex 1.13.1, RegexBuilder](https://docs.rs/regex/latest/regex/struct.RegexBuilder.html); [crate documentation, "Untrusted input"](https://docs.rs/regex/latest/regex/index.html); [repository](https://github.com/rust-lang/regex)
- The lazy DFA's transition table size "can be reduced drastically" with byte classes. [primary, summary] — [regex-automata 0.4, hybrid::dfa::Config](https://docs.rs/regex-automata/latest/regex_automata/hybrid/dfa/struct.Config.html)

### Inferences
- When classes are sets of code-point intervals, k classes with E interval endpoints in total cut the code-point line into at most 2E+1 cells. So the minterm count is linear in pattern size and is computed by sorting endpoints. The 2^k worst case of a general Boolean algebra (the reason .NET and SRM need a minterm algorithm over BDDs) does not arise.
- ECMAScript's `u` flag works on code points, and `v`'s class set operations (intersection, subtraction) are interval-set operations. A code-point alphabet with an ASCII fast table and a sorted-interval lookup for the rest avoids lowering `\p{…}` to UTF-8 byte automata. It costs a binary search per non-ASCII character, which needs measuring.

## 6. Counting: bounded repetition, state explosion, counting-set automata, and what engines do about large counters

### Takeaway
Bounded repetition is the known weak point of every automata-based matcher:
- the minimal DFA of `.*a.{k}` has more than 2^k states;
- NFA size and per-character cost grow with the bound;
- nested bounds are exponential in the pattern text (`a{5}{5}{5}{5}{5}{5}` = `a{15625}`).

Production engines respond with compile-time size limits and runtime cache limits:
- RE2 rejects counts above 1000;
- Rust `regex` fails compilation at `size_limit`;
- .NET throws `NotSupportedException` above an estimated size of 10,000;
- V8's linear engine rejected large finite repetitions.

Counting-set automata, and their synchronising extension, match in time independent of the bounds for a class that covers almost all flat counting seen in practice. Neither has been combined with derivatives. Derivatives expand counters only as far as the input demands. For anchored patterns like `^.{1,255}$` that means at most one state per counter value actually reached.

### Cited findings
- **"Counting in regexes considered harmful" (USENIX Security 2022).** [primary, read] — [L. Turoňová, L. Holík, I. Homoliak, O. Lengál, M. Veanes, T. Vojnar, "Counting in Regexes Considered Harmful: Exposing ReDoS Vulnerability of Nonbacktracking Matchers", USENIX Security 2022](https://www.usenix.org/conference/usenixsecurity22/presentation/turonova); [PDF](https://ondrik.github.io/publications/usenix-security22-counting-redos.pdf)
  - *Corpus:* 609,992 regexes (GitHub projects, intrusion detection systems, RegExLib, Stack Overflow, industry). 443,265 are supported by the tool; 47,513 of those contain bounded repetition; 8,099 have upper bounds summing above 20.
  - *DFA size:* the share with more than 1,000 DFA states is 0.04% without counters, 0.8% with bounds summing to 20 or less, and 20% (1,600) above 20.
  - *Worked example:* the minimal DFA of Snort's `%[^\x0d\x0a]{1000}` has more than 2^1000 states.
  - *Baseline:* mean time on random 50 MB text was grep 0.04 s, Rust 0.07 s, Hyperscan 0.07 s, RE2 0.14 s, SRM 1.02 s.
  - *Attacks (texts generated by GadgetCA's COUNTING strategy):* above 100 s absolute time, 110 texts for RE2, 96 for Rust and 272 for SRM; above 100x the matcher's average, 742, 1,016 and 300. On NVIDIA BlueField-2 the worst slowdown was 2,194x.
  - *Mitigations (§7):* "(i) setting a resource limit (e.g., a timeout) and (ii) limiting the size of the input (e.g., to the first 100 characters)", or a matcher that handles counting efficiently.
  - GadgetCA's licence was not checked.
- **Counting-set automata (OOPSLA 2020):** regexes go to counting automata by an Antimirov-style translation, then are determinised into automata whose registers hold *sets* of bounded integers, updated in constant time. The size is independent of the repetition bounds. [secondary] — [L. Turoňová, L. Holík, O. Lengál, O. Saarikivi, M. Veanes, T. Vojnar, "Regex Matching with Counting-Set Automata", OOPSLA 2020, DOI 10.1145/3428286](https://doi.org/10.1145/3428286)
- **Synchronising counting (FoSSaCS 2023):**
  - Matching "linear in the length of the text and independent of the repetition bounds, has been an open problem for at least two decades".
  - With k counters of maximum bound ℓ, NFA states grow to O(mℓ^k) and the per-character cost to O((mℓ^k)²). Bounds "easily reach thousands, in extreme tens of millions (in real-life XML)".
  - The OOPSLA 2020 construction handles `.*a{5}` and `(ab){5}` but not `.*(aa){5}` or `.*(ab){5}`. The synchronising class fixes this for flat counting: "99.6 % of non-trivial flat counting was synchronizing and 99.2 % was letter-marked".

  [primary, read] — [L. Holík, J. Síč, L. Turoňová (published version: L. Holíková), T. Vojnar, FoSSaCS 2023, DOI 10.1007/978-3-031-30829-1_19; arXiv 2301.12851](https://arxiv.org/abs/2301.12851)
- **Bit-vector automata (OOPSLA 2023):** nondeterministic bit vector automata, "expressively equivalent to nondeterministic counter automata with bounded counters". For a class of patterns, matching time is "independent from the repetition bounds"; implemented as BVA-Scan. [primary, summary] — [A. Le Glaunec, L. Kong, K. Mamouras, "Regular Expression Matching using Bit Vector Automata", OOPSLA 2023, DOI 10.1145/3586044](https://doi.org/10.1145/3586044)
- **Sparse counting sets (2026):** keep "only essential counter values" to cut the cost of replicating counting sets on branching transitions. [primary, summary] — [M. Berglund, B. van der Merwe, S. Sung, "Efficient Regex Matching with Sparse Counting-Sets", NCMA 2026, EPTCS 446; arXiv 2606.26679](https://arxiv.org/abs/2606.26679)
- **RE2** rejects `x{n,m}`, `x{n,}` and `x{n}` with a minimum or maximum count above 1000; it also lists all lookarounds and backreferences as NOT SUPPORTED. Licence BSD-3-Clause. [primary, summary] — [RE2 Syntax wiki](https://github.com/google/re2/wiki/Syntax); [repository](https://github.com/google/re2)
- **Rust `regex`** gives a worst case of "a `O(m * n)` worst case time and space bound" for `is_match`, `find` and `captures`, and O(m·n²) for iterators. It warns that "it isn't enough to locally limit the size of each repetition" because stacked repetitions grow exponentially. `[01]*1[01]{N}` would give a full DFA exponential in N; the lazy DFA avoids building it, but its cache can still fill. When cache clearing happens too often, the meta engine "will stop using the lazy DFA and switch over to a different regex engine". [primary, summary] — [regex crate documentation](https://docs.rs/regex/latest/regex/index.html); [regex-automata meta::Config](https://docs.rs/regex-automata/latest/regex_automata/meta/struct.Config.html); [hybrid::dfa::Config](https://docs.rs/regex-automata/latest/regex_automata/hybrid/dfa/struct.Config.html)
- **Bitcoded derivatives with aggressive simplification** stay finitely bounded in size, proved in Isabelle/HOL. The syntax includes `r{n}`. The paper cites Björklund et al. for counters of up to ten million in schema definitions. [secondary] — [C. Tan, C. Urban, "POSIX Lexing with Bitcoded Derivatives", ITP 2023, DOI 10.4230/LIPIcs.ITP.2023.27](https://doi.org/10.4230/LIPIcs.ITP.2023.27)

## 7. ReDoS defences in engines: memoization, budgets, timeouts and fallbacks

### Takeaway
Backtracking engines now defend themselves in three ways:
- memoization (Ruby 3.2 by default; Davis et al.'s selective schemes; Java's bounded caching);
- step budgets (Perl, PHP, and V8's backtrack count before switching to its linear engine);
- timeouts (.NET, Ruby).

None gives linear time for every pattern. Memoization costs O(|Q|·|w|) space per match. Its extension to lookarounds is contested, and with backreferences it is only polynomial, with an exponent that grows with the number of capture groups. For ecma-regex, backreferences are the one ECMAScript feature with no linear algorithm (their general matching problem is NP-complete).

### Cited findings
- **Selective memoization (IEEE S&P 2021):** "up to 10% of regexes have super-linear worst-case behavior in typical regex engines". "Full memoization is sound and compatible, but its space costs are too high." Selective memoization "lowers the space cost of memoization by an order of magnitude for the median regex", and run-length encoding lowers it "to constant for 90% of regexes".
  - *Lookaround (§IX):* O(|Q|²×|w|) time and O(|Q|×|w|) space.
  - *Backreferences:* general matching is NP-complete. Memoization gives O(|Q|²×|w|^(2+2|CG|)) time and O(|Q|×|w|^(1+2|CG|)) space, where CG is the capture-group vector; only backreferenced groups need tracking.
  - *Bounded repetition* is expanded as `A{m,n}` → `A…A(A(…)?)?`.
  - *Existing partial memoization:* Perl's undocumented "super-linear cache" is unsound and limited to 16 vertices. RE2's bit-state backtracker memoizes up to 32 KB of positions, so it works only while |Q|×|w| ≤ 32 KB.
  - The prototype is MIT-licensed.

  [primary, read] — [J. C. Davis, F. Servant, D. Lee, "Using Selective Memoization to Defeat Regular Expression Denial of Service (ReDoS)", IEEE S&P 2021, DOI 10.1109/SP40001.2021.00032](https://www3.cs.stonybrook.edu/~dongyoon/papers/SP-21-Memoization.pdf); [prototype](https://github.com/PurdueDualityLab/memoized-regex-engine)
- **Linear-time memoized backtracking for look-around and atomic grouping (ESOP 2024):** on Davis et al.'s lookaround claim, "we believe that remembering these results does not lead to linear-time complexity", and the prototype is "linear time but not always correct". Java has used memoization "Since Java 14", which is "not enough to completely prevent ReDoS". Backreferences are excluded as NP-complete. [primary, summary] — [H. Fujinami, I. Hasuo, ESOP 2024, DOI 10.1007/978-3-031-57267-8_4; arXiv 2401.12639](https://arxiv.org/html/2401.12639v2)
- **Ruby 3.2 (2022-12-25):** memoization lets "most Regexp matching (about 90% in our experiments)" run in linear time. Back-references, look-around and a "huge fixed number of repetitions" are excluded. Memory is proportional to input length per match ("at most 10 times as much memory as the input length"). `Regexp.timeout` covers the rest. [primary, summary] — [Ruby 3.2.0 release notes](https://www.ruby-lang.org/en/news/2022/12/25/ruby-3-2-0-released/)
- **Minimum-feedback-node memoization (2026):** selective memoization at a minimum feedback vertex set of the automaton, compared with existing schemes on Thompson and Glushkov automata. [primary, summary] — [M. Berglund, B. van der Merwe, I. le Roux, "Selective Memoization for Efficient Backtracking Regular Expression Matching", NCMA 2026; arXiv 2606.26678](https://arxiv.org/abs/2606.26678)
- **.NET timeouts:** the default is `InfiniteMatchTimeout`. Timeouts can be set per object or per application domain (`REGEX_DEFAULT_MATCH_TIMEOUT`) and raise `RegexMatchTimeoutException`. [primary, summary] — [Regex.MatchTimeout](https://learn.microsoft.com/dotnet/api/system.text.regularexpressions.regex.matchtimeout)
- **SoK (ASIA CCS 2025):** mainstream engines' defences "do not always reduce the time complexity to linear"; "exponential behavior is resolved in C# and JavaScript but persists in Ruby and Java". By engine: Java has used bounded caching since Java 9, undocumented; PHP and Perl have counter-based caps; Python has no defence; Go and Rust are classed ReDoS-safe. There is no consensus on what a vulnerability is: instruction thresholds in the reviewed papers range from 10^5 to 10^10. nginx and Tomcat cap HTTP headers at 8K. [primary, summary] — [M. Bhuiyan, B. Çakar, E. Burmane, J. C. Davis, C.-A. Staicu, "SoK: A Literature and Engineering Review of Regular Expression Denial of Service (ReDoS)", ASIA CCS 2025, DOI 10.1145/3708821.3733912; arXiv 2406.11618](https://arxiv.org/html/2406.11618v4)
- **Backreference-induced ReDoS (preprint, 2026):** the authors present it as the first systematic study. It finds 45 previously unknown vulnerabilities in Snort rules, with super-linear behaviour even where the usual ambiguity analysis finds none, and alerts bypassed by triggering PCRE's match limit. [primary, summary] — [Y. Liu, B. Çakar, A. Agrawal, M. Seo, J. C. Davis, D. Lee, arXiv 2602.21459](https://arxiv.org/abs/2602.21459)
- **JSON Schema context (Ajv):** "Ajv treats JSON schemas as trusted as your application code"; Node's default engine "has exponential worst-case performance"; RE2 can be plugged in through `code.regExp`; `maxLength` "can help mitigate it". [primary, summary] — [Ajv security considerations](https://ajv.js.org/security.html)

## 8. How common super-linear and counting regexes are

- **FSE 2018:** over 4,000 unique super-linear regexes across npm and PyPI, nearly 300 of them exponential, affecting over 10,000 modules. Disclosures went to 284 modules, of which 48 were repaired. The common anti-patterns are "necessary, but not sufficient" signals. Developers fix by revising the regex more often than by truncating input. [primary, read] — [J. C. Davis, C. A. Coghlan, F. Servant, D. Lee, "The Impact of Regular Expression Denial of Service (ReDoS) in Practice", ESEC/FSE 2018, DOI 10.1145/3236024.3236027](https://doi.org/10.1145/3236024.3236027)
- **FSE 2019:** 537,806 regexes from 193,524 projects in eight languages. Most compile across languages, but "15% exhibit semantic differences across languages and 10% exhibit performance differences across languages". Engine bugs were found in V8, Python, Ruby and Rust. [primary, summary] — [J. C. Davis, L. G. Michael IV, C. A. Coghlan, F. Servant, D. Lee, "Why Aren't Regular Expressions a Lingua Franca?", ESEC/FSE 2019, DOI 10.1145/3338906.3338909; arXiv 2105.04397](https://arxiv.org/abs/2105.04397)
- **ICSE 2022:** of 1,000 services' HTML forms and 475 APIs, 355 services published regexes, 17 published unsafe ones, and 6 were vulnerable to ReDoS through their APIs. [secondary] — [E. Barlas, X. Du, J. C. Davis, "Exploiting Input Sanitization for Regex Denial of Service", ICSE 2022, DOI 10.1145/3510003.3510047](https://arxiv.org/abs/2303.01996)
- **Counting prevalence:** about 10.7% of the supported corpus has bounded repetition (47,513 of 443,265) (section 6). [primary, read]
- **Detector disagreement (preprint, 2026):** five public detection tools "exhibit substantial disagreement on whether or not a given regex is vulnerable". [primary, summary] — [N. I. Mahassadi, R. Khoury, J. Vallé, A. Hamou-Lhadj, arXiv 2609.10294](https://arxiv.org/abs/2609.10294)

## 9. Static ReDoS analysis, and whether it matters to an engine that is linear by construction

### Takeaway
Almost all static ReDoS work models backtracking engines through NFA ambiguity. Two tools target automata-based engines: GadgetCA (2022) and EvilStrGen (2024). For a linear engine, these tools matter in three narrow ways:
- as generators of worst-case inputs for its own tests and benchmarks (counter-driven state explosion, cache thrashing);
- as cheap compile-time predictors for choosing a path up front;
- for reporting patterns that land on a super-linear fallback (backreferences, if supported).

They are not needed to accept or reject patterns.

### Cited findings
- Ambiguity of NFAs estimates the worst-case matching time of a backtracking matcher. [secondary] — [N. Weideman, B. van der Merwe, M. Berglund, B. Watson, CIAA 2016, DOI 10.1007/978-3-319-40946-7_27](https://doi.org/10.1007/978-3-319-40946-7_27); earlier [M. Berglund, F. Drewes, B. van der Merwe, EPTCS 2014, arXiv 1405.5599](https://arxiv.org/abs/1405.5599)
- Rexploiter identifies vulnerable regexes and whether an "evil" input can reach them; it "found 41 exploitable security vulnerabilities in Java web applications". [primary, read] — [V. Wüstholz, O. Olivo, M. J. H. Heule, I. Dillig, "Static Detection of DoS Vulnerabilities in Programs that use Regular Expressions", TACAS 2017, DOI 10.1007/978-3-662-54580-5_1](https://www.cs.utexas.edu/~isil/redos.pdf)
- RXXR reduces exponential ReDoS to reachability, with correctness proved through a substructural calculus of search trees. [secondary] — [A. Rathnayake, H. Thielecke, arXiv 1405.7058](https://arxiv.org/abs/1405.7058); [Kirrage, Rathnayake, Thielecke, NSS 2013, DOI 10.1007/978-3-642-38631-2_11](https://doi.org/10.1007/978-3-642-38631-2_11)
- ReScue uses genetic search plus pumping to generate attack strings (49% more than the prior best on 29,088 regexes). [secondary] — [Y. Shen et al., ASE 2018](https://dblp.org/rec/conf/kbse/Shen000ML18.html). ReDoSHunter reports "100% precision and 100% recall" on three datasets and 28 new vulnerabilities (26 CVEs). [primary, summary] — [Y. Li et al., USENIX Security 2021](https://www.usenix.org/conference/usenixsecurity21/presentation/li-yeting). RegexScalpel localises and repairs vulnerable sub-patterns; one of its claims is disputed in a published note. [secondary] — [Y. Li et al., USENIX Security 2022](https://www.usenix.org/conference/usenixsecurity22/presentation/li-yeting); [Terauchi note](https://terauchi.w.waseda.jp/papers/remedy_note.html)
- Parolini and Miné give a sound abstract-interpretation analysis for exponential ReDoS (the tool is `rat`, without false negatives). [secondary] — [F. Parolini, A. Miné, TASE 2022](https://www-apr.lip6.fr/~mine/publi/article-parolini-al-tase22.pdf)
- ReDoS on non-backtracking engines: EvilStrGen uses incremental determinisation. It was evaluated on 736,535 unique regexes and found 34 vulnerabilities in 85 projects. [primary, summary] — [W. Su, H. Huang, R. Li, H. Chen, T. Ge, "Towards an Effective Method of ReDoS Detection for Non-backtracking Engines", USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/su-weihao)
- A cheap predictor: Turoňová et al. treat a regex as safe if DFA construction stops below 1,000 states. That missed only 24 of about 2,000 vulnerable cases (6 for grep, 18 for Rust, none for RE2, CA, Hyperscan or SRM). [primary, read] — [USENIX Security 2022, §6.4](https://ondrik.github.io/publications/usenix-security22-counting-redos.pdf)

## 10. Fit for safe Rust with no dependencies: canonicalisation, hashing, memory per state, compile-once-match-many, short strings

### Takeaway
Derivative engines suit safe Rust structurally: terms in an arena indexed by integers, hash-consed so that equal ids mean equal terms, and states as dense rows indexed by minterm. The awkward parts are elsewhere:
- **Hashing:** `HashMap` is not in `alloc`, and std's HashDoS-resistant default needs OS randomness.
- **Mutable cache:** the lazy cache must be mutable during matching.
- **First-visit cost:** computing a state for the first time costs far more per character than an NFA step, so an attacker-chosen input can force a new state at every character (cache thrashing).
- **Initialisation:** per-pattern setup (minterms) is measurable.

For short strings and compile-once-match-many, a warm cache is a table walk. The .NET and resharp numbers show both the cold/warm gap and that anchored validation of tiny inputs can be faster than a PikeVM.

### Cited findings
- Interning and flat state arrays: .NET (section 2). Pointer-equality sharing of lookahead offset sets, with "several orders of magnitude" less memory: RE# §4.7.1. A finite map keyed by expression: ORT §4.1. [primary, read / primary, summary]
- `alloc::collections` has `BTreeMap` and `BTreeSet` but no `HashMap`, because `RandomState` needs OS-provided randomness. [primary, summary] — [alloc::collections](https://doc.rust-lang.org/alloc/collections/index.html). std's `HashMap` "uses a hashing algorithm selected to provide resistance against HashDoS attacks". Faster hashers "will typically _not_ protect against attacks such as HashDoS". [primary, summary] — [std HashMap](https://doc.rust-lang.org/std/collections/struct.HashMap.html). resharp depends on `rustc-hash` (section 3).
- Lazy-DFA efficiency is measured in states built per byte: "Generally speaking, 2 is quite bad and it's likely that even a slower regex engine like the PikeVM would be faster." [primary, summary] — [regex-automata hybrid::dfa::Config](https://docs.rs/regex-automata/latest/regex_automata/hybrid/dfa/struct.Config.html)
- Cold against warm cost, and initialisation cost: .NET (section 2). Anchored validation of a tiny input: resharp `^$` 2.76 ns against `regex` 18.05 ns (section 3). [self-reported]
- Proof-friendliness:
  - Derivative engines have compact equational specifications and existing machine-checked developments: Lean finiteness (ITP 2025, read); Lean correctness with lookarounds (CPP 2024); Isabelle size bounds (ITP 2023).
  - Verbatim++ (Coq) is a verified derivative-based lexer; its optimised version runs effectively linear. [secondary] — [D. Egolf, S. Lasser, K. Fisher, CPP 2022](https://popl22.sigplan.org/details/CPP-2022-papers/24/Verbatim-Verified-Optimized-and-Semantically-Rich-Lexing-with-Derivatives)
  - ZipLex verifies linear-time lexing in Stainless/Scala, including "a standalone verified imperative hash table" used for memoization; it is "two orders of magnitude faster than Verbatim++". [primary, summary] — [S. Chassot, V. Kunčak, "Formally Verified Linear-Time Invertible Lexing", arXiv 2510.18479](https://arxiv.org/abs/2510.18479)

### Inferences
- A `BTreeMap` keyed by (operator, child ids) works in `no_std` + `alloc`. It needs no hashing, so there is no HashDoS surface, and each lookup costs O(log n) comparisons of small integer tuples. A hand-written open-addressing table in safe Rust is the alternative; with untrusted input it needs a per-instance seed or a degradation bound.
- A per-pattern cache needs interior mutability, or a caller-supplied `&mut Cache` as regex-automata does. The `forbid(unsafe_code)` and zero-dependency rules exclude lock-free sharing tricks. That makes a per-call or per-thread cache the plain design.

---

## Implications for ecma-regex

**Adopt**
- **One forward pass for is-match.** Run the automaton for Σ*·R (or for R when it is anchored) and stop at the first nullable state: no reverse pass, no priorities, no captures. Evidence: "The existence of a match … is independent of backtracking semantics" (Moseley et al. 2023, §3.3); resharp's `is_match` never runs the reverse pass (section 3); Rust `regex`'s `earliest(true)` keeps the O(m·n) bound (regex documentation).
- **A lazy DFA built from derivatives,** with interned terms and similarity rules (ACI or ADI, plus subsumption) applied in smart constructors. Cap the number of states and fall back to the Antimirov partial-derivative NFA, which gives a stated O(n·m) bound with m the expanded pattern size. Evidence: ORT §4.1; .NET's NFA mode and thresholds (section 2); Antimirov's state bound (section 1).
- **A compile-time limit on the expanded size of counted repetition,** with nesting multiplied through, that returns an error. Every surveyed linear engine has one: RE2 1000, Rust `size_limit`, .NET 10,000, V8 (section 6).
- **Minterms over code-point intervals, computed once at compile time,** with an ASCII lookup table. Measure initialisation separately, since it was the CredScan cost in .NET (Moseley et al., §7.3).
- **Leading lookaheads in fully anchored patterns become intersection,** which derivatives support natively (ORT §5.1; RE# §4.2). Inference in section 3.
- **GadgetCA- or EvilStrGen-style inputs and the 1,000-state DFA probe** in the test and benchmark suites (sections 6 and 9).

**Avoid**
- **Memoized backtracking as the main engine.** It costs O(|Q|·|w|) space per match; its linearity for lookarounds is disputed; its backreference bound is polynomial with an exponent in the number of groups (sections 7 and 8).
- **Timeouts as the guarantee.** They need a clock (absent in `no_std`), are non-deterministic, and the SoK finds defences built this way not linear (section 7).
- **Leftmost-longest semantics,** if ecma-regex ever reports matches: RE# and resharp differ from ECMAScript here (section 3). Is-match is unaffected.
- **Unseeded fast hashing of attacker-influenced terms** (section 10).

**Open**
- **Counting.** Option A: expand on demand through derivatives with a size cap. Option B: counting sets, whose integration with derivatives is "an intriguing open problem" (RE# §7). Which JSON Schema patterns overlap a prefix with a counted body (the exponential `.*a.{k}` shape), and how often, has not been measured.
- **Lookbehind, and lookarounds inside quantifiers.** Choose among RE#'s class, resharp's extension, the oracle passes (Barrière and Pit-Claudel; Mamouras and Chattopadhyay), and rejection. This needs a count of lookaround shapes in real schema corpora, which was not found in this search.
- **Backreferences.** Reject them, or give a fallback with a stated polynomial bound or a budget that returns an error. The 2026 study shows they create super-linear cases that ordinary ambiguity analysis misses (section 7).
- **At the cache limit, fall back or return an error?** .NET falls back to NFA mode; resharp returns an error (sections 2 and 3).
- **Choice of map:** `BTreeMap` or a seeded hash table for interning, measured on short strings (section 10).

## Candidate closed leads
- **Eager full-DFA construction for untrusted patterns.** The minimal DFA of `.*a.{k}` has more than 2^k states (Holík et al. 2023), and Snort's `%[^\x0d\x0a]{1000}` has more than 2^1000 (Turoňová et al. 2022). Only small patterns qualify (RE# §5.4).
- **Exact language equivalence for state identity.** It is PSPACE-hard (Moseley et al. §5.3) and non-elementary with complement (ORT §4). Similarity rules are sufficient and standard.
- **Timeouts or step budgets as the primary defence.** They are non-deterministic, need a clock, and do not give linear time (SoK 2025; V8's backtrack budget only selects an engine).
- **Taking `regex-syntax` or `rustc-hash` as resharp does.** This breaks the zero-dependency rule, and `rustc-hash` gives no HashDoS resistance (sections 3 and 10).
- **Static ReDoS detectors as an accept/reject gate.** Tools disagree substantially (Mahassadi et al. 2026), there is no agreed definition (SoK 2025), and a linear engine does not need one, except possibly for backreferences.

## What would be new
A negative search does not prove novelty. Each item names the nearest prior work found.
- **A derivative-based ECMA-262 matcher** with ECMAScript `u`-flag semantics (code-point alphabet, ECMAScript `\w`, `\b` and case folding) and lookarounds handled linearly. .NET NonBacktracking refuses the `ECMAScript` option; RE# and resharp use their own semantics (leftmost-longest, multiline by default, `\w` narrowed); Barrière and Pit-Claudel cover JavaScript lookarounds with an NFA and oracles, not derivatives.
- **A derivative engine in safe Rust with zero dependencies and `no_std` + `alloc`.** The nearest is resharp: Rust, MIT, with dependencies; its unsafe and `no_std` status was not checked.
- **Machine-checked properties of a derivative engine in Rust** (panic-freedom, termination, bounds on the state count). The nearest are Lean proofs of the algorithm (ITP 2025, CPP 2024), ZipLex in Stainless/Scala, Verbatim++ in Coq, and the Coq lookaround matcher (CPP 2025). No Rust development was found.
- **Counting sets inside derivatives.** Stated as open by the RE# authors (§7). The nearest are counting-set automata, synchronising counting and sparse counting sets (section 6).
- **A derivative lazy DFA for the main pattern combined with oracle passes for unrestricted lookarounds over short inputs.** The nearest are Barrière and Pit-Claudel 2024 and Mamouras and Chattopadhyay 2024, neither derivative-based.
