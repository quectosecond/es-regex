# Linear-time matching of ECMAScript regex features, the limits for backreferences, and the semantic corner cases, for an in-house ECMA-262 engine (ecma-regex)

Notes compiled 2026-11-07. Provenance tags used below:
- **[primary, read]**: the primary source (paper PDF, specification text or source file) was read directly.
- **[primary, summary]**: primary source, read only through a fetch tool's summary; short quotes in these entries were returned verbatim by the tool but were not checked against a rendered copy.
- **[secondary]**: aggregator, news item, blog or search-result summary. Not checked against the primary.
- **[self-reported]**: numbers published by a project's own authors, not independently reproduced.

"Inference" marks a conclusion drawn here from the cited sources, not stated by them. Nothing was built or run. Licences are noted for every code base described; the project takes ideas, never code. `|r|` is pattern size and `n` (or `|s|`) string length throughout.

---

## 1. Barrière and Pit-Claudel, "Linear Matching of JavaScript Regular Expressions" (PLDI 2024)

### Takeaway
Every ECMAScript feature except backreferences can be matched with captures and JavaScript's exact priority semantics in O(|r|·n) time, given counted repetitions expanded. Lookarounds take one extra O(|r|·n) oracle table, built in separate passes; captureless lookbehinds need no extra space and work for any regex language. The hard parts are JavaScript-specific: the empty check on nullable quantifier iterations, capture reset on each iteration, and the plus operator's first-iteration rule. A standard NFA simulation gets the empty check wrong. One case, the nullable lazy plus, is still open in linear time. Three of the algorithms were merged into V8's experimental engine.

### Cited findings
- **Publication:** Aurèle Barrière, Clément Pit-Claudel (EPFL), Proc. ACM Program. Lang. 8 (PLDI), Article 201, June 2024, DOI [10.1145/3656431](https://doi.org/10.1145/3656431); preprint [arXiv 2311.17620](https://arxiv.org/abs/2311.17620). The abstract claims "a larger-than-previously-understood subset of the language that can be matched with linear time guarantees" and "the first nonbacktracking algorithms" for linear-time lookarounds. [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Why backreferences are out:** linear engines rely on "uniform futures": "the future of a path prefix only depends on its current regex state and its current string position". With a backreference, "The future of a path may depend on its prefix". [primary, summary] — [arXiv HTML v2, §2](https://arxiv.org/html/2311.17620v2)
- **Empty check (§4.1):** "In JavaScript, optional repetitions of a quantifier cannot match the empty string" (§3.2). The uniform-futures technique does not obey this, and "the V8Linear engine (using NFA simulation) was incorrect". Example: `/(?:(?:a|ϵ)(?:ϵ|b))*/` on `"ab"`. The NFA simulation's top-priority result matches only `"a"`; JavaScript matches `"ab"` in two iterations. The fix duplicates regex states conceptually; the implementation gives each thread a boolean (`BeginLoop`/`EndLoop`). Cost: O(|r|·n). [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Capture Reset (§4.2):** "When entering a quantifier, the value of the capture groups defined inside that quantifier are reset to undefined", a property the paper calls "specific to the JavaScript regex language". It lowers captures-in-quantifiers from O(|r|²·n) in V8Linear to O(|r|·n). [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Lookarounds with captures (§4.3), three phases:** (1) build one boolean oracle row per lookaround, innermost first, each from one NFA pass over the string; (2) match the main expression forward, with `CheckOracle` reading the table; (3) re-run one simulation per outermost lookaround used by the winning match to rebuild its captures. Capture Reset guarantees "only its last visit can define the capture groups inside", which keeps phase 3 linear. Total: O(|r|·n) time plus O(|r|·n) oracle space. The fetched summary reports that §4.3.1 and §4.3.3 seem to state pass directions inconsistently; this was not resolved. [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Captureless lookbehinds (§4.4):** each lookbehind gets its own automaton, run in lockstep with the main one, writing a per-position table entry. "It does not use the Capture Reset property and is thus applicable to any regex language". O(|r|·n), no extra space. [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Plus (§4.5):** the usual linear construction of `r+` "does not implement the JavaScript plus semantics". The first iteration may match empty and later ones may not. A non-nullable plus in V8Linear was O(2^|r|·n); the new construction is O(|r|·n). "Matching nullable lazy plusses in linear time remains an open problem"; such plusses are 0.003% of the corpus. [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Counted repetition:** supported "by repeating the sub-expression", which "makes the regex and the matching time complexity grow with the counters". [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Capture-register structures (§4.6):** array O(|r|²·n) time and O(|r|²) space; linked list O(|r|·n) time and O(|r|·n) space; balanced tree O(|r| log|r|·n) time and O(|r|²) space. [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Corpus:** 1,536,196 of 1,755,587 regexes from earlier corpora (Davis et al.) parsed. Lookarounds appear in 5.19%, captureless lookbehinds in 1.48%, nullable quantifiers in 5,729 regexes, lazy nullable plus in 50. [primary, summary] — [arXiv HTML v2, §5](https://arxiv.org/html/2311.17620v2)
- **V8:** the nullable-quantifier fix, the linear non-nullable plus and the captureless-lookbehind algorithm were merged into V8's experimental engine ("V8Linear"). They were reviewed by V8 maintainers and tested against test262; the Capture Reset "clock" algorithm was then in progress. [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2311.17620v2)
- **Prototype:** RegElk (OCaml) implements the paper. Unsupported: backreferences, named groups, Unicode properties, flags. Its fuzzer compares against Irregexp in Node. **Licence: MIT.** [primary, read: LICENSE] — [RegElk](https://github.com/LindenRegex/RegElk)

---

## 2. V8's experimental linear-time engine and Irregexp's backtrack limit

### Takeaway
V8's linear engine is still opt-in on 2026-11-07. It accepts no `i`, `u` or `v` flag and only BMP code points. Lookaheads and capturing lookbehinds are accepted only behind a second experimental flag, and finite repetition is capped at a replication factor of 16. The fallback from Irregexp after 50,000 backtracks is also off by default. Irregexp itself has no default step limit; embedders can set one, and it returns "no match" when hit.

### Cited findings
- **2021 design:** Martin Bidlingmaier, "An additional non-backtracking RegExp engine", v8.dev, 2021-01-11, shipped with V8 8.8. It is an NFA simulation in the style of RE2 and Rust `regex`, with runtime "bounded by 𝒪(pattern.length * input.length)". Backreferences and lookarounds "cannot be supported without major changes that alter asymptotic worst-case complexity". Flags: `--enable-experimental-regexp-engine` enables the non-standard `l` flag. `--enable-experimental-regexp-engine-on-excessive-backtracks` falls back from Irregexp after `--regexp-backtracks-before-fallback` (default 50,000). Irregexp is "orders of magnitude faster than the new engine on most common patterns". [primary, summary] — [v8.dev blog](https://v8.dev/blog/non-backtracking-regexp)
- **Flags on V8 main, fetched 2026-11-07:** `enable_experimental_regexp_engine` and `enable_experimental_regexp_engine_on_excessive_backtracks` are `DEFINE_EXPERIMENTAL_FEATURE`. `default_to_experimental_regexp_engine` is `false`. `experimental_regexp_engine_capture_group_opt` is `false` ("enable time optimizations for the experimental regexp engine"), with a 1024 MB memory cap. `regexp_backtracks_before_fallback` is 50000. [primary, summary] — [src/flags/flag-definitions.h](https://raw.githubusercontent.com/v8/v8/main/src/flags/flag-definitions.h)
- **What the engine accepts, V8 main, 2026-11-07:** `kAllowedFlags` = global, sticky, multiline, dotAll, linear, so `i`, `u` and `v` are excluded, also through modifiers. `kMaxSupportedCodepoint = 0xFFFFu`. Backreferences are rejected ("can't be implemented without backtracking"). Possessive quantifiers and `v`-mode class strings are rejected. `kMaxReplicationFactor = 16` bounds `{m,n}` and nested replication. Lookarounds are rejected under `g` or `y`. Unless `experimental_regexp_engine_capture_group_opt` is on, the engine rejects "all lookaheads or capturing lookbehinds", so captureless lookbehinds are the default lookaround. [primary, summary] — [src/regexp/experimental/experimental-compiler.cc](https://raw.githubusercontent.com/v8/v8/main/src/regexp/experimental/experimental-compiler.cc)
- **Irregexp backtrack limit:** the embedder API `RegExp::NewWithBacktrackLimit(context, pattern, flags, uint32_t backtrack_limit)` is present from V8 11.3 through 13.6. Per the header comment, as reported by search, hitting the limit returns a match failure for that `Exec` call. The mjsunit test uses `(\d+)+x`: with limit 50 a long subject returns `null`, and 0 means no limit. [primary, summary for the declaration; secondary for the comment and the test] — [v8-regexp.h (V8 13.6)](https://v8docs.nodesource.com/node-24.1/d1/de7/v8-regexp_8h_source.html); [regexp-backtrack-limit.js](https://chromium.googlesource.com/v8/v8/+/1a4b5ed9c665f074f324974110ff982e92f6ca89/test/mjsunit/regexp-backtrack-limit.js)
- **Licence:** V8 is BSD-style. Its LICENSE file was not re-read for these notes.

---

## 3. Linear-time and memoised matching of lookaround

### Takeaway
Lookaround does not add expressive power to regular expressions. Every efficient method avoids compiling lookarounds into a DFA, which can be doubly exponential, and computes truth values per position instead. The methods are bottom-up oracle passes (Mamouras and Chattopadhyay; Barrière and Pit-Claudel), alternating automata run right to left (Berglund et al.), and memoised backtracking (Davis et al.; Fujinami and Hasuo; Ruby 3.2+). With lookaheads present, the oracle methods are not streaming. One verified linear matcher with lookarounds exists, in Coq, for set (leftmost-longest) semantics without captures. The Rust `regex` crate has had a captureless-lookbehind prototype in a fork since 2025.

### Cited findings
- **Mamouras and Chattopadhyay, POPL 2024** (PACMPL 8 POPL, Art. 92, DOI [10.1145/3632934](https://doi.org/10.1145/3632934)):
  - **Semantics:** a set-based satisfaction relation `w,[i,j] ⊨ r`. Lookarounds are zero-width: `w,[i,j] ⊨ (?>r)` iff `i = j` and `w,[i,|w|] ⊨ r`.
  - **Algebra:** an equivalent algebra of "match-languages", and Kleene-algebra laws for regexes with lookaround (Lemma 10).
  - **Algorithm:** oracle-NFAs, i.e. ε-transitions guarded by oracle queries, matched in O(m·n). Lookarounds are evaluated bottom-up.
  - **Streaming:** "not streaming in the general case because it performs right-to-left passes" for lookaheads. Lookbehind alone is single-pass.
  - **Prior state:** the paper says DFA constructions for lookaround (Morihata 2012; Miyazaki and Minamide 2019) need "doubly exponential size in the worst case". Berglund et al.'s AFA gives membership in O(m·n) by a right-to-left pass but cannot extract matches and has no lookbehind.
  - **Claim 3:** a zero-length last block of a star decomposition "can be removed", so empty iterations never change the matched set.
  - **Evaluation:** a Rust implementation measured against PCRE and Java.
  [primary, read: pp. 1-8] — [author's draft PDF](https://kmamouras.github.io/papers/regex-lookaround-draft-POPL'24.pdf)
- **Chattopadhyay, Li and Mamouras, CPP 2025** ("Verified and Efficient Matching of Regular Expressions with Lookaround", pp. 198-213, DOI [10.1145/3703595.3705884](https://doi.org/10.1145/3703595.3705884)): a Coq formalisation and verified functional matcher, "linear in both the size of the regular expression as well as the input string". The authors call it the first formalised linear-time matcher with lookarounds. The repository extracts Haskell and has a leftmost-longest `llmatch`; captures and backreferences are not mentioned. **The repository states no licence.** [primary, summary] — [CPP 2025 page](https://popl25.sigplan.org/details/CPP-2025-papers/14/Verified-and-Efficient-Matching-of-Regular-Expressions-with-Lookaround); [lregex](https://github.com/Agnishom/lregex/)
- **Miyazaki and Minamide, "Derivatives of Regular Expressions with Lookahead"**, J. Inf. Process. 27:422-430 (2019), DOI [10.2197/ipsjjip.27.422](https://doi.org/10.2197/ipsjjip.27.422): Brzozowski-style derivatives extended to lookahead, with semantics as sets of string pairs and a conversion to DFAs. Finitely many derivatives up to an equivalence. [secondary] — [J-STAGE](https://www.jstage.jst.go.jp/article/ipsjjip/27/0/27_422/_article)
- **Berglund, van der Merwe and van Litsenborgh, "Regular Expressions with Lookahead"**, J. UCS 27(4):324-340 (2021), DOI [10.3897/jucs.66330](https://doi.org/10.3897/jucs.66330): conversion to Boolean automata with at most three states more than the expression length, plus DFA state complexity. [secondary] — [DOAJ record](https://doaj.org/article/51f60df547f54f86a3dd2f52807932fe)
- **Fujinami and Hasuo, "Efficient Matching with Memoization for Regexes with Look-around and Atomic Grouping"**, ESOP 2024 ([arXiv 2401.12639](https://arxiv.org/abs/2401.12639)):
  - **Result:** linear-time backtracking matchers for look-around and for atomic grouping, by memoisation "much like the one by Davis et al.".
  - **Memo table:** look-around results go in a table over (state, position) holding Success or Failure, "because matching positions do not matter in look-around".
  - **Consistency:** the memoised and plain matchers give the same result (Theorem 4.2).
  - **Backreferences:** excluded ("NP-complete").
  - **Regularity:** "look-around is known to be regular", but DFA state counts can grow exponentially.
  [primary, summary] — [arXiv HTML v2](https://arxiv.org/html/2401.12639v2)
- **Ruby (Onigmo) since 3.2:** matching "increases linearly" when the pattern has no backreferences, no subexpression calls, "No nested lookaround anchors or atomic groups" and no nested counted quantifiers. `Regexp.linear_time?` reports whether it applies. The docs warn that memoisation "may invoke large memory consumption". [primary, summary] — [Ruby 3.3 Regexp docs](https://docs.ruby-lang.org/en/3.3/Regexp.html); feature request [#19104](https://bugs.ruby-lang.org/issues/19104)
- **Davis, Servant and Lee, "Using Selective Memoization to Defeat Regular Expression Denial of Service (ReDoS)"**, IEEE S&P 2021: memoisation in backtracking engines, selective memo tables, and run-length encoding (constant space for 90% of regexes) [self-reported]. Section IX discusses backreferences. Barrière and Pit-Claudel note that it needs O(|r|·n) memory for captureless lookaheads. [secondary] — [paper PDF](https://www3.cs.stonybrook.edu/~dongyoon/papers/SP-21-Memoization.pdf)
- **RE# (Varatalu, Veanes, Ernits), POPL 2025**, DOI [10.1145/3704837](https://doi.org/10.1145/3704837):
  - **Lookarounds:** restricted to the normal form `(?<=B)·E·(?=A)` with lookaround-free A, B and E. Intersection covers in-match constraints.
  - **Semantics:** leftmost-longest (POSIX) matches.
  - **Complexity:** input-linear, but state space "can still grow exponentially" in pattern size. All-matches search may be quadratic in n.
  - **Licence:** MIT (Rust implementation, crate `resharp`).
  [primary, summary] — [arXiv 2407.20479](https://arxiv.org/html/2407.20479v1); [resharp](https://github.com/ieviev/resharp)
- **.NET NonBacktracking**, Moseley et al., "Derivative Based Nonbacktracking Real-World Regex Matching with Backtracking Semantics", PLDI 2023, DOI [10.1145/3591262](https://doi.org/10.1145/3591262): derivative-based matching that keeps backtracking (PCRE) match semantics, with anchors and counting, shipped in .NET. [secondary] — [MSR page](https://www.microsoft.com/en-us/research/?p=933960)
- **Rust `regex` lookbehinds (2025):** Hänni and Wojnarowski, supervised by Barrière, added unbounded captureless lookbehinds to the PikeVM, following PLDI 2024's lockstep scheme. The meta-engine skips every other engine when a pattern has a lookbehind. Lookaheads are not supported. Performance [self-reported]: roughly 2-5x slower than Python `re` on most Snort benchmarks; one quadratic match-all case was fixed; scaling is linear. Upstream PR rust-lang/regex #1266 was still open at the blog's date (2025-07-15), and no later status was found. `regex` is dual-licensed MIT or Apache-2.0 (not re-checked here). [primary, summary] — [SYSTEMF blog](https://systemf.epfl.ch/blog/rust-regex-lookbehinds/); [PR #1315](https://github.com/rust-lang/regex/pull/1315)
- **Zhuchko, Veanes, Ebner**, "Lean formalization of extended regular expression matching with lookarounds" (CPP 2024): cited by Barrière et al. 2026 as a lookaround mechanisation without capture groups or backtracking semantics. [secondary] — [MSR page](https://www.microsoft.com/en-us/research/?p=1115526)

---

## 4. Backreferences: hardness, parameterised cases, 2019-2026 bounds, and what an engine can guarantee

### Takeaway
Matching with backreferences is NP-hard (Aho 1990). Under JavaScript's backtracking semantics it is **PSPACE-hard**, because atomic positive lookarounds plus backreferences encode a limited negation (Deng, Barrière, Pit-Claudel 2026). With at most k capture groups, the classic upper bound is O(n^(2k+1)·m). Fine-grained lower bounds show the exponent cannot drop below about 2k: n^(2k−ε) under 2k-OVC or SETH, and n^(2−ε) even for one group. Special shapes do better: deterministic rewbs are linear (Freydenberger and Schmid), single-group rewbs are O(n²m) (2026), and "1-use" rewbs are O(n log² n) (ICALP 2026). An honest engine can state linear time for backreference-free patterns and polynomial time with an exponent set by the number of referenced groups. Beyond that it needs a step or memory budget with a defined error result.

### Cited findings
- **Classic results:** A. V. Aho, "Algorithms for finding patterns in strings", Handbook of Theoretical Computer Science Vol. A (1990): rewb matching is NP-complete. [secondary: as cited by Nogami and Terauchi 2025 and Schmid 2019] Câmpeanu, Salomaa, Yu, "A formal study of practical regular expressions", IJFCS 14(6):1007-1018 (2003), DOI [10.1142/S012905410300214X](https://doi.org/10.1142/S012905410300214X): extended regexes go beyond the regular languages; includes a pumping lemma. [secondary]
- **JavaScript-specific complexity (Deng, Barrière, Pit-Claudel, arXiv [2603.26139](https://arxiv.org/abs/2603.26139), 2026-03-27, "On the computational complexity of JavaScript regex matching, in Rocq"):** the authors study the decision problem (is there a match?) and the highest-priority-match problem.
  - **Results:** "JavaScript regex matching is indeed PSPACE-hard, even without negative lookarounds, and OptP-hard as well". Without lower-bounded quantifiers it is PSPACE-complete. "without lower-bounded quantifiers and without lookarounds" it is OptP-complete.
  - **The reduction:** it uses backreferences together with atomic positive lookarounds.
  - **Backreference-free case:** without backreferences, and with only star and plus as quantifiers, matching "is in P, even with lookarounds", citing Barrière and Pit-Claudel 2024.
  - **Counted quantifiers:** linear matchers "expand them away, potentially leading to an exponential growth of the regex", and backtracking matchers can use exponential stack. The complexity of unexpanded counted repetition is left open.
  - **Mechanisation:** most proofs are in Rocq, linked to Warblre; the OptP-hardness proof is not.
  [primary, summary] — [arXiv HTML v1](https://arxiv.org/html/2603.26139v1)
- **Uezato, "Regular Expressions with Backreferences and Lookaheads Capture NLOG"**, ICALP 2024, LIPIcs 297:155, DOI [10.4230/LIPIcs.ICALP.2024.155](https://doi.org/10.4230/LIPIcs.ICALP.2024.155): rewbs with lookaheads define exactly NLOG, and their membership problem is PSPACE-complete. Deng et al. 2026 describe Uezato's semantics as non-backtracking. Inference: for a fixed pattern, the data complexity is in NL ⊆ P, so the hardness lives in the pattern. [secondary] — [arXiv 2404.17492](https://arxiv.org/abs/2404.17492)
- **Chida and Terauchi, "On Lookaheads in Regular Expressions with Backreferences"**, FSCD 2022, LIPIcs 228:15 (journal version in IEICE Trans. E106-D(5)): either positive or negative lookaheads strictly increase the power of rewbs. Neither finite automata nor Schmid's memory automata capture the extensions, so the authors introduce positive-lookahead memory automata. [secondary] — [Dagstuhl](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.15)
- **Schmid, "Regular Expressions with Backreferences: Polynomial-Time Matching Techniques"**, [arXiv 1903.05896](https://arxiv.org/abs/1903.05896) (v2 2024): the "active variable degree" is a parameter that, when bounded, gives polynomial-time matching. "Memory-deterministic" rewbs match in O(|w|·p(|r|)). [primary, summary]
- **Freydenberger and Schmid, "Deterministic regular expressions with back-references"**, JCSS 105:1-39 (2019), [arXiv 1802.01508](https://arxiv.org/abs/1802.01508): deterministic rewbs keep efficient membership. Nogami and Terauchi 2025 summarise this as linear-time matching. [secondary]
- **Nogami and Terauchi, "Efficient Matching of Some Fundamental Regular Expressions with Backreferences"**, MFCS 2025, DOI [10.4230/LIPIcs.MFCS.2025.81](https://doi.org/10.4230/LIPIcs.MFCS.2025.81): `e0(e)1 e1\1 e2` with pure subexpressions in O(n²m²) time and O(n+m²) space. Prior bound for at most k groups: O(n^(2k+2)m) (Schmid's memory automata; Davis et al.'s algorithm matches it), O(n^(2k+1)m) with a small change. [primary, summary] — [LIPIcs HTML](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.81/LIPIcs.MFCS.2025.81.html)
- **Nogami, Nakamura, Terauchi, "Hardness of Regular Expression Matching with Extensions"**, [arXiv 2601.03020](https://arxiv.org/abs/2601.03020) (v4, 2026-09-06): unless moderate-dimension 2k-OVC fails, k-rewb matching has no n^(2k−ε)·poly(m) algorithm (Theorem 5). Straight-line 1-rewbs have no n^(2−ε)·poly(m) algorithm under OVC (Theorem 6). The paper compares these with the O(n^(2k+1)·m) upper bound. [primary, summary] — [arXiv HTML v4](https://arxiv.org/html/2601.03020v4)
- **Kumabe and Uezato, "On the Complexity of the Matching Problem of Regular Expressions with Backreferences"**, ICALP 2026, LIPIcs 374:135, DOI [10.4230/LIPIcs.ICALP.2026.135](https://doi.org/10.4230/LIPIcs.ICALP.2026.135):
  - **Lower bounds:** under SETH, no O(n^(2k−ε)) algorithm for k-REWBs. W[2]-hard parameterised by expression length. 2-use 2-REWBs cannot be matched in n^(1+o(1)) unless triangle detection can.
  - **Upper bound:** O(n log² n) for 1-use REWBs, using suffix trees, factorisation forests and periodicity.
  - **Licence:** the paper is CC BY 4.0.
  [primary, summary] — [Dagstuhl](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.135)
- **Bille, Gørtz, Jessen, "Improved Regular Expression Matching with Simple Backreferences"**, [arXiv 2609.16914](https://arxiv.org/abs/2609.16914) (2026-09-15): one capturing group with k references in O(n²m) time and O(nm) space. This improves Uezato (CPM 2026: O(kn²m²) time, O(n²m²) space) and Nogami-Terauchi for k = 1. [primary, summary]
- **Practice:** `fancy-regex` 0.20.0 (MIT) delegates regular sub-patterns to `regex`. Its backtracking can "take exponential time", and it stops with `Error::BacktrackLimitExceeded` after a default of 1,000,000 backtracks. [primary, summary] — [docs.rs](https://docs.rs/fancy-regex/latest/fancy_regex/struct.RegexOptionsBuilder.html) Ruby excludes backreferences from its linear-time memoisation (§3). V8 exposes a per-call backtrack limit (§2).
- **Inference, what can be stated:**
  - **Configuration space:** for is-match, a backtracking configuration is (pattern node, position, spans of the groups that some backreference reads); other captures cannot affect success.
  - **Failure memo:** memoising failure over that space bounds the work by O(|r|·n^(2k+1)), where k is the number of distinct referenced groups. This matches the classic upper bound, and the lower bounds above say the exponent ~2k cannot be avoided in general.
  - **Atomic lookarounds:** a lookaround whose captures a backreference reads must also memoise its first (atomic) result per (node, position, input spans).
  - **Hard cap:** even k = 1 at n = 10⁴ is too much work to promise, so a hard step or memory budget with a defined "undecided" result is still needed.

---

## 5. Is-match without priorities: is the matched set the regular language with lookarounds as zero-width conditions?

### Takeaway
No source found states or proves, for ECMAScript, that "does a match exist?" for a backreference-free pattern equals the set semantics, i.e. the regular language with lookarounds read as zero-width position conditions. The pieces do appear in the literature, and together they support it (inference). Priority, the empty check, capture reset and lookaround atomicity change which match is first and what it captures. Without backreferences they do not change whether one exists. The exceptions all involve backreferences: captures set inside a lookaround and read later, atomicity, capture reset, and empty-check decisions that affect later backreference values. Case-insensitivity and `u`/`v` change the alphabet and the character predicates, not this argument.

### Cited findings
- **Set semantics with zero-width lookarounds:** defined, with Kleene-algebra laws, by Mamouras and Chattopadhyay. The PCRE-style `(?=r)` is `(?>r·Σ*)` in their notation (Observation 9). Claim 3 shows zero-length star iterations can be dropped without changing the relation. [primary, read] — [POPL 2024 draft, §2](https://kmamouras.github.io/papers/regex-lookaround-draft-POPL'24.pdf)
- **Where the JavaScript semantics depends on history:** uniform futures, quoted in §1, break only with backreferences. The empty-check counterexample `/(?:(?:a|ϵ)(?:ϵ|b))*/` on `"ab"` changes the extent of the top-priority match. Both `"a"` and `"ab"` are matches in either semantics. [primary, summary] — [Barrière and Pit-Claudel, §2, §4.1](https://arxiv.org/html/2311.17620v2)
- **The spec's own note:** in RepeatMatcher, "If min = 0 and y.[[EndIndex]] = x.[[EndIndex]], return failure". The note says that once the minimum is met, "any more expansions of Atom that match the empty character sequence are not considered for further repetitions". The continuation without the iteration is still tried, so no end position is lost (inference). [primary, summary] — [ECMA-262 2026 §22.2.2.3.1](https://tc39.es/ecma262/2026/multipage/text-processing.html)
- **Decision complexity:** without backreferences, the decision problem "is in P, even with lookarounds". With backreferences and atomic positive lookarounds it becomes PSPACE-hard. The gap is exactly the backreference exceptions. [primary, summary] — [Deng et al. 2026](https://arxiv.org/html/2603.26139v1)
- **Backreferences break the set semantics:** Barrière, Deng and Pit-Claudel show that "some lookaround equivalences from Mamouras and Chattopadhyay (2024), while correct in a language without backreferences, do not hold in JavaScript". Their counterexample combines lookarounds with backreferences. [primary, summary] — [arXiv 2507.13091 v3, §5](https://arxiv.org/html/2507.13091v3)
- **Rewrites that are wrong in JavaScript:** Warblre shows that rewriting `r?` as `(?:r|)` and `r??` as `(?:|r)` is wrong in JavaScript (Loring et al. 2019; Chida and Terauchi 2023). `()` as r changes which groups are defined. `/(?=(a))??ab\1c/` on `"abac"` changes whether a match exists, through a backreference. [primary, summary] — [Warblre paper, arXiv 2403.11919](https://arxiv.org/html/2403.11919)
- **A proved instance for a subset:** a Rocq development shows that RFC 9485 I-Regexp patterns match under the XSD set semantics exactly when their ECMAScript translation matches under the Linden backtracking semantics. I-Regexp is whole-string and has no lookarounds or backreferences, and the multiline and case-insensitive flags are off. It is the closest proved statement found. [primary, summary] — [SYSTEMF blog, 2026-06-22](https://systemf.epfl.ch/blog/iregexp-mechanization/)
- **Inference, consequences for an is-match engine:**
  - **Which machinery is needed:** for backreference-free patterns, a plain NFA or DFA with lookaround oracles decides is-match. It needs none of the JavaScript priority machinery: no empty-check bit, capture reset, clock algorithm or register structures.
  - **Lazy quantifiers:** they are the same as greedy ones for is-match, so the open nullable-lazy-plus case of §1 does not arise.
  - **Proof status:** this is unproved for ECMAScript as a whole. It would be a lemma to prove against Warblre or Linden (see "What would be new").

---

## 6. ECMA-262 editions and pattern-syntax changes since 2015

### Takeaway
On 2026-11-07 the current edition is **ECMAScript 2026 (17th edition, June 2026)**; the draft is ES2027. Pattern syntax last changed in ES2025 (modifiers `(?ims-ims:…)` and duplicate named groups in different alternatives). ES2026 adds only the library function `RegExp.escape`. The one pattern-syntax proposal at Stage 3 is buffer boundaries `\A`, `\z`, `\Z` (Stage 3 since 2026-05-21, Unicode modes only). Stage 1 holds x-mode with comments, `\R` and atomic operators.

### Cited findings
- **Editions:** 6th June 2015, then yearly. The 16th is June 2025; the 17th, June 2026, is listed as current. [primary, summary] — [Ecma, ECMA-262](https://ecma-international.org/publications-and-standards/standards/ecma-262/) The tc39.es draft is titled "ECMAScript® 2027 Language Specification". [primary, summary] — [tc39.es/ecma262](https://tc39.es/ecma262/)
- **Finished RegExp proposals with publication year:**

  | Proposal | Year |
  |---|---|
  | named groups | 2018 |
  | lookbehind | 2018 |
  | `s` (dotAll) | 2018 |
  | Unicode property escapes | 2018 |
  | `matchAll` | 2020 |
  | match indices (`d`) | 2022 |
  | `v` flag (set notation and properties of strings) | 2024 |
  | modifiers | 2025 |
  | duplicate named capture groups | 2025 |
  | `RegExp.escape` | 2026 |

  [primary, summary] — [tc39 finished proposals](https://github.com/tc39/proposals/blob/main/finished-proposals.md)
- **ES2015's `u` flag:** code-point matching, `\u{…}` escapes, simple case folding under `i`, and syntax errors for unreserved escapes. [secondary] — [M. Bynens, "Unicode-aware regular expressions in ECMAScript 6"](https://mathiasbynens.be/notes/es6-unicode-regex)
- **Modifiers (ES2025):** grammar `RegularExpressionModifier :: one of i m s`. It is an early error to repeat a code point, to leave both sides of `(?-…)` empty, or to name a flag on both sides. [primary, summary] — [ECMA-262 2026 §22.2.1](https://tc39.es/ecma262/2026/multipage/text-processing.html) The proposal README also lists `x`, which ECMAScript does not have. Repository licence BSD-3-Clause. [primary, summary] — [proposal-regexp-modifiers](https://github.com/tc39/proposal-regexp-modifiers)
- **Duplicate named groups (ES2025):** names may repeat only where `MightBothParticipate` is false, i.e. in different alternatives. `\k<name>` "refers to whichever actually participated". [primary, summary] — [ECMA-262 2026 §22.2.1.4](https://tc39.es/ecma262/2026/multipage/text-processing.html); [proposal README](https://github.com/tc39/proposal-duplicate-named-capturing-groups)
- **`v` flag (ES2024):** nested classes, `--` and `&&`, `\q{…}` string literals (longest first), properties of strings, stricter class escaping, reserved double punctuators. Combining `u` and `v` is a SyntaxError. [primary, summary] — [proposal-regexp-v-flag](https://github.com/tc39/proposal-regexp-v-flag); [MDN unicodeSets](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/RegExp/unicodeSets)
- **Active RegExp proposals:**
  - **Stage 3:** "Legacy RegExp features" (static `RegExp.$1` and similar, no pattern syntax) and "RegExp Buffer Boundaries".
  - **Stage 1:** "Extended Mode and Comments", "`\R` Escape" and "Atomic Operators".
  - **Stages 2 and 2.7:** none.
  [primary, summary] — [tc39 proposals README](https://github.com/tc39/proposals/blob/main/README.md); [Stage 1 list](https://github.com/tc39/proposals/blob/main/stage-1-proposals.md)
- **Buffer boundaries:** `\A` ≡ `(?-m:^)`, `\z` ≡ `(?-m:$)`, `\Z` ≡ `(?=(?:\r\n|\n|\r| | )?(?-m:$))`. They are not allowed in classes and exist only with `u` or `v`; Annex B keeps them as identity escapes otherwise. History: Stage 2.7 on 2026-05-19, Stage 3 on 2026-05-21. Licence BSD-3-Clause. [primary, summary] — [proposal-regexp-buffer-boundaries](https://github.com/tc39/proposal-regexp-buffer-boundaries)

---

## 7. Semantic corner cases under `u` (and `v`), with section references (ECMA-262 2026, §22.2)

### Takeaway
Case-insensitive matching uses Unicode simple case folding under `u`/`v`, but `toUppercase` restricted to single code units, with no non-ASCII-to-ASCII mappings, without them. `\w`, `\W` and `\b` gain U+017F and U+212A under `ui`. Lookbehind matches right to left, which reverses greedy capture order and backreference placement. Backreferences to non-participating or later groups match empty. Captures reset on every quantifier iteration. Under `u`, none of Annex B's grammar applies. `\p{…}` accepts a closed list of properties and their UCD aliases, exactly as spelled, with no loose matching. Properties of strings exist only under `v`.

### Cited findings
- **Section map (ES2026):**
  - **Syntax:** §22.2.1 Patterns; §22.2.1.1 Early Errors; §22.2.1.4 MightBothParticipate.
  - **Repetition:** §22.2.2.3.1 RepeatMatcher.
  - **Assertions:** §22.2.2.4 CompileAssertion; §22.2.2.4.1 IsWordChar.
  - **Atoms:** §22.2.2.7.2 BackreferenceMatcher; §22.2.2.7.3 Canonicalize; §22.2.2.7.4 UpdateModifiers.
  - **Character sets:** §22.2.2.9.3 WordCharacters; §22.2.2.9.5 MaybeSimpleCaseFolding; §22.2.2.9.6 CharacterComplement; §22.2.2.9.7 UnicodeMatchProperty; §22.2.2.9.8 UnicodeMatchPropertyValue; §22.2.2.10 CompileClassSetString.
  - **Parsing:** §22.2.3.4 ParsePattern.
  - **Annex B:** B.1.2 (with B.1.2.9 ParsePattern).

  [primary, summary: table of contents] — [ECMA-262 2026, text processing](https://tc39.es/ecma262/2026/multipage/text-processing.html)
- **Canonicalize (§22.2.2.7.3):** with IgnoreCase and either Unicode flag, the result is the "simple or common case folding mapping" of `ch` if CaseFolding.txt has one. Otherwise `toUppercase` is applied: "If the length of uStr ≠ 1, return ch", and "If the numeric value of ch ≥ 128 and the numeric value of cu < 128, return ch". So without `u`, U+017F does not match `s`, while under `u` it folds to `s`. [primary, summary]
- **`\w` and `\b` under `ui`:** WordCharacters adds "all characters c such that c is not in basicWordChars but Canonicalize(rer, c) is in basicWordChars". IsWordChar uses that set, so `\b` moves with it. [primary, summary] Concretely, `/\w/iu` matches U+017F and U+212A. In ES2015 `/\W/iu` also matched U+017F and `S`; this was "rectified in June 2016" (ecma262 PR 525), restoring `/\W/iu` as the complement of `/\w/iu`. Firefox fixed it in version 50 and V8 had a matching change. [secondary] — [Bynens note](https://mathiasbynens.be/notes/es6-unicode-regex); [Mozilla bug 1281739](https://bugzilla.mozilla.org/show_bug.cgi?id=1281739); [V8 review 2725583002](https://codereview.chromium.org/2725583002/patch/1/10001)
- **`v` changes `i` with complements:** in `u` mode `\P{p}` with `i` is caseFold(all − p), so `/\P{Lowercase_Letter}/iu` matches `"a"`. In `v` mode it is caseFold(all) − caseFold(p), so `/\P{Lowercase_Letter}/iv` does not. [secondary] — [MDN, Unicode character class escape](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Regular_expressions/Unicode_character_class_escape) The spec handles this with MaybeSimpleCaseFolding. Its note says that with UnicodeSets and IgnoreCase, `MaybeSimpleCaseFolding(rer, [Ā-č])` keeps only the odd-numbered code points. [primary, summary]
- **Lookbehind:** `(?<=…)` and `(?<!…)` compile their body "with arguments rer and backward" (§22.2.2.4). In `/(?<=(\d+)(\d+))$/` on `"1053"` the second group captures `"053"` and the first `"1"`. Inside a lookbehind a backreference must stand to the left of its group: write `/(?<=\1(.))/`, not `/(?<=(.)\1)/`. Lookbehind bodies may be unbounded. [primary, summary] — [ECMA-262 2026](https://tc39.es/ecma262/2026/multipage/text-processing.html); [proposal-regexp-lookbehind](https://github.com/tc39/proposal-regexp-lookbehind)
- **Backreferences that never captured:** BackreferenceMatcher: "If r is undefined, return c(x)" (§22.2.2.7.2). Warblre: "backreferences to undefined groups match the empty string", and a forward reference such as `\1(a)` "is not an error". [primary, summary] — [ECMA-262 2026](https://tc39.es/ecma262/2026/multipage/text-processing.html); [Warblre paper](https://arxiv.org/html/2403.11919)
- **Capture reset:** RepeatMatcher step 4: "For each integer k in the inclusive interval from parenIndex + 1 to parenIndex + parenCount, set cap[k] to undefined". So `(?:(a)|(b))*` on `"ab"` leaves group 1 undefined. [primary, summary]
- **Empty check:** "If min = 0 and y.[[EndIndex]] = x.[[EndIndex]], return failure". The first `min` iterations may match empty, so `()+` makes one iteration. `(?:a?b??)*` on `"ab"` separates JavaScript from RE2. [primary, summary] — [ECMA-262 2026 §22.2.2.3.1](https://tc39.es/ecma262/2026/multipage/text-processing.html); [Warblre paper](https://arxiv.org/html/2403.11919)
- **Annex B does not apply under `u`:**
  - **Scope:** B.1.2 changes "only … the syntax and semantics of BMP patterns", and "none of these extensions change the syntax of Unicode patterns recognized when parsing with the UnicodeMode parameter".
  - **What it adds without `u`:** quantifiable lookaheads (`[~UnicodeMode] QuantifiableAssertion Quantifier`), ExtendedAtom and ExtendedPatternCharacter (literal `]`, `{`), InvalidBracedQuantifier, broad IdentityEscape, LegacyOctalEscapeSequence, `\c` fallbacks, and class ranges with a class escape as an endpoint.
  - **Named-group reparse:** a non-`u` pattern containing a GroupName is reparsed with `+NamedCaptureGroups` (B.1.2.9).
  - **Under `u`:** IdentityEscape admits only SyntaxCharacter and `/`, `[\d-z]` is an early error, `\k` must name an existing group, and a DecimalEscape larger than the group count is an error.

  [primary, summary] — [ECMA-262 2026 Annex B](https://tc39.es/ecma262/2026/multipage/additional-ecmascript-features-for-web-browsers.html); [§22.2.1.1](https://tc39.es/ecma262/2026/multipage/text-processing.html) For example, `/\a/` is `/a/`, but `/\a/u` throws. [secondary] — [Bynens note](https://mathiasbynens.be/notes/es6-unicode-regex)
- **Property escapes:**
  - **Names:** General_Category, Script and Script_Extensions (with `gc`, `sc`, `scx`); a lone name is a General_Category value or a binary property (spec tables "Non-binary", "Binary Unicode property aliases", "Binary Unicode properties of strings"; Tables 65-67 in the draft).
  - **Closed list:** "implementations must not extend Unicode property support to the remaining properties".
  - **Loose matching:** rejected ("does not add any value").
  - **Aliases:** those from PropertyAliases.txt and PropertyValueAliases.txt are allowed, and an unknown name is an early SyntaxError.

  [primary, summary] — [proposal-regexp-unicode-property-escapes](https://github.com/tc39/proposal-regexp-unicode-property-escapes); [ECMA-262 draft](https://tc39.es/ecma262/multipage/text-processing.html)
  - **The `digit` alias:** UCD 18.0.0's PropertyValueAliases.txt (dated 2026-06-24) has a fourth alias field on some gc lines: `Nd ; Decimal_Number ; digit`, `Cc ; Control ; cntrl`, `P ; Punctuation ; punct`. So `\p{digit}` is valid ECMAScript. The JSON-Schema-Test-Suite relies on this (`"^\\p{digit}+$"` must accept Bengali digits). [primary, summary] — [PropertyValueAliases.txt](https://www.unicode.org/Public/UCD/latest/ucd/PropertyValueAliases.txt); [ecmascript-regex.json](https://raw.githubusercontent.com/json-schema-org/JSON-Schema-Test-Suite/main/tests/draft2020-12/optional/ecmascript-regex.json)
  - **Properties of strings (`v` only):** Basic_Emoji, Emoji_Keycap_Sequence, RGI_Emoji, RGI_Emoji_Flag_Sequence, RGI_Emoji_Modifier_Sequence, RGI_Emoji_Tag_Sequence, RGI_Emoji_ZWJ_Sequence. These are the seven names of test262's generated tests. `\P{…}` of a property of strings and negated classes that may contain strings are early errors (MayContainStrings). [primary, summary] — [test262 property-escapes/generated/strings](https://github.com/tc39/test262/tree/main/test/built-ins/RegExp/property-escapes/generated/strings); [ECMA-262 2026 §22.2.1.1](https://tc39.es/ecma262/2026/multipage/text-processing.html)
- **Surrogates under `u`:** surrogate pairs are "interpreted as whole characters", so `/[😄]/u` does not match `"\ud83d"`. Without `u`, a quantifier after an astral symbol binds to its low surrogate. [secondary] — [MDN RegExp.prototype.unicode](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/RegExp/unicode); [Bynens note](https://mathiasbynens.be/notes/es6-unicode-regex) The handling of an unpaired surrogate in a `u`-mode subject is not in these notes, because the spec text was not reached. Inference: a Rust `&str` subject cannot hold one, so a pattern escape like `\uD800` can match nothing there, and lone surrogates in JSON instance strings are the JSON parser's question.
- **JSON Schema's expectations:** the JSON-Schema-Test-Suite (MIT) `optional/ecmascript-regex.json` has 20 groups and about 74 cases. They cover: `$` not matching before a trailing newline; `\d` and `\w` ASCII-only; `\s` with Unicode spaces including U+FEFF and U+2029; `\cC` and `\cc` both U+0003; `\p{Letter}` and `\p{digit}` working ("patterns always use unicode semantics"); patterns not implicitly anchored. [primary, summary] — [ecmascript-regex.json](https://github.com/json-schema-org/JSON-Schema-Test-Suite/blob/main/tests/draft2020-12/optional/ecmascript-regex.json)

---

## 8. test262's RegExp tests, how to extract host-free cases, and other corpora

### Takeaway
test262 (BSD licence) holds the regex conformance tests in three places: `test/built-ins/RegExp/`, `test/language/literals/regexp/` (syntax and early errors) and `test/annexB/`. They are JavaScript programs, so a regex engine needs a host or an extractor. Three families are regular enough to extract without a JS engine. The generated property-escape tests and generated `v`-mode class tests are data with one helper call each. The early-error tests are a pattern plus "SyntaxError". Many semantic tests are lines of the form `assert.compareArray("str".match(/re/f), [...])` or `assert.sameValue(..., null)`, whose null-or-not part is an is-match test. Feature tags select by ES feature.

### Cited findings
- **Layout, main branch 2026-11-07:**
  - **`test/built-ins/RegExp/`:** subdirectories `CharacterClassEscapes`, `Symbol.species`, `dotall`, `escape`, `lookBehind`, `match-indices`, `named-groups`, `property-escapes` (with `generated/` and `generated/strings/`), `prototype`, `regexp-modifiers`, `unicodeSets/generated`, plus many top-level files (`S15.10.*`, `15.10.*`).
  - **`test/language/literals/regexp/`:** has `named-groups/` and `early-err-*` files, e.g. `early-err-arithmetic-modifiers-*`.
  - **Annex B:** `test/annexB/built-ins/RegExp/` (`legacy-accessors`, `named-groups`, `prototype`, control and decimal-escape cases) and `test/annexB/language/literals/regexp/` (`class-escape.js`, `extended-pattern-char.js`, `identity-escape.js`, `legacy-octal-escape.js`, `quantifiable-assertion-*.js`, …).

  GitHub's HTML listing shows 100 entries per directory, so current file counts were not measured. [primary, summary] — [tree](https://github.com/tc39/test262/tree/main/test/built-ins/RegExp); [literals](https://github.com/tc39/test262/tree/main/test/language/literals/regexp); [annexB](https://github.com/tc39/test262/tree/main/test/annexB/built-ins/RegExp)
- **Counts at Warblre's evaluation (ES2023 era):** 498 core regex tests (495 passed; the 3 failures were `\D`, `\W` and `\S` timeouts from spec-literal set iteration), 445 prototype tests, 560 Unicode property tests (excluded), and 192 tests for then-unpublished features. Warblre routed `RegExp.prototype.exec` from V8 to its own engine, parsing with `regexpp`. [primary, summary] — [Warblre paper §6](https://arxiv.org/html/2403.11919)
- **Licence:** test262's LICENSE says the suite is "made available under the "BSD License"". Generated files carry "This code is governed by the BSD license found in the LICENSE file". [primary, summary] — [LICENSE](https://raw.githubusercontent.com/tc39/test262/main/LICENSE)
- **Feature tags in `features.txt`:**
  - **Standard:** `regexp-dotall`, `regexp-duplicate-named-groups`, `RegExp.escape`, `regexp-lookbehind`, `regexp-match-indices`, `regexp-modifiers`, `regexp-named-groups`, `regexp-unicode-property-escapes`, `regexp-v-flag`, `String.prototype.matchAll`, `Symbol.match`/`matchAll`/`replace`/`search`/`split`, `u180e`.
  - **Proposed (Stage 3):** `legacy-regexp`.
  - **Buffer boundaries:** no tag yet.

  [primary, summary] — [features.txt](https://raw.githubusercontent.com/tc39/test262/main/features.txt)
- **Generated property-escape tests:** e.g. `ASCII_Hex_Digit.js`, "Generated by https://github.com/mathiasbynens/unicode-property-escapes-tests, Unicode v17.0.0", tagged `features: [regexp-unicode-property-escapes]`. The body is `buildString({loneCodePoints: [...], ranges: [[lo, hi], ...]})` followed by `testPropertyEscapes(/^\p{ASCII_Hex_Digit}+$/u, matchSymbols, ...)`. The same is repeated for each alias and for `\P` with the complement set. Extraction means parsing two literal shapes and expanding ranges. [primary, summary] — [file](https://raw.githubusercontent.com/tc39/test262/main/test/built-ins/RegExp/property-escapes/generated/ASCII_Hex_Digit.js)
- **Generated `v`-mode tests:** `testExtendedCharacterClass({regExp: /^[[0-9]--\p{ASCII_Hex_Digit}]+$/v, expression: ..., matchStrings: [...], nonMatchStrings: [...]})`, same generator, Unicode v17.0.0. [primary, summary] — [file](https://raw.githubusercontent.com/tc39/test262/main/test/built-ins/RegExp/unicodeSets/generated/character-class-difference-character-property-escape.js)
- **Hand-written semantic tests:** e.g. `lookBehind/back-references.js` (`features: [regexp-lookbehind]`, `includes: [compareArray.js]`) has lines such as `assert.compareArray("abb".match(/(.)(?<=(\1\1))/), ["b", "b", "bb"], "#1")` and `assert.sameValue("ab".match(/(.)(?<=\1\1\1)/), null, "#11")`. A line-level extractor covering `"…".match(/…/f)`, `/…/f.exec("…")` and `/…/f.test("…")` yields (pattern, flags, subject, matched?) cases. Tests built with `new RegExp(...)`, `lastIndex`, `Symbol.replace` or loops need a host. [primary, summary] — [file](https://raw.githubusercontent.com/tc39/test262/main/test/built-ins/RegExp/lookBehind/back-references.js)
- **Other corpora:**
  - **JSON-Schema-Test-Suite (MIT):** its `ecmascript-regex.json` is in §7.
  - **`@eslint-community/regexpp` (MIT):** ECMAScript regex parser whose `test/fixtures/parser` has valid and invalid pattern fixtures. Some are reported to derive from test262. [secondary] — [package summary](https://depscope.dev/pkg/npm/@eslint-community/regexpp)
  - **Differential testers:** the RegElk fuzzer against Irregexp (MIT), and Warblre's fuzzer and extracted OCaml/JavaScript engines (BSD-3-Clause).
  - **Regex corpora:** the Davis et al. corpora used in PLDI 2024 §5 (licence not checked).
  - **Engine test suites:** V8's `test/mjsunit/regexp-*.js` and other engines' suites; their licences were not checked here.

---

## 9. Mechanised ECMAScript regex semantics (for the proof goal)

### Takeaway
A line-by-line Rocq embedding of the ECMAScript regex chapter (Warblre) and a proven-equivalent backtracking-tree semantics (Linden) exist. Linden includes the first proof that a PikeVM returns the spec's top-priority match, for a subset without lookarounds or backreferences, adapted to the empty check. Both are permissively licensed. They are the natural reference semantics for any Rust proof, and for differential testing.

### Cited findings
- **Warblre:** De Santo, Barrière, Pit-Claudel, "A Coq Mechanization of JavaScript Regular Expression Semantics", ICFP 2024, PACMPL 8, DOI [10.1145/3674666](https://doi.org/10.1145/3674666).
  - **Basis:** the 14th edition (2023) of the spec.
  - **Theorems:** `termination` (the matcher "cannot run out of fuel"), `no_failure` (it "cannot fail an assertion") and `early_errors_compile`.
  - **Unicode:** a parameter, not formalised (property tables, case folding).
  - **Not covered:** the `v` flag, duplicate named groups and modifiers.
  - **Licence:** BSD-3-Clause.
  [primary, summary] — [arXiv 2403.11919](https://arxiv.org/html/2403.11919); [LICENSE](https://raw.githubusercontent.com/LindenRegex/Warblre/main/LICENSE)
- **Linden:** Barrière, Deng, Pit-Claudel, "Formal Verification for JavaScript Regular Expressions: A Proven Mechanized Semantics and Its Applications", POPL 2026 (Distinguished Paper), DOI [10.1145/3776710](https://doi.org/10.1145/3776710).
  - **Semantics:** a tree semantics recording "all possible matches and their respective priority", proven equal to Warblre's matcher (Theorem 1, over 6000 lines).
  - **PikeVM:** the subset covers characters, disjunction, sequence, groups and greedy and lazy stars, excluding lookarounds and backreferences. Theorem 8 states it "returns the top-priority one according to backtracking semantics", assuming the run reaches its end state, so termination is not a theorem.
  - **Future work:** a verified linear algorithm "supporting all JavaScript regex features except backreferences".
  - **Related work:** lean-regex (Pan 2025) proves only that its result is some match, not the top-priority one.
  - **Licence:** MIT.
  [primary, summary] — [arXiv 2507.13091 v3](https://arxiv.org/html/2507.13091v3); [POPL page](https://popl26.sigplan.org/details/POPL-2026-popl-research-papers/70/Formal-Verification-for-JavaScript-Regular-Expressions-A-Proven-Mechanized-Semantics); [LICENSE](https://raw.githubusercontent.com/LindenRegex/Linden/main/LICENSE)

---

## Implications for ecma-regex

**Adopt**
- **Two engines chosen at compile time by a syntactic test, "does any backreference exist?"**
  - **No backreferences:** an automaton is-match engine with set semantics. Lookaheads are computed as per-position oracle rows by right-to-left passes, and lookbehinds either the same way or in lockstep. This gives O(|r|·n) time and O(#lookarounds·n) space. Evidence: Mamouras and Chattopadhyay 2024; Barrière and Pit-Claudel 2024 §4.3-4.4; §5's inference that is-match ignores priority.
  - **Backreferences:** a memoised backtracker over (node, position, spans of referenced groups) with a stated bound of O(|r|·n^(2k+1)), k being the number of referenced groups, plus a hard step and memory budget that returns a defined "undecided" error. Evidence: the O(n^(2k+1)m) upper bound; n^(2k−ε) lower bounds (Nogami et al. 2026; Kumabe and Uezato 2026); PSPACE-hardness for JavaScript (Deng et al. 2026); budgets in V8, fancy-regex and Ruby.
- **The guarantee in expanded size, with a compile-time cap on counted repetition.** Expansion of nested `{m,n}` can be exponential in pattern text (Deng et al. 2026 §6). V8's linear engine caps replication at 16, and Ruby's linear mode excludes nested counters.
- **`u`-mode parsing only, if JSON Schema's use settles on it.** That lets the parser omit Annex B entirely: B.1.2 changes only non-Unicode patterns. The JSON-Schema-Test-Suite expects `\p{Letter}` and `\p{digit}`, which exist only in Unicode mode.
- **Unicode data generated offline from a pinned UCD version, tracked like a compiler pin.** The data: CaseFolding C+S, the spec's closed property list with every UCD alias (including the fourth-field gc aliases such as `digit`), Script and Script_Extensions values, and the seven emoji string properties for `v`. test262's generated tests currently state Unicode 17.0.0; UCD 18.0.0 files are served.
- **test262 as the conformance oracle through a host-free extractor**, in three parts: generated property and `v`-class tests as data, `early-err-*` and Annex-B-negative tests for the parser, and `.match`/`.exec`/`.test` assertion lines reduced to null-or-not. Report the selected subset by feature tag.
- **Warblre (BSD-3-Clause) and Linden (MIT) as the reference semantics** for writing proofs and choosing test expectations.

**Avoid**
- **JavaScript priority machinery in the is-match path.** The empty-check bit, capture reset, clock algorithm and register lists cost time and were where V8's linear engine was wrong (PLDI 2024 §4.1). Is-match does not need them (§5, inference).
- **Rewrites that hold only without captures or backreferences**, such as `r?` → `(?:r|)` or lookaround commutation laws, on the backreference path. Warblre and Linden give counterexamples.
- **A step budget presented as the worst-case guarantee for backreference-free patterns**: the literature gives a real linear bound there.
- **DFA compilation of lookarounds for untrusted patterns.** It can be doubly exponential (Mamouras and Chattopadhyay 2024, citing Morihata and Miyazaki-Minamide).

**Open**
- **How often schemas use lookaheads with captures read by later backreferences.** That case needs atomic first-match semantics, and no source measures it for JSON Schema.
- **Whether the oracle passes beat a PikeVM on short strings.** They read the whole subject once per lookaround, before or alongside the main pass. Not measured anywhere for 10-100-byte strings.
- **Whether `v` mode belongs in scope.** JSON Schema 2020-12 does not name an edition or flags here; that is outside this note.
- **The case-folding complement difference between `u` and `v` under `i`**, if both are supported.
- **Unpaired surrogates:** their behaviour in `u` mode for UTF-16 subjects was not read from the spec. It is moot for `&str`, but it matters if the engine ever accepts WTF-16 input.

## Candidate closed leads
- **A general polynomial algorithm for backreferences:** closed. Aho 1990 gives NP-hardness, and JavaScript's atomic lookarounds give PSPACE-hardness (Deng et al., arXiv 2603.26139, 2026).
- **Near-linear matching of even single-group backreferences:** closed for the general case. A conditional n^(2−ε) lower bound holds (Nogami, Nakamura, Terauchi, arXiv 2601.03020). The best known is O(n²m) (Bille, Gørtz, Jessen, arXiv 2609.16914). The O(n log² n) "1-use" algorithm (Kumabe and Uezato, ICALP 2026) needs suffix trees and factorisation forests, a large amount of code for a narrow shape.
- **Lookaround via DFA construction (derivatives or AFA to DFA):** closed for untrusted patterns because of the doubly exponential worst case (Mamouras and Chattopadhyay 2024 §1). Derivatives remain usable for lookaround-free parts.
- **Reusing V8's linear engine design as-is:** closed. It excludes `i`, `u` and `v`, non-BMP code points and lookaheads by default (V8 `experimental-compiler.cc`, 2026-11-07). Irregexp is "orders of magnitude faster" on common patterns (v8.dev 2021).
- **Backtracking with only a step budget as the primary engine:** closed for the backreference-free subset. It states no time bound, and both V8 and fancy-regex treat it as a last resort.
- **Memoised backtracking as the main engine for the regular subset:** probably closed. It is linear, but its O(|r|·n) memo table is what the Ruby docs warn about. Ruby still excludes nested lookarounds and nested counters, and the automaton route has the same bound without the backtracking constant (Fujinami and Hasuo 2024; Ruby docs).
- **Code reuse from RegElk, Linden, Warblre, V8, `regex` or fancy-regex:** ruled out by the zero-dependency, ideas-not-code rule. Licences are MIT, MIT, BSD-3-Clause, BSD-style, MIT/Apache-2.0 and MIT respectively. lregex states no licence, so only its paper is usable.

## What would be new
A negative search does not prove novelty; each item names the nearest prior work found by 2026-11-07.
- **A safe-Rust, zero-dependency ECMAScript engine with a stated O(|r|·n) bound for every backreference-free pattern, lookaheads and lookbehinds with captures included.**
  - **Nearest:** RegElk (OCaml prototype; no flags, Unicode or named groups); V8's experimental engine (no `i`/`u`/`v`; lookaheads behind a flag); the Rust `regex` lookbehind fork (captureless lookbehinds only, not merged upstream as far as found); RE# (lookarounds restricted to the edges, POSIX semantics).
- **A machine-checked proof that, for backreference-free ECMAScript patterns, is-match under the spec's backtracking semantics equals the set semantics with zero-width lookarounds.**
  - **Nearest:** the I-Regexp/XSD-versus-ECMAScript theorem on Linden (whole-string, no lookarounds, 2026). Mamouras-Chattopadhyay's set semantics and its Coq matcher (CPP 2025) are not tied to the ECMAScript spec.
- **A verified (Verus) linear is-match matcher for ECMAScript patterns with lookarounds, Unicode case folding and property classes.**
  - **Nearest:** the CPP 2025 Coq matcher (set semantics, no ECMAScript flags); Linden's PikeVM proof (no lookarounds, no termination theorem).
- **A stated, per-pattern polynomial bound O(|r|·n^(2k+1)) for ECMAScript patterns with backreferences, k = number of referenced groups, with atomic lookarounds included.**
  - **Nearest:** Schmid's memory automata and the k-group bounds (Nogami and Terauchi 2025); Davis et al.'s memoisation. None treats JavaScript's atomic lookarounds or capture reset. This is an inference to be checked carefully before any claim.
