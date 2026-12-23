# Architecture

The design of the engine, chosen from the literature review
(`docs/PRIOR-ART.md`, 2026-11-07) and the pattern census
(`docs/prior-art/pattern_census.md`), before any engine code. The
maintainer approved the design on 2026-11-07 (`PLAN.md`, Decisions); the
code was built to it in stages E1 to E7, and the "As built" notes below
say where the code settles or departs from it, with the sizes measured
then. Every speed statement here is the literature's or labelled as an
estimate: the engine's own first table is `METRICS.md`'s round 1 (Zen 3,
2026-11-08, before stage E7), and nothing here rests on it.

## In short

**An immutable engine ladder, chosen per pattern at compile time, with
lookaround as extra linear passes and one worst-case bound for every
accepted pattern.**

```text
pattern --parse--> AST --lower--> IR --analyse--> plan
                                                   |
       +-----------------+-----------------+-------+---------+
       |                 |                 |                 |
   L0 literal        L1 DFA built       L2 position      L3 NFA
   and shape         at compile time,   automaton in     simulation
   matchers          under a budget     u64 / u128       (always fits)
       |                 |                 |                 |
       +-----------------+---- main pass --+-----------------+
                               ^
             lookaround truth values, one bit per position,
             one linear pass per lookaround (innermost first),
             each pass itself run on L1, L2 or L3
```

- **Parser** for ECMA-262's pattern grammar in `u` mode (Annex B never
  applies under `u`), with precise errors; **IR** of code-point interval sets,
  concatenation, alternation, bounded repetition, assertions, lookarounds;
  **analysis** that picks the cheapest correct matcher.
- **Matching is a yes-or-no question**, so for every pattern without
  backreferences the engine matches the pattern's *language* under a set
  semantics: on the evidence, captures and JavaScript's priorities cannot
  change the answer then, so they are never computed (a premise the tests
  check; "The semantics the engine computes").
- **Every compiled pattern is immutable** (`Send + Sync + Clone`), with no
  cache, pool or lock; scratch lives on the stack or in a per-call buffer.
- **The guarantee:** `is_match` takes O((k+1)·E·n) steps for a pattern of
  expanded size E with k lookarounds on a string of n code points, and
  O((k+1)·n) table steps when its passes fit DFAs; no backtracking anywhere.
  Backreferences are accepted only where they keep that bound: in a
  narrow class, rewritten into a regular pattern that spells out each
  group's value, with E the rewrite's size ("Backreferences").

## The workload

From the census (SchemaStore at `5decc3e`; json-schema-check's tuning set):
- 96.4% of SchemaStore's 1,267 distinct patterns (99.1% of 8,200 uses) need a
  regular engine and nothing else; 44 use lookahead (anchored; bodies
  without backreferences, some nesting a lookahead); none uses lookbehind or
  a backreference; 13 use `\p{...}`.
- 80% are anchored at both ends, 7.7% at the start only; 82 are plain
  literals after their anchors; `^x-`-like prefixes are 3,084 uses of 97
  patterns.
- Small: 14 positions at the median, 67 at the 90th percentile, 88.6% at 64
  or fewer; counted bounds at most 256. The largest (11,831 positions) are
  case-insensitive literal alternations spelled `[Mm][Ii]...`.
- The strings are short and ASCII: keys 8 bytes at the median (99th
  percentile 29), values 14 (90th percentile 82); over 99.6% ASCII.
- A pattern is compiled once per schema and matched for every instance.

So the time to beat is largely fixed cost per call, on strings mostly under
30 bytes (keys) and a few dozen (values): in the one published table found
(self-reported, inputs unstated), `^$` alone costs `regex` 18.05 ns, against
22.6 to 34.6 ns for three anchored validation patterns
(`docs/PRIOR-ART.md`, "Short anchored strings"; to be measured here).

## Constraints that shape the design

- **`#![forbid(unsafe_code)]`, zero dependencies, stable Rust, `no_std` +
  `alloc`** (AGENTS.md, goals 2 and 4). No `HashMap` in `alloc`; no SIMD on
  stable except value-only intrinsics; no executable memory.
- **The compiled pattern must stay `Send + Sync`.** json-schema-check's
  compiled schema holds its patterns, and the `regex_lite::Regex` it
  replaced is `Send + Sync`, so a pattern type without it would have
  changed the validator's public auto traits; a caller sharing compiled
  patterns across threads needs it too. In safe `no_std` Rust a shared cache cannot use a
  lock, grow, or be initialised lazily; only a fixed-capacity table filled by
  atomic compare-and-swap would remain, which some targets lack, and access
  to it would be a cost on every call. So the matcher is immutable after
  compilation, by choice. That rules out the lazy DFA as the default and
  favours automata built at compile time, which suits a compile-once,
  match-many workload.
- **Patterns and strings are untrusted.** Nothing may panic, overflow,
  recurse without bound, or allocate without a cap on any input.
- **Proofs** (goal 3): the structures are chosen so that a Verus proof
  of the matching loops stays small (see "Designed for proof"). P1 to P3b
  and P4's first two rounds are done: the matching loops and compilation
  free of panics and overflow and terminating, each matcher within its
  step bound, and the DFA's and the NFA simulation's answers equal to the
  NFA's specified language (`docs/VERIFICATION.md`).

## The semantics the engine computes

`PLAN.md` ("Semantics") fixes the scope; the design rests on one premise
and one rule:
- **The premise: for a pattern with no backreference anywhere, is-match
  equals the set semantics** in which a lookaround is a zero-width condition
  at a position and an empty iteration of a quantifier adds nothing.
  Moseley et al. prove it for .NET's class without lookarounds or
  backreferences, and the literature supports it for ECMAScript without a
  theorem (`docs/PRIOR-ART.md`, "The theory"). The engine takes it as the
  specification of its fast paths, and the reference matcher (`PLAN.md`,
  "Testing") checks it against ECMA-262's own backtracking semantics on
  every test and fuzz input; proving it is a later rung of the proof track.
- **The rule: where the premise does not hold, the engine refuses rather
  than guesses.** With a backreference, the order of alternatives inside a
  lookahead, the capture reset and the empty check all decide the answer
  (`docs/PRIOR-ART.md`, "The theory", gives one example of each), so a
  backreference is accepted only in the bounded class below and built from
  ECMA-262's path semantics, not the set semantics.

## The pipeline

### Parser

- ECMA-262's `Pattern[UnicodeMode]` grammar at the pinned edition, as one
  iterative recursive-descent pass with an explicit group stack (no Rust
  recursion), over the pattern's `char`s with their byte offsets.
- **Errors are precise:** a kind (the grammar rule or early-error rule
  broken, named as the specification names it), the byte span in the
  pattern, and, for syntax that only Annex B would allow, a note saying so
  (`\-` outside a class, a lone `{`, `\p` without braces). Early errors are
  checked as the specification lists them: group names, `\k<name>`,
  backreference numbers past the group count, ranges out of order, class
  escapes in ranges, quantified assertions.
- **Limits checked while parsing:** source length, nesting depth, group
  count (table below).

### IR

- An arena of nodes (`Vec` of nodes indexed by `u32`), not a tree of
  boxes: every pass is a loop over indices, which keeps passes iterative and
  proofs simple.
- **Character sets are sorted, disjoint intervals of Unicode scalar
  values**, built once: literals, classes, `.`, `\d`, `\w`, `\s`, `\p{...}`
  from the generated tables, and under `i` (through modifiers, `(?i:...)`)
  closed under simple case folding, a complement taken after the closure
  (§22.2.2.7.1 compares Canonicalize of both sides, so `[^k]` under `i` must
  refuse `K` and U+212A). No set holds a surrogate code point (U+D800 to
  U+DFFF): a `&str` holds none, so a lone surrogate escape, or a range inside
  the block, lowers to the empty set and matches nothing by construction
  (Decisions, 2026-11-08). Sets are memoised per pattern (a property's
  set, a set's case closure, and a whole class, each computed once) and
  identical sets share one slot of the IR's interval vector, so a
  repetition copies nothing; the **set work** (every set node's intervals,
  charged per node even when slots are shared, plus the intervals decoded,
  copied and case-closed while building them) is one running count capped
  by `max_set_ranges`, refusing as soon as it passes (`Ir::set_work`).
- Nodes: empty, set, concatenation, alternation, repetition with
  `min..=max` (max finite or unbounded), assertion (`^`, `$` with and
  without `m`, `\b`, `\B`), lookaround (direction, polarity, body),
  backreference (the groups it may read, and whether `i` is in force
  there, since §22.2.2.7.2 compares canonicalized characters under the
  flags at the backreference), and **every capturing group**,
  numbered as in the source: the reference matcher needs the specification's
  numbering and its capture resets, the backreference analysis reads them,
  and a later `find` reports them. A pattern without backreferences has them
  stripped before analysis, and in the bounded backreference class only the
  groups a backreference reads carry state (Decisions, 2026-11-08).
- **Expanded size E** is computed here, counted repetitions multiplied
  through nesting, and capped before anything is built (Linden's
  `codesize`; CVE-2022-24713 shows why the cap must count every node,
  empty ones included).
- Rewrites that preserve the language (flattening, literal merging,
  prefix factoring of alternations) run only on patterns without
  backreferences, where language equality is the right notion.

### Analysis and the plan

- **Classification:** regular; with lookarounds; with backreferences.
- **Literal shapes** decided without an automaton: exact, prefix, suffix,
  contains, a set of literals (a sorted table or a trie), case-insensitive
  literal sets recognised from `[Xx]` classes, fixed-length runs of
  classes, one class repeated. json-schema-check's shapes move here, each
  tested against the general path.
- **Quick rejects:** minimum and maximum match length, the set of possible
  first characters, for anchored patterns.
- **The alphabet:** the code-point intervals of all sets in the pattern are
  partitioned into classes (minterms), so every automaton steps on a class
  id. Classification costs one 128-entry table lookup for an ASCII
  character and a binary search over interval bounds otherwise.
- **The plan** names the matcher (L0 to L3) for the main pattern and for
  each lookaround body.

### L0: literal and shape matchers

String operations on `&str` (`starts_with`, `==`, a small table), plus SWAR
on `u64` for runs of ASCII classes where it measures faster. No automaton,
no scratch. This is what `regex` calls its "latency optimization" and what
`jsonschema` and Blaze do already.

### L1: a DFA built at compile time

- Subset construction from the L3 NFA, over the class alphabet, stopped at a
  **state and size budget**; a pattern that exceeds it goes to L2 or L3,
  never refused.
- Minimised (Hopcroft or Valmari), with a dead state and, for patterns
  without an end anchor, an always-match state, so `is_match` stops at the
  first decision.
- Assertions are resolved inside the transition function: a state remembers
  the kind of the previous character (start, word, line terminator, other),
  and a step on character `c` evaluates `^`, `$`, `\b`, `\B` at the boundary
  before `c` with both neighbours known; the end of the string is one more
  step. ECMAScript's `\b` is defined by a small fixed set (the ASCII word
  characters, and under `i` also U+017F and U+212A, which fold into it), so
  it fits a DFA, unlike Unicode's.
- Unanchored search is the DFA of `Σ*P`, Σ any code point with line
  terminators included (`[^]*`, not `.*`, which stops at a line
  terminator); an anchored pattern needs none.
- **Layout:** a `Vec<u16>` transition table, rows by state, columns by
  class, special states first so one comparison detects them. A DFA of at
  most 10 states may use a shift-based layout (each class selects a 64-bit
  row; the next state is a shift), measured first.
- **As built (stage E2b, `src/dfa.rs`):** the alphabet is the minterms of
  the pattern's sets, refined by the word characters when `\b` or `\B`
  appears and by the line terminators when `^` or `$` does under `m`, at
  most 255 classes; a state is the NFA states alive before the boundary's
  assertions are decided, plus the previous character's kind only where an
  assertion can tell the kinds apart (since stage E5 also "word under
  `i`", for `\b` and `\B` inside `(?i:...)`, whose word characters add
  U+017F and U+212A); dead is state 0 and accept state 1.
  The budget (`max_dfa_states`, 2,048; `max_dfa_bytes`, 256 KiB) counts the
  states of subset construction, before minimisation, and a construction
  work limit of `max_dfa_states` x 2^14 units bounds compile time when
  states are few but large; minimisation is Valmari and Lehtinen's. On
  json-schema-check's tuning set (741 distinct patterns) 616 build an L1,
  minimised to 26 states at the median, 61 at the 90th percentile and 323
  at most (916, 2,765 and 14,374 bytes); one, the 46,277-character
  `[Mm][Ii]...` alternation, exceeds the budget (4,217 construction states)
  and runs on L3; 124 take an L0 shape.

### L2: a bit-parallel position automaton

For patterns over the L1 budget with at most 64 or 128 positions: a
Glushkov automaton whose active set is a `u64` or `u128`, stepped by
Shift-And with masks for self-loops, short forward edges and exceptions, as
Hyperscan's bit-based NFA does. Built only if measurement shows it beating
L3 on the patterns that need it; the census suggests few will. Not built
as of stage E7: the one tuning pattern on L3 has far more positions than
L2 takes (`PLAN.md`, Decisions, 2026-11-08).

### L3: an NFA simulation that always fits

A Thompson NFA (at most a small constant times E instructions, the form
Linden's PikeVM proof covers), simulated with two sparse sets over its
states, one step per character, O(E) per step. Its scratch is a per-call
buffer of O(E) words. It is the reference automaton every other rung is
tested against, and the fallback that makes the bound unconditional.

### Lookarounds: one linear pass each

Following Mamouras and Chattopadhyay (POPL 2024) and Barrière and
Pit-Claudel (PLDI 2024), without their capture machinery:
- Each lookaround gets a **truth value at every boundary** 0..=n of the
  string. A lookahead with body L is true at i when some `s[i..j]` is in L:
  one right-to-left pass with an automaton for `Σ*·rev(L)` (Σ any code
  point) records it at every boundary. A lookbehind with body B is true at i
  when some `s[j..i]` is in B: one left-to-right pass with an automaton for
  `Σ*·B`. Negative forms negate the bits.
- **k counts distinct lookaround nodes before counted repetitions are
  expanded:** the copies of one lookaround that `{n}` makes share its row of
  bits, since its truth at a boundary does not depend on which copy asks. So
  `(?:(?!x).){100}` has k = 1, and the bound's (k+1) and k_max are counted
  that way.
- Nested lookarounds are computed innermost first; an outer pass reads the
  inner bits as it reads assertions. The main pass reads them the same way.
- Each pass is planned like a pattern of its own (L1, L2 or L3).
- **Rows:** a row is ⌊n/64⌋ + 1 words for n code points (n + 1
  boundaries), so one `u64` covers subjects of at most 63 code points; the
  k rows live in a 64-word array on the stack while k·(⌊n/64⌋ + 1) ≤ 64,
  and in a per-call buffer on the heap beyond that.
- **Shortcuts the census asks for:** a lookahead that can only be consulted
  at boundary 0 is evaluated once, by an anchored forward search that stops
  early (L1 if it fits). Its conditions, as built: the main automaton is
  anchored by `^` without `m` on every path before it reads a character
  (a line start does not count); no lookaround body reads that lookahead;
  and the main automaton never reads it after consuming a code point. It
  covers `^(?!...)` and `(?!...)^`. In SchemaStore it takes 66 of the 136
  lookarounds. Leading lookaheads of a fully anchored pattern built into L1
  as an intersection: not built (stage E6).
- An L1 main automaton reads up to 6 lookaround bits (`MAX_LOOK_BITS`) as
  part of its input symbol (class shifted by the bits, then the bits); with
  more, the main pass runs on L3, which tests them as guards. A pass on L1
  is a Mealy machine whose output is the row bit, carried in bit 15 of each
  table entry, so a pass DFA has at most 2^15 states; reading right to left,
  its state keeps the kind of the character after the boundary, and the
  transition supplies the one before, so assertions stay decided at
  absolute positions. Minimisation starts from the partition by output.
  A pattern's automata share one budget: the main pass is built first, and
  each automaton may spend at most one DFA's limits and its fair share of
  what is left (the remainder over the automata still to build), so a
  refused pass cannot starve the main pass; each NFA holds only the
  intervals of the sets it reads, so all of a pattern's automata hold no
  more intervals than the IR's set nodes, whatever k (stage E6's review).
  Compiling lookarounds into the DFA itself is not done: it can be doubly
  exponential.

### Backreferences

ECMA-262 backreferences make matching NP-hard, so no path keeps a bound
polynomial with a fixed exponent for all of them. The design (`PLAN.md`,
"Semantics", approved by the maintainer on 2026-11-07; built in stage E7,
"As built" below):
- **Accepted when bounded, in a first, narrow class:** the referenced
  group's language is finite and small (`(['"])...\1`, `(a|b)\1`); the group
  is inside no quantifier and no lookaround; the backreference is inside no
  lookaround. The automaton state then carries the group's value from that
  finite set, or "unset" (a group not yet matched, or a forward reference,
  which matches empty); the product is finite, so the pattern is regular and
  the general bound holds with E taken as the product's size, capped like E.
  Under `i` the comparison is by Canonicalize, as the specification's
  BackreferenceMatcher does. Widened by the maintainer on 2026-11-08 (as
  built, below): the conditions apply only to groups the backreference can
  read, and groups under `?`, `{0,1}`, `{0}` and `{1}` are in the class.
- **Why the class is narrow.** Each excluded case changes the answer under
  ECMA-262's path semantics, which the set semantics does not see:
  - a group inside a quantifier is reset at each iteration
    (`^(?:(a)|b)*\1$` matches `ab`, because the second iteration unsets the
    group), and an iteration past the minimum that consumes nothing is
    rejected (`^(?:(b)|)*\1$` does not match `b`; a product that let the
    empty iteration reset the group would match). Both were checked by hand
    against RepeatMatcher. Admitting such groups later needs the reset and
    one empty-check bit per enclosing loop in the product;
  - a group set inside a lookahead keeps the capture of the lookahead's first
    success (`^(?=(a|ab))\1b$` against `^(?=(ab|a))\1b$`);
  - a backreference inside a lookaround body (`^(a|b)(?=\1)`) makes the
    lookaround's truth depend on the group's value, not only on the position,
    so one row of bits no longer describes it.
  The reference matcher checks every case of the class on every test and
  fuzz input.
- **Refused otherwise,** with the reason. SchemaStore has no backreference,
  so JSON Schema users lose nothing measurable.
- **As built (stage E7, `src/backref.rs`):**
  - **Which groups a backreference can read** (the maintainer widened the
    class to rest on this, 2026-11-08). A backreference X can read group
    G's value only if the lowest node holding both is a concatenation that
    matches G's child first (written first, or written after inside a
    lookbehind, whose body is matched right to left), with no negative
    lookaround and no `{0}` between G and that node. Otherwise X reads
    undefined on every path and matches the empty string: a forward
    reference; X inside G, which is still open; G and X in different
    alternatives, which no path takes both of; G inside a negative
    lookaround that X is outside, whose continuation runs with the
    captures from before it (§22.2.2.4); G under `{0}`; and if a
    quantifier holds both, RepeatMatcher resets G at each iteration, so no
    earlier iteration's value is seen. That is static. Such an X is
    accepted wherever it is, whatever G is, and only the groups some X can
    read are carried.
  - **The class check,** after lowering and that relation (charged as
    work, the first thing the module spends), in three passes over every
    backreference that can read a group, in the pattern's order, each
    finished before the next begins. First the structure: the
    backreference inside a lookaround (`Backreference::InLookaround`);
    each group it can read inside a lookaround (`GroupInLookaround`) or
    inside a quantifier that may iterate more than once
    (`GroupInQuantifier`; `?`, `{0,1}`, `{0}` and `{1}` are in the class:
    `(x)?` is `(?:(x)|)` for is-match, since an empty iteration that
    RepeatMatcher rejects leaves the group unset, read as the empty string
    at the same position, `(x){1}` is `(x)` and `(x){0}` sets nothing).
    Then finiteness: each group it can read finite (`GroupNotFinite`), by
    a pass over the IR with assertions and lookarounds read as the empty
    string and each backreference reading only what it can read (so
    `(?:(a)|((?:\1)*))\2` is finite: that `\1` reads nothing, while
    `(a)((?:\1)*)\2` is not). Then small, a limit: an upper bound on its
    strings (every path's product of its sets' sizes, a zero-width path
    counting one) at most `max_backref_values` (1,024); a group that every
    backreference able to read it reads under `i` is counted (after the
    finiteness pass, and only on sets that add strings: not in a
    lookaround's body or under `{0}`), and later
    split, by case classes (a set's classes its size less the members
    that fold to another member), since such a backreference compares
    Canonicalize: `^([a-z]{2})\1$` under `i` has 676 values, not the 2,916
    strings of its closed sets. So a class refusal depends on no limit but
    the relation's work, and a structural refusal comes before a
    finiteness one wherever they lie; `(.)\1` stays refused by the values'
    limit (the maintainer, 2026-11-08), for stage E8's budgeted opt-in.
  - **The product is an IR rewrite, not an NFA product,** so that every
    rung (L0's shapes, L1, L3, the lookaround passes, the boundary-0
    shortcut) and every check (the NFA's 2·E bound, the DFA validator, the
    step counters) applies to it unchanged; an NFA product was set aside
    because the analysis, L0 and the lookaround passes read the IR, so it
    would have needed a second path through each. The rewrite evaluates
    the IR with a context, the value of each carried group (or none), from
    the root down: a node holding no carried group is copied under the
    context, each backreference in it becoming the literal of the value it
    reads (each code point's case closure under `i` at the backreference,
    since BackreferenceMatcher compares Canonicalize under the flags there)
    or the empty node; a concatenation, alternation or group above a
    carried group gives one output per context it can end in, a carried
    group splitting its body by value (the body's paths enumerated, a
    zero-width part kept whole as one atom; for each string, the paths that
    spell it, each set narrowed to that string's code point). A context
    drops a group once no backreference that reads it lies ahead, and the
    outputs that end in one context merge into an alternation. Where a
    concatenation's partial output splits into several contexts, what it
    holds so far becomes a prefix they share, built once where they end
    in one context (`^x{1000}(a|...|j)\1$` has the product's size of
    `^(a|...|j)\1x{1000}$`); what lies between a split and the merge is
    one copy per context, as a tree must hold it. Contexts are interned,
    so the rewrite passes, compares and keys them in O(1), and building or
    projecting one is charged its length as work (stage E7's review: an
    uninterned context of 25,000 groups, copied per value, took
    gigabytes).
    Lookarounds are copied with their index and share their pass, as the
    copies a counted repetition makes do; the indices are renumbered
    densely if a copy is dropped. The rewrite is a loop over explicit
    stacks, as every pass is.
  - **Why it is ECMA-262's answer** (`src/backref.rs` states it in full):
    in the class a carried group is traversed at most once on a path and
    never reset, so its capture is a function of the path; the lookarounds
    read no value and are read through none; an empty iteration changes no
    carried value, so ECMA-262's empty check removes no state the product
    reaches; the premise of "The semantics the engine computes" does the
    rest, and the reference matcher checks it on every test and fuzz input.
  - **Sizes measured:** on the differential suites' generated patterns the
    product's expanded size E' is at most 128 times the pattern's own E
    (265 times under `i`, where a group's sets are case-closed, so it
    has more values, and each value copies what lies after the group until
    its last reader); of test262's backreference patterns, those its
    syntax and match harnesses find refused by a limit are all refused by
    the values' count (`(?<b>.).\k<b>`, a group of `.`).
- **Later, as an opt-in for other users:** a memoised search over (node,
  position, spans of the referenced groups, one empty-check bit per active
  loop), with a stated polynomial bound of the form O(E·n^(2r+1)) for r
  referenced groups (an inference from the literature's bound, to be checked
  before it is stated as the engine's), and a hard step and memory budget
  that returns a distinct "undecided" result rather than a verdict.

## The worst-case guarantee

**Statement.** For every pattern P that `Regex::new` accepts, with expanded
size E ≤ E_max, k ≤ k_max lookarounds, and every string of n code points:
1. `Regex::new(P)` returns in time bounded by the limits: O(|P| + E) to
   parse and lower, refusing as soon as a running count passes a limit; the
   interval sets, whose whole work (intervals stored per set node, and those
   decoded from the Unicode tables, copied and case-closed, a closure costing
   O(R·log M + M) for a set of R intervals and the M = 1,512 folding entries
   before memoisation) is one count capped by `max_set_ranges`; the
   alphabet, refined set by
   set in O(S·M) for S distinct sets and M intervals, capped at 2^22 units
   of work per automaton and 2^23 for all of a pattern's automata (past it
   an automaton keeps L3);
   then, for each of the k+1 automata, at most S_max states of
   subset construction at O(E·C) each, C the number of classes, with any
   intersection product and the minimisation inside the same budget, the
   construction work of all of a pattern's automata capped at twice one
   DFA's (`max_dfa_states` x 2^14 units each), shared as "L1", "As built"
   says; then it stops building. For a pattern with backreferences, before
   the automata: the class check, O(E) plus the work of relating each
   backreference to each group it names, and the product, whose work
   (those relations, the paths, strings and case closures enumerated) is
   one count capped by `max_backref_work` and whose nodes built and
   expanded size E' are capped by `max_backref_product`; the automata are
   then built from the product, with E' in place of E.
2. `is_match` makes at most c·(k+1)·(E+1)·(n+1) steps for a constant c of the
   implementation (c = 4 as built), and at most c·(k+1)·(n+1) table steps
   when every pass runs on L1; its scratch is O(E + k·n) words, none on the
   heap for an L0 or L1 pattern without lookarounds. For a pattern with
   backreferences, E is the product's expanded size E' ≤
   `max_backref_product` (`Regex`'s IR is the product), and k its
   lookarounds, at most the pattern's (copies share a pass): at most
   4·(k+1)·(E'+1)·(n+1) steps.
3. Neither panics, overflows, recurses without bound, nor allocates past the
   limits, on any input; an over-limit pattern is an error, never a slow
   match.

**How it is enforced.**
- **By construction:** no matcher backtracks; every loop either consumes a
  character or works through a set bounded by E; the lookaround passes are
  k + 1 such loops; the DFA budget only switches rungs.
- **By limits checked before construction** (table below), each with its
  own error.
- **By tests:** an instrumented build counts steps, and the fuzz targets
  check the count against the bound on generated adversarial inputs
  (counting shapes, nested quantifiers, the tuning set's largest patterns).
- **By proof:** the matching loops are proven panic-free, overflow-free
  and terminating (P1), and each rung within its step bound, by a Verus
  ghost counter in the matching loops (P2; `docs/VERIFICATION.md`);
  compilation, the parser included, is proven panic-free, overflow-free
  and terminating on every pattern and every `Options` (P3, P3b). Not
  proven: the sum of the rungs' bounds over a lookaround plan's k + 1
  passes, argued from the code; and compilation's time and memory within
  the limits, which rest on the limits' checks and the tests.

**What it does not promise.** E can be large (a cap near 10^5), so E·n can
still be slow; the guarantee is a stated bound, not "ReDoS-proof". Compile
time is bounded, not small, for patterns near the caps.

### Limits (starting values, to be tuned by measurement)

| limit | starting value | why |
|---|---:|---|
| pattern source length | 1 MiB | SchemaStore's largest is 46,277 characters |
| nesting depth | 1,000 | bounds the group stack |
| capturing groups | 65,535 | bounds the group tables; every group is kept |
| set work (`max_set_ranges`) | 1,048,576 | E does not bound it: one set counts 1 in E however many intervals it holds, and building a set (decoding a property, closing it under case folding) costs more than its size |
| expanded size E_max | about 100,000 | SchemaStore's largest is 11,831 positions; for comparison, RE2 refuses counts above 1,000 and `regex` caps its NFA at 10 MiB |
| lookarounds k_max | 64, distinct nodes | each is a pass; one of the census's longest lookaround patterns holds ten (counted by hand) |
| DFA states S_max | 2,048 per automaton | Hyperscan allows 16,384, `regex`'s default full DFA far fewer; to be set from the tuning set's state counts |
| DFA table | 256 KiB per pattern | a schema holds hundreds of patterns |
| classes for L1 | 255 | class ids fit a `u8`; a pattern with more runs on L3 (with `u32` ids, since R alone can pass 65,535), not refused |
| finite-memory backreference product (`max_backref_product`) | 100,000, as E_max | the product is the pattern the matchers run: its expanded size E' takes E's place in the bound, capped by the smaller of this and E_max, and the nodes built while making it are capped by this number |
| a backreferenced group's strings (`max_backref_values`) | 1,024 | the class asks for a small finite language; counted as an upper bound before anything is built, so that `(.)\1` (1,114,112 strings) is refused at once |
| backreference work (`max_backref_work`) | 4,194,304 | relating each backreference to each group it names and enumerating the carried groups' paths and strings cost more than the nodes they make (a `\k<name>` over many groups of one name; a group whose paths repeat strings) |

Each is a field of `Options` with these defaults, so a caller with trusted
patterns can raise them.

## Alternatives set aside, and why

| alternative | prior art | why not the default | kept for |
|---|---|---|---|
| A lazy DFA (built while matching) | `regex-automata`'s hybrid, RE2 | a shared cache needs `std`'s locks, `unsafe`, or a fixed-capacity atomic table, and access to it is the cost that shows on short strings; give-up rules add a fallback anyway | a caller-owned-cache API for long strings, if measurement asks |
| Derivative-based DFA (lazy or eager) | .NET NonBacktracking, RE#, resharp | lazy has the cache problem; RE#'s lookarounds are restricted to the edges; interning terms needs a map and a hash safe against crafted terms; no polynomial mechanised size bound found | a DFA construction method to compare with subset construction, and intersection for leading lookaheads |
| Memoised backtracking as the main engine | corvus-regex-ecma262, Davis et al. 2021, Ruby 3.2, Linden's MemoBT | an O(E·n) memo table per call, slower per character than an automaton for the same bound | the opt-in backreference path |
| Backtracking under a step budget | regress, perex, QuickJS, Irregexp, `jsonschema` through fancy-regex | no bound: a budget turns a slow match into an error, and the verdict then depends on the budget | nothing |
| A PikeVM only | regex-lite (the engine replaced) | roughly 100 to 150 ns a match on short strings (an estimate in json-schema-check's `ARCHITECTURE.md`, C7); no shortcuts | L3, the fallback and reference |
| A full DFA only | (none in production) | exponential for `.*a.{k}`; Unicode classes inflate it | L1 under its budget |
| Translating to another engine | `jsonschema`, fastjs-regex | dependencies, `unsafe`, and dialect differences each translator lists | nothing |
| JIT or native code | Irregexp, perex's `native` tier | executable memory needs `unsafe` | nothing |
| Bitstreams for whole strings as the main engine | Parabix (Cameron et al. 2014) | general compilation of regex operators to bit operations is complex and unmeasured at this scale | a research lead for strings of at most 64 characters (`PLAN.md`) |

## SIMD: a later opt-in, kept only for a measured gain

**The rule** (the maintainer, 2026-11-07, with smalti-json's rules,
adopted: its AGENTS.md, "Portable by default" and "Fast", and its PLAN's
SIMD gate). SIMD here means `std::simd` only: no `asm!` and no `core::arch`
intrinsics. `std::simd` is nightly-only (`portable_simd`), so SIMD code is
an opt-in behind a `--cfg` (built with `RUSTC_BOOTSTRAP=1` on the pinned
compiler, as smalti-json's opt-in build is), never the default build, which
stays scalar with SWAR on `u64`. It starts only after the scalar engine
exists and is measured, and under smalti-json's gate: scalar rounds have
stopped paying, and a fresh-context review finds no scalar idea left worth
trying first. Each SIMD section is A/B'd against the scalar path under the
full protocol on all three cores, with the next compiler, and kept only for
a measured gain; a core where it loses keeps the scalar path, as
smalti-json's Arm string scans did. In a proof, a `std::simd` function is
trusted, as smalti-json's scans are in its Verus proof, so each section
lengthens the trust list.

**Where it could apply,** from the most to the least promising on this
workload:
1. **A prefilter for unanchored patterns on long strings.** A first-byte or
   rare-byte search ahead of the automaton, as `memchr` does. 11% of the
   string values in the tuning set's instances are over 64 bytes (the
   census), but 80% of patterns are anchored at both ends, and `regex` and
   RE2 decline prefilters for anchored patterns.
2. **Class bitmasks for short strings.** One or two vector compares (or a
   nibble table through `swizzle_dyn`, fast only where SSSE3 is enabled,
   which is not the x86-64 baseline) give, for a 16- or 32-byte chunk, one
   bit per position for membership in a class: the input to the `u64`
   bitstream lead and to Shift-And.
3. **Several patterns at once.** The Shift-And states of a schema's few
   `patternProperties` patterns side by side in one vector, one key read
   once.
4. **An ASCII check of the whole string,** to pick the ASCII path. `core`'s
   `is_ascii` already works a word at a time.
Not the DFA itself: a table DFA's step is one dependent load, which a vector
does not shorten (the shift-based DFA is the scalar answer to that).

**What it is likely worth on 8 to 14 bytes: little, possibly less than
nothing.** A median string fits one 16-byte vector, so the loop disappears,
but the set-up does not:
- smalti-json's measured record: a `std::simd` string scan won 6.5 to 9.7%
  on Zen 3's long-string `strings` read, lost on the A73 (`to_bitmask`, 7.7
  to 8.0% on `twitter`; a nibble mask mixed), and the Arm scans stayed
  scalar; on Zen 3, every variant that put a movemask on the critical chain
  lost (its rounds 126 and 127). The A53 loads 8 bytes a cycle whether
  scalar or vector.
- `memchr`'s vector search has slightly worse latency than a naive loop on a
  haystack of a few bytes (its documentation).
- The fast short-string tricks read past the end into zero padding, which a
  safe `&str` cannot; `Simd::load_or_default` loads a short slice safely,
  but at a cost not measured here, and without over-reading Lemire measured
  about 7 ns against 1 to 3 ns for a small-set check (2022).
So the expected value is in long strings (lead 1) and in the bitstream lead
(2 with 3), not in the median string; the order above is the order to try
them, after stage E3's tables show where the time goes.

## Designed for proof

The proof track (`PLAN.md`) climbs smalti-json's rungs; the design keeps
them reachable:
- **Matching loops are small and separate from construction.** An automaton
  is a few `Vec`s whose invariants (every transition names a state, every
  class id is in range) are **checked once by a validator after
  construction**, so a proof of the loop needs only the validator's
  postcondition, not a proof of subset construction.
- **No recursion anywhere**, explicit stacks with stated bounds, `u32`
  indices, checked arithmetic where a size is computed.
- **Rungs:** panic- and overflow-freedom and termination of the matchers
  (and of the parser, whose input is untrusted too); then the step bound,
  with a ghost counter; then the DFA against its NFA; then the NFA against
  the IR's set semantics; then that semantics against ECMA-262 for
  backreference-free patterns, by a transcription audited and tested against
  Warblre's engine (Linden's work is the blueprint, ideas only).

## Open questions this design leaves to measurement

1. Bytes or characters: stepping a byte-level UTF-8 automaton or classifying
   `char`s (chosen: characters, because it keeps Unicode sets from inflating
   the DFA and keeps the semantics in code points, as the specification's
   is); to be A/B'd once L1 exists.
2. The L1 budget: state counts of the tuning set's patterns decide S_max;
   the held-out set's patterns are never used to choose it.
3. Shift-based against table DFA for small automata; L2 against L3 for the
   patterns over the budget.
4. One union automaton for a schema's `patternProperties` against one per
   pattern, at 2 to 10 patterns and short keys.
5. The lookaround passes against alternatives on short strings (an L3 main
   pass with guards, the leading-lookahead shortcut, intersection).
6. `u64` bitstreams for short strings.

## What the validator changed

Only `src/ecma.rs` in json-schema-check, the validator the engine was
written for, under that project's rules and measurement (`PLAN.md`, E4):
`ecma::Pattern` wraps this engine's `Regex` (`Regex::with_options`,
`Regex::is_match`), its `Unsupported` carries the engine's error text, and
the regex-lite dependency went. Behaviour changes there were the
validator's decisions, notably that `u`-mode syntax refuses the Annex B
forms its translation accepted (`PLAN.md`, "Integration").
