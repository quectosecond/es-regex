# Which ECMA-262 features JSON schemas' patterns use: a census of SchemaStore, json-schema-check's sets and the test suite

Notes compiled 2026-11-07. Provenance tag used below:
- **[measured]**: counted by `tools/pattern-census` (this repository, as of
  the commit that adds this note), built with rustc 1.98.1 and run in a
  container, on the data the validator's benchmark had already fetched.
  Nothing was downloaded for it. To repeat a count:
  `pattern-census schemas LABEL <SchemaStore>/src/schemas/json`, and the
  `set`, `cases` and `strings` modes the tool's header describes.

The engine's scope and its fast paths should follow what real schemas use.
This note counts it.

---

## 1. Method

### Takeaway
Patterns are taken from schema positions only and classified lexically, as
ECMA-262 reads them. The counts are exact for what the scanner classifies;
the classification is not a validation of the pattern.

### What was read
- **SchemaStore** at commit `5decc3eb24dc77847a428816a9dcefb44bc9cc73`
  (Apache-2.0), every file of `src/schemas/json/`: 1,015 schemas, all parsed.
  This is the whole catalogue, every draft, the held-out schemas of
  json-schema-check among them; that set was not examined on its own.
- **json-schema-check's tuning set** (its `bench/sets/tuning.txt`): the 256
  schema and resource files it names, plus `jsonschema`'s keyword cases
  (`keywords.json`, at `jsonschema`'s tag `rust-v0.60.2`).
- **The JSON-Schema-Test-Suite** at `245a45a`, directories `draft2020-12`,
  `draft2019-09` and `draft7`: 222 files.
- **Instance strings, as a proxy for what patterns see:** every object key
  and string value in the tuning set's 1,298 instance files (4 not read:
  their file names hold spaces, which the set list's format splits).

### How
- A pattern is a string under `pattern`, or a key of `patternProperties`,
  in any subschema keyword of drafts 7 to 2020-12 (`properties`, `$defs`,
  `definitions`, `items`, `allOf`, `not`, `if`, `dependencies`, and the
  rest). Strings under `examples`, `default`, `enum` and unknown keywords are
  not counted.
- Each distinct pattern is scanned once: escapes, classes, groups,
  lookarounds, backreferences, quantifiers and anchors, with the syntax
  that only Annex B allows (a `SyntaxError` under `u`) flagged apart.
- **Positions** estimate a Glushkov automaton's positions (or a Thompson
  NFA's character states): every atom counts one, and a counted repetition
  multiplies its operand by its upper bound (`x{n,}` by n + 1).
- "occurrences" counts every place a pattern appears, "distinct" each
  pattern text once, "files" the schemas with at least one such pattern.

---

## 2. SchemaStore: almost every pattern is regular, anchored and small

### Takeaway
Of SchemaStore's 1,267 distinct patterns, **1,222 (96.4%) need only a
regular engine with `u` syntax and no Unicode property data**, and they are
99.1% of the 8,200 occurrences. **44 distinct patterns (3.5%) use
lookahead**, in 32 schemas; **none uses lookbehind or a backreference**;
13 use `\p{...}`, in 2 schemas. **No pattern uses syntax that is an error
under `u`.** 80% are anchored at both ends, and 88.6% have 64 positions or
fewer. [measured]

### Counts (distinct patterns of 1,267; occurrences of 8,200; schemas of the 490 with a pattern)

| what the pattern needs | distinct | occurrences | schemas |
|---|---:|---:|---:|
| a regular engine, `u` syntax, no property data | 1,222 | 8,129 | 486 |
| lookaround | 44 | 69 | 32 |
| of which negative lookahead `(?!` | 42 | 66 | 31 |
| of which lookahead `(?=` | 9 | 11 | 4 |
| of which lookbehind `(?<=`, `(?<!` | 0 | 0 | 0 |
| backreferences `\1`, `\k<name>` | 0 | 0 | 0 |
| Unicode property escapes (`\p{Cc}`, `\p{L}`, `\p{M}`, `\p{Nd}`) | 13 | 17 | 2 |
| Annex B syntax (an error under `u`) | 0 | 0 | 0 |
| an error in every mode | 0 | 0 | 0 |

| shape | distinct | occurrences | schemas |
|---|---:|---:|---:|
| anchored at both ends, `^...$` | 1,009 | 4,218 | 389 |
| anchored at the start only | 97 | 3,084 | 106 |
| anchored at the end only | 26 | 78 | 20 |
| unanchored | 135 | 820 | 154 |
| a top-level alternation (`^a|b$`, whose anchors bind one branch each) | 30 | 93 | 43 |
| a plain literal after the anchors (`^x-`, `^lit$`) | 82 | 202 | 85 |
| a quantifier over a group holding a quantifier (`(a+)+`-like) | 187 | 382 | 171 |
| a counted repetition `{n}`, `{n,}`, `{n,m}` | 127 | 750 | 161 |

The start-only shape is few patterns used many times: `^x-` and its kin
(3,084 occurrences of 97 patterns).

### Atoms and syntax (distinct patterns)
- Classes `[...]` in 956, ranges in 371, negated classes in 101; `.` in 141.
- Escapes: identity escapes of syntax characters (`\.`, `\/`) in 330, `\d`
  in 108, `\s` 62, `\w` 37, `\S` 18, `\-` inside a class 22, `\uXXXX` 9,
  `\xHH` 2, control escapes 6, `\W` 3, `\D` 1; `\b` in 3.
- Groups: capturing in 728, non-capturing in 87, named in 11 (2 schemas,
  no backreference to them); lazy quantifiers in 4 (no effect on whether a
  pattern matches).
- Non-ASCII: one class with a non-ASCII member; no non-ASCII literal.

### Size (distinct patterns)
- Length: median 39 characters, 90th percentile 263, 99th 704, largest
  46,277.
- Positions: median 14, 90th percentile 67, 99th 240, largest 11,831. 695
  have 16 or fewer, 427 have 17 to 64, 110 have 65 to 128, 27 have 129 to
  256, 7 have 257 to 1,024, one more.
- Counted bounds: of the 127 patterns with one, the largest bound is 5 at
  the median, 64 at the 90th percentile and 256 at most; 7 reach 100, none
  1,000.
- **The largest patterns are case-insensitive literal alternations spelled
  with two-letter classes**, `^([Mm][Ii][Cc][Rr][Oo]...|...)$`: the five
  longest are of this form, the largest with 11,831 positions.

### The lookaround patterns
They are mostly exclusions written as a negative lookahead at the start:
a reserved name (`^(?!variables$).+$`, `^(?!pattern|events|symbols)$`), a
forbidden prefix (`^(?!org\.bukkit\.)...`), or path and URI rules
(`^(?!.*%(?![0-9A-Fa-f]{2}))https?:\/\/...`, nested negative lookaheads,
`(?!.*\.\.)`). Every one is anchored, and no lookahead body holds a
backreference (some nest a further lookahead).
json-schema-check's benchmark pool left 28 SchemaStore schemas
with test instances out because of such a pattern (its
`bench/sets/pool.txt`, rule 3), every one for lookahead.

---

## 3. json-schema-check's tuning set and the test suite

### Takeaway
The tuning set holds only patterns the validator accepts today (its rule 3
excludes the rest), so all 738 of its distinct patterns are regular and
property-free; they are larger than SchemaStore's average. The suite's
patterns are tiny; 3 distinct patterns need `\p{...}` (`\p{Letter}`,
`\p{digit}`), the cases json-schema-check skips. [measured]

| | tuning set | test suite (3 drafts) |
|---|---:|---:|
| files with a pattern / read | 132 / 256 | 24 / 222 |
| occurrences / distinct | 2,317 / 738 | 122 / 37 |
| regular, `u` syntax, no property data (distinct) | 738 | 34 |
| `\p{...}` (distinct) | 0 | 3 |
| anchored at both ends (distinct) | 658 (89.2%) | 18 |
| a plain literal after the anchors (distinct) | 22 | 12 |
| positions: median, 90th, 99th, max | 26, 86, 232, 11,831 | 1, 3, 5, 5 |
| 64 positions or fewer (distinct) | 610 (82.7%) | 37 |

`jsonschema`'s keyword cases hold 3 distinct patterns (`A[0-9]{2}Z`,
`f.*o` and one more of the same size).

---

## 4. The strings patterns see are short and ASCII

### Takeaway
In the tuning set's instances, object keys (what `patternProperties`
matches) are 8 bytes at the median and 29 at the 99th percentile; string
values are 14 bytes at the median and 82 at the 90th percentile. Over
99.6% are ASCII. This is a proxy: which strings meet a pattern depends on
the schema. [measured]

| strings | count | ASCII-only | median bytes | 90th | 99th | max | <=16 | 17-64 | 65-256 | >256 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| object keys | 98,612 | 98,606 | 8 | 16 | 29 | 73 | 91,636 | 6,973 | 3 | 0 |
| string values | 41,615 | 41,471 | 14 | 82 | 412 | 35,868 | 23,404 | 13,471 | 4,101 | 639 |

---

## Implications for es-regex

- **Adopt:** a regular core first. A linear-time automaton engine with `u`
  syntax covers 96.4% of SchemaStore's distinct patterns and 99.1% of
  their uses, and every pattern of the tuning set.
- **Adopt:** lookahead next, before backreferences or lookbehind. It is the
  only non-regular feature SchemaStore uses (44 patterns, 32 schemas), and
  it is what keeps 28 schemas out of json-schema-check's benchmark today.
  No lookahead body seen holds a backreference (some nest a further
  lookahead), so a linear-time treatment of lookaround without
  backreferences, nesting included, covers all of them.
- **Adopt:** `\p{...}` for General_Category (`L`, `M`, `Nd`, `Cc`, `Letter`,
  `digit`) as the first property data; Script and binary properties can
  follow, as the test suite and test262 require.
- **Adopt:** fast paths for anchored patterns and for per-call setup:
  80-89% of patterns are anchored at both ends and the strings are 8-14
  bytes at the median, so a fixed cost per call weighs as much as the
  matching loop.
- **Adopt:** a literal-set analysis that recognises case-insensitive
  literal alternations spelled with `[Xx]` classes: the largest patterns are
  of that form, and a trie or a deterministic automaton of their literals is
  far smaller than their expanded positions suggest.
- **Open:** Annex B syntax. SchemaStore uses none, and JSON Schema 2020-12
  asks for `u`; json-schema-check's translation accepts some of it today
  (a lone `{`, `\p` without braces). Whether the engine accepts Annex B
  forms, refuses them, or offers both is a scoping decision.
- **Open:** counted repetition. Bounds stay at 256 or below, so expanding
  them is affordable here, but untrusted schemas can write `{1000000}`, so
  a size limit is needed either way.

## Candidate closed leads

- **Backreferences as a priority.** No SchemaStore pattern uses one. They
  stay in scope for ECMA-262 conformance, but no performance work is owed
  to them.
- **Lookbehind as a priority.** None in SchemaStore; conformance only.
- **Lazy quantifiers as a feature to optimise.** For a yes-or-no match they
  mean the same as greedy ones.

## What would be new

No published census of the regex features JSON schemas use was found by
this project's review (the sourced notes beside this one cover what was
searched). Studies of regex use in general exist (Davis et al., FSE 2019,
cited in the review's notes); this note is narrower and is evidence for
scoping, not a claim.
