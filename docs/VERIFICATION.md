# Verification

What es-regex's matching code, its parser and the rest of its construction
are proven to do, by which tool, what the proof takes on trust, and how to
run it. The proof track's rungs and their
order are in `PLAN.md` ("Proof track"); the record of each rung is in
`METRICS.md`.

## What is proven (P1)

**The claim.** For every compiled pattern whose DFAs passed their validator
(`Dfa::check`), as `Regex::new` builds them, `Regex::is_match` cannot
panic, cannot overflow, and terminates, on every haystack. Verus checks it
for:
- **L0**, the literal shapes (`literal.rs`: `Literal::is_match`,
  `fixed_at`, `CharSet::contains`);
- **L1**, the DFA (`dfa.rs`: the search `Dfa::run`, the search that reads
  lookaround rows `Dfa::run_rows`, a lookaround's pass `Dfa::pass`, the
  class lookup `Alphabet::class`, the row filler `set_range`);
- **L3**, the NFA simulation (`pikevm.rs`: the search and the anchored
  search, a lookaround's pass, the epsilon closure, the sparse sets);
- **the lookaround passes** (`look.rs`: the rows' buffer on the stack or
  the heap, each pass in order with the rows before it, the boundary-0
  shortcut, the main pass);
- the dispatch, `Regex::is_match`.

**What the words mean.**
- *Cannot panic:* no index, slice, `split_at_mut` or shift is out of range,
  and no `unwrap` fails. Allocation failure is not a panic: it aborts, and
  vstd models allocation as always succeeding.
- *Cannot overflow:* no arithmetic overflows, checked as a debug build
  checks it, on any target whose `usize` has 32 bits or more (the proof's
  bounds stay below 2^31).
- *Terminates:* every loop, by a decreasing measure: the code points not
  yet read, or for a closure the capacity left in its set plus its stack.

**The validator's postcondition.** `Dfa::check` is proven to return true
only for a DFA that has `Dfa::wf`: at most `MAX_LOOK_BITS` (6) lookaround
bits, one lookaround for each, and rows of at most 255 · 64 symbols. That is
the precondition of the L1 loops, and `Regex::is_match` requires it of
every DFA in its plan (`Regex::wf`). The L0 shapes and the NFA need none:
their loops are safe on any value of their types. What links construction
to the loops is the validator; that construction plans only DFAs that
passed it is proven from P3b (`Regex::new` ensures `Regex::wf`, below).

**In place.** The annotations live in `src/` itself, behind
`cfg(verus_keep_ghost)`, which only Verus sets; the proof's trusted
specifications of `core` and `alloc` are `src/trusted.rs`, compiled only
under that cfg. Plain rustc sees none of it: the release build's code is
the same, function for function, with every annotation removed (checked at
P1 and again at each rung, `METRICS.md`). Where the verifier needed the
code itself changed, each change is listed in `METRICS.md` (the rung's
round) with what it compiles to.

## What is proven (P2): the step bound

**The claim.** The same matching code takes at most the steps the fuzz
target `bound` checks, counted where its counter counts them (every
`count.step()`), on n code points:
- **L3** (`pikevm.rs`): a search (`run`, `run_rows`, `run_anchored_rows`)
  at most L·(2n + 1) steps for an NFA of L instructions, and a
  lookaround's pass at most L·(2n + 1) + n + 1; each therefore at most
  **4·(E + 1)·(n + 1)** for every E with L <= 2·E (`pikevm::l3_bound`).
- **L1** (`dfa.rs`): the search, the search with rows and a pass each at
  most **n + 1** table steps.
- **The NFA** (`nfa.rs`): `Nfa::check(e)` returns true only for an NFA of
  at most **2·e** instructions, which is the L <= 2·E the L3 bound needs:
  every NFA of a pattern passed it, with E its expanded size (a body's own
  E for a lookaround's NFA).
- **Each lookaround's row**, as the plan computes it (`Pass::by_plan`: the
  boundary-0 shortcut, a pass on L1 or on L3), within a pass's bound for
  its body's NFA.

**How.** A tracked ghost counter, `steps`, is passed down the matching
functions and incremented beside each `count.step()`; each function
ensures how far its counter moved. A closure's counter moves by at most
what its set grows, an instruction being popped only after it entered the
set; a search's, by 2·L a boundary (the closures into the boundary's set,
and the threads examined in a step), a pass's by 2·L + 1. Where a caller
cannot hand a counter on (the lookaround driver's closures; this Verus
cannot pass a ghost argument from inside a verified closure), the callee
starts one of its own and the bound is asserted there (`Pass::by_plan`)
or is its callees' (`Looks::main_pass`).

## What is proven (P3): the parser

**The claim.** `parse::parse`, the first step of `Regex::new`, returns an
`Ast` or an `Error` on every pattern and every `Options`, without a panic
or an overflow, and the tree it returns has every child before its parent
(`Ast::wf`: the root is a node, and each node's children, a list within
`children` or a body, have smaller indices), the shape the walks over the
tree rely on. Verus checks it for:
- **the main loop** (`Parser::run`), whose measure is the bytes left of the
  pattern: every iteration reads at least a character or returns;
- **every step it takes**: the start (`parser`), reading characters
  (`peek`, `bump`, `eat`, `pos_incl`), the node arena (`node`, `adopt`,
  `push_term`, `frame`, `finish_alternative`, `finish_disjunction`),
  quantifiers (`quantifier`, `braced_quantifier`, `digits`), groups
  (`open_group`, `new_group`, `modifiers`, `close_group`, `group_name`),
  escapes (`atom_escape`, `character_escape`, `unicode_escape`, `hex4`,
  `property`, `word`) and classes (`class`, `class_atom`), with
  `has_group_name`, `cmp_decimal` and `perl`;
- **the checks that need the whole pattern** (`finish`): backreference
  numbers, the names' sort, `\k<name>`'s resolution, and the duplicate
  names' walk (`check_duplicate_names`, `names_repeat`);
- outside `parse.rs`, what the parser calls and the proof does not trust:
  `Error::new`, `Error::span`, `CodePointSet::contains`.

**What the parser keeps** (`Parser::wf`, between any two steps): `pos`
within the pattern, which holds at most `isize::MAX` bytes, so an offset
plus a few bytes cannot overflow; the group count at most `pos`, each group
having read its `(`, so the count plus one cannot overflow (on a 32-bit
target); the running lower bound on E within `max_expanded_size`; every
open group's alternatives beginning within `alts`, an inner group's no
earlier than an outer one's, so that closing a group always has an
alternative to fold; the node ids held in `children`, `terms` and `alts`
no more than the nodes made, which keeps a list's `u32` offset exact; every
held id a node; and every node's children before it.

**Termination.** Every loop has a decreasing measure: the bytes left of
the pattern for the loops that read it (each step `bump`s past a character
`peek` found, or returns), the bytes or items left for the loops over a
slice, and for the duplicate names' walk over the tree, a measure that
weighs a node to visit b^(id + 1) and a finished node's marker 1, for b
above any node's number of children: a node visited is replaced on the
stack by its marker and by children of smaller index, which weigh less in
all, because every child comes before its parent.

**What the words mean** is as at P1, with one addition. The parser's
vectors grow with the pattern, and vstd models a push as always
succeeding. Rust aborts when an allocation fails, but panics ("capacity
overflow") when a vector's capacity would pass `isize::MAX` bytes. No
vector of the parser can come near that on a 64-bit target (their lengths
are bounded by the `u32` node ids and the pattern's `u32` length); on a
32-bit target, a pattern of tens of megabytes with `max_expanded_size`
raised far above its default could reach it with the node arena, which the
proof's model does not see.

## What is proven (P3b): the rest of construction

**The claim.** `Regex::new` and `Regex::with_options` return a `Regex` or
an `Error` on every pattern and every `Options`, without a panic or an
overflow, and every `Regex` they return has `Regex::wf`: every DFA of its
plan passed its validator, which is what `Regex::is_match` requires (P1).
The boundary that P1 and P3 read from the code is so proven, up to the
items taken on trust below. Verus checks it for `Regex::build`, which both
call, and for every stage of construction in its order, each stage proven
on its own against the contracts of the stages it calls:

| stage | requires | ensures, of what it returns |
|---|---|---|
| `parse::parse` (P3) | -- | `Ast::wf`, `Ast::ordered` |
| `ir::lower` | `Ast::wf`, `Ast::ordered` | `Ir::wf`, `Ir::within(opts)`, `Ir::refs_within`, `Ir::ordered` |
| `backref::product` | `Ir::wf`, `Ir::ordered` | `Ir::wf`; E' at most `max_backref_product` and at most `max_expanded_size`; at most 2·`max_backref_product` nodes |
| `Nfa::new` | `Ir::wf` | at most 2·E instructions, E the IR's `expanded_size`; it reads the IR's lookarounds |
| `Nfa::body`, `Nfa::body_as_written` | `Ir::wf` | `body_built`: the node is a lookaround, and the NFA of its body has at most 2·E_m instructions, E_m the body's entry of `Ir::sizes`, and reads the lookarounds numbered below the node's own |
| `analysis::analyse` | `Ir::wf` | (it returns) |
| `Looks::new` | `Ir::wf` | `Looks::wf` (every DFA of the plan passed its validator); one pass per lookaround |
| `Dfa::new`, `Dfa::build`, `Dfa::with_mode` | -- | `Dfa::wf`; at most `max_dfa_states` states and at most 2^16 (2^15 for a pass); at most `max_dfa_bytes` bytes of tables; 1 to `MAX_CLASSES` classes; the shared work never grows, and on success the work taken is within one DFA's limits (`Work::one`) |
| `Plan::new` | -- | a DFA it plans has `Dfa::wf`; it plans no lookarounds |
| `Regex::build`, `Regex::new`, `Regex::with_options` | -- | `Regex::wf` |

**The IR's shape and limits.** `Ir::wf` is the IR's form of `Ast::wf`: the
root is a node, and every node's children come before it, each `Concat` or
`Alt` list within `children`. Lowering establishes it, and the product
establishes it again of its output; the NFA's construction, the analysis
and the lookarounds' plan require it, and their walks end by it. Lowering
also proves what its limit checks give (`Ir::within`): at most E nodes,
and E (`expanded_size`) within `max_expanded_size`; fewer child entries
than nodes, and no more backreference groups (`ref_groups`) than nodes; at
most `max_lookarounds` lookarounds; the intervals stored no more than the
set nodes hold (a slot shared by several nodes counted at each), and those
with the work of building them within `max_set_ranges`. And it proves that
every lookaround's index is below their count, and every numbered
backreference reads one entry of `ref_groups` (`Ir::refs_within`).
And it proves what the backreference class check reads beyond the shape
(`Ir::ordered`): every interval of `ranges` written low end first, each
being a set's; every repetition's minimum at most its maximum; and the
group count at most `isize::MAX`, so that one more fits a `usize`. The
first comes from the sets' invariant, the other two from the parser
(`Ast::ordered`), which refuses `{n,m}` with n > m and counts a group per
`(` of a pattern of at most `isize::MAX` bytes.

**What each module keeps.**
- *Lowering* (`ir.rs`: `ir::lower`, the walk's `enter` and `exit`, the
  node arena, the set nodes and class sets, and `Ir::sizes`). The walk
  ends by P3's measure: a node to enter weighs b^(id + 1) and an exit 1,
  for b above any node's number of children. That every `Exit` finds its
  children's results on top is the walk's invariant: the results held and
  those the stack will leave make one, and below every `Exit` the tasks
  leave none, net. E is carried as the sum of the results' sizes, which is
  at least the nodes made, since every node counts in its parent's size.
  The intervals it stores are each a set's (the sets' invariant, below),
  so written low end first, the sets of its memo tables included.
- *The backreference class check* (`backref::classify`, with `languages`
  and `Ir::groups`, which only it calls). Its postcondition is what the
  product rests on: on success, the work within `max_backref_work` (a
  charge refuses past the limit, `languages` likewise, and the work only
  grows), and some work charged if the spine holds a node (a backreference
  is charged before it is given a group to read, and the spine is built
  from those groups). Every index is a node's, a group's or a list's
  within its table: a parent is `NONE` or a node after its child, from
  `Ir::wf`'s order, so each walk up the tree ends (by `u32::MAX` less the
  node) and indexes only nodes; a node of depth above 0 has a parent, so
  the walks that compare depths never step to `NONE`; a group's node is
  `NONE` or a node, and every group a backreference can read has one, so
  the class's three passes index them unguarded; the readable map has no
  more keys than there are backreferences, so the count of those that
  read nothing does not underflow. A set's size and a repetition's count
  take `Ir::ordered`; the tables sized `group_count + 1` take its bound.
- *The backreference product* (`backref.rs`), from the class check's
  result to the output IR: the arena's builders, a backreference's literal,
  the substitution, the copies, the paths, a group's values, the shared
  prefixes, the merging, the spine's evaluation and the compaction into an
  IR. Between any two steps (`Build::wf`): the input has `Ir::wf`; every
  output node's children come before it; the nodes built are within
  `max_backref_product` and the work within `max_backref_work`; a context
  holds at most `u32::MAX` entries; every shared prefix was charged, comes
  after its parent and holds nodes that exist; and some work was charged if
  the spine holds a node. The loops that charge every step (the
  substitution, the odometer over a path's sets, the merging's rounds) end
  by the work left; the walks that charge nothing (the copies, the paths,
  the compaction) by the walk measure over the arena as the walk began; a
  prefix's chain because a parent comes before its prefix; the spine's
  evaluation by the work left, then its frames' weight. The compaction
  emits a node after its children, so its output has `Ir::wf`.
- *The NFA's construction* (`nfa.rs`): a task to compile a node weighs
  b^(node + 1), a repetition's tasks (copies left)·(body + 1) plus a
  constant, for b above twice any list's length and any repetition's
  bound; each step replaces a task by tasks that weigh less in all. The
  2·E bound that P2 proved of `Nfa::check` is now a postcondition of the
  constructors.
- *The DFA's construction and minimisation* (`dfa.rs`): the alphabet's
  partition charges its pieces and twice the set's intervals before it
  makes them, within `ALPHABET_WORK`, and keeps 1 to `MAX_CLASSES` classes;
  a closure ends because a visit pushes only an instruction not stamped in
  its epoch, and stamps it; the subset construction makes a state only
  while the states and the bytes of their tables stay within their
  budgets; the minimisation's loops end because a split pops the sets it
  touched without pushing any and numbers every new set below the
  partition's fixed table, and it makes no more rows than it was given, so
  its result keeps the construction's bounds. `Dfa::wf` comes, as at P1,
  from the validator, which `with_mode` runs last.
- *The analysis and the plan* (`analysis.rs`, `literal::CharSet::new`,
  `look.rs`, `lib.rs`): the analysis's walks weigh a node b^(n + 1) for b
  above any list's length; `Looks::new` builds one pass per lookaround; the
  shared budget (`Shared::build`) only shrinks, its bytes left and its work
  left alike, whatever a construction did with its share, and divides the
  work left by the automata left, at least one; `only_at_start`'s walk
  marks each instruction once.
- *The sets and the Unicode decoding* (`set.rs`, `unicode/`):
  `CodePointSet::wf`, the invariant the type's documentation states (every
  interval within U+0000 to U+10FFFF and clear of the surrogates, each
  ending at least two before the next begins, so that none overlap or
  touch), is the type's invariant (`verifier::type_invariant`; from the
  class check's round), which Verus checks wherever `set.rs` makes a set,
  so that it holds of every set, one read from a map included
  (`CodePointSet::lemma_wf`). It is established from any intervals by
  `from_ranges` and kept by `union`, `intersection` and `complement`,
  each with its length bounded (at most two intervals for one given, the
  two lengths added, the length plus two), and it holds of every set the
  decoder builds (`property_set`, `case_closure`, `id_sets`). Their work
  counter counts what they add: unless it saturates, a property's set
  holds at most two intervals per unit of work plus two, and a case
  closure's two per unit, so that lowering's count against
  `max_set_ranges` bounds them.

**What the words mean** is as at P1 and P3, with the same limit of the
model: vstd models a vector's growth as always succeeding, and sees
neither an allocation's failure (an abort) nor the panic when a capacity
would pass `isize::MAX` bytes. Most of construction's vectors are bounded
through its limits (E, the work, the states and the bytes), but not all.
In the product, `cartesian` asks for `a.len()·b.len()` entries
(saturating) before it charges anything, bounded only by about
`max_backref_work`²/4, which could pass `isize::MAX` bytes on a 32-bit
target (that the class check's limit on values bounds it is a hypothesis,
neither proven nor tested); the NFA's builder may emit up to about
`u32::MAX` instructions before its 2·E check refuses; and the DFA's
construction keeps each state's instructions as a key, which the byte
budget, counting the tables only, does not bound. `METRICS.md` (P3b,
"Limits") lists each allocation and what bounds it.

## What is proven (P4, first round): the DFA against its NFA

P1 to P3b prove that the engine does not panic, overflow or run forever,
and that it stays within its budgets. P4 is the first rung that says what
an answer *is*. Its first round takes the last stage of construction:

> Where `Regex::is_match` answers with the DFA (L1, a pattern without
> lookarounds whose DFA fits the budget), its answer on every string is
> whether the pattern's NFA matches somewhere in that string.

In the code: `Regex::is_match` ensures
`self.on_dfa() ==> r == self.nfa_matches(haystack@)`, where `nfa_matches`
is `Nfa::matches` of the pattern's NFA, the specification below. It says
nothing yet of whether the NFA is the pattern's (the next rounds: the NFA
against the IR's set semantics, then the IR against ECMA-262), nor of the
other rungs (L0's shapes and the lookaround plans; L3 is the second
round's, below).

### The specification: an NFA's language (`src/lang.rs`)

A ghost module, compiled only by the verifier. Nothing in it is taken
from the code it specifies; the instructions are read as
`ARCHITECTURE.md` describes them.

- **A set** holds a code point if one of its intervals does (`in_set`).
- **An assertion** holds at a boundary between two neighbours (a code
  point or none on each side) as ECMA-262 §22.2.2.4 decides it, with the
  `m` flag resolved in the assertion (`assertion_holds`): `^` with no
  neighbour before, `$` with none after, their `m` forms also beside a
  LineTerminator, `\b` and `\B` by IsWordChar of the two sides (the 63
  ASCII word characters; under `i`, U+017F and U+212A too).
- **A step** (`Nfa::step`) goes from an instruction at a boundary of the
  text to an instruction at a boundary: a `Set` over the code point after
  the boundary (before it, for an NFA read right to left) if its set
  holds it; a `Split` to either target in place; an `Assert` in place if
  the assertion holds there; a `Look` in place if the lookaround's row
  holds there (the rows are a parameter, `looks`, a truth value for each
  lookaround and boundary, as `look.rs` computes them).
- **A run** (`Nfa::run`) is a sequence of such steps; the NFA **accepts**
  the text between boundaries i and j (`Nfa::accepts`) if a run leads
  from the start instruction at i to `Match` at j; it **matches**
  (`Nfa::matches`) if it accepts between some i and j, read left to
  right: the unanchored search `is_match` answers.

The specification is stated for every mode the automata have (either
direction, lookarounds by their rows), so that the lookaround plans and
the pass DFAs can be proven against it later. It is also what the next
round needs on the NFA's side: "the NFA against the IR" is a statement
about `Nfa::accepts` for the NFA `Nfa::build` makes of a node, by
induction on the IR, and the runs compose as the IR's nodes do (a
concatenation's run is two runs, a loop's is its body's runs in a row).
The alternative, a specification by sets of live threads, is what a
simulation computes, not what a pattern means; it is derived from the
runs here (`Nfa::threads`, `lemma_threads_match`) rather than taken as
the definition.

What the proof needs of an NFA is `Nfa::wf`, which the validator
`Nfa::check` establishes (proven): every target and the start is an
instruction, every set lies within `ranges` and is `ordered` (each
interval low end first and at most U+10FFFF, each ending at least two
before the next begins), every lookaround read is numbered below
`looks`, and `Match` is the last instruction only. The sets' order is
stated by index as well as by instruction (`Nfa::set_ordered`): an
instruction is named by a `Pc`, 32 bits, and the DFA's construction
gathers the sets of every element of the vector.

### The chain

Every link is proven; nothing in the chain is assumed, and no function of
es-regex in it is taken by a contract. What each rests on in `core` and
`alloc` is in "What it trusts".

| Link | Statement | Where | Status |
|---|---|---|---|
| 0. The validator | `Nfa::check` returns true only of an NFA that has `Nfa::wf` | `nfa.rs` | proven |
| 1. Membership | `set_contains` is `in_set` for `ordered` intervals | `nfa.rs` | proven, on `binary_search_by` as documented |
| 2. The lookup | `Alphabet::class` is `Alphabet::spec_class` where the starts are in order | `dfa.rs` | proven, on `partition_point` and `u32::from(char)` as documented |
| 3. The alphabet | the classes model the NFA's sets and the kinds the assertions read (`Classes::models`) | `Refiner::refine`, `refine_all`, `finish` | proven |
| 4. The closures | `Closer::splits` and `Closer::boundary` compute `Nfa::closure`; `anchored` says yes only of an NFA anchored at the start | `dfa.rs` | proven, on `fill` as documented |
| 5. The subsets | the tables `subsets` returns are the subset construction's (`Abs::tables`) | `subsets`, `Budget::intern`, `construct` | proven, on `dedup` as documented and the order of the maps' keys |
| 6. The simulation | tables that are the subset construction's, over an alphabet that models the sets, decide the NFA's search on every string (`lemma_tables_decide`) | `lang.rs`, `dfa/sim.rs`, ghost only | proven |
| 7. The minimisation | the minimised tables compute, on every string of symbols, the verdict of the tables given (`minimised`) | `Partition`, `minimise_table` | proven, on `Entry::or_insert` as documented and the order of its map's keys |
| 8. The DFA | `Dfa::with_mode` composes 3 to 7 for a search: `d.recognises(nfa)` | `dfa.rs` | proven |
| 9. The loop | `Dfa::run` returns `Dfa::spec_run`, the table's verdict on the string's classes | `dfa.rs` | proven |
| 10. The plan | `Plan::new`, `Regex::build` and `Regex::is_match` carry 8 and 9 to the claim | `lib.rs` | proven |

**What a table computes** (`table_run`) is the loop of `Dfa::run`
written as a function of the table: from the start state, the dead state
answers false and the accepting state true at once; else one entry is
read for each code point's class, and at the end the state's
end-of-input verdict. `Dfa::spec_run` is `table_run` on the DFA's own
tables and the classes of the string's code points (`Alphabet::spec_class`,
the lookup `Alphabet::class` reads: a table below U+0080, above it the
class of the last start at most the code point).

**The subset construction as a specification** (`Abs`, `Abs::tables`):
a state is a kind (what the assertions need of the code point before the
boundary) and a set of instructions, closed over splits, the splits left
out. Its entry for a class is the accepting state if the closure of its
instructions at the boundary (through the assertions that hold between
the kind kept and the class's kind) holds `Match`; else the state of the
instructions its `Set`s that hold the class step to, with the start
instruction (unless the NFA is anchored at the input's start), closed
over splits: the accepting state if they hold `Match`, the dead state if
none is left. Its end-of-input verdict is whether the closure at the
input's end holds `Match`. Link 5 says the code's tables are these for
some assignment of kinds and sets to its states; link 6 is then a
theorem about NFAs and tables alone, with no code in it.

**The assertions** are decided in the DFA by kinds of neighbours, not by
code points. `lemma_kinds` is the bridge: for an assertion the
construction's needs cover, `holds` on the two kinds as the needs project
them is `assertion_holds` on the two neighbours, whenever each class's
kind is one its code points may have (`kind_ok`, part of link 3).

**The alphabet** (link 3). The refiner holds a partition of the code
points into pieces, each with a class (`parted`). `Refiner::refine` is
proven to keep a partition, to make each new class a part of an old one
(`refines`), and to make its set a union of classes over the scalar
values (`uniform`: two scalar values of one class are both in the set or
both out of it; a piece of surrogates only holds no `char` and is passed
over). Its five loops each keep a predicate of their own (the set's
bounds, the merge of the bounds with the old cuts, which classes have a
piece inside and one outside, the new ids, the pieces joined).
`refine_all` refines by every set of the NFA and by the fixed sets the
assertions read, each earlier set staying uniform; `finish` is proven to
make lookup tables that give the refiner's class of every `char`, and a
bitmap bit and a kind for each class read from one scalar value of the
class, which uniformity makes true of all of them. The three fixed sets
(`set::WORD`, `WORD_IGNORE_CASE`, `LINE_TERMINATOR`) are read by the
verifier and each proven equal to its specification, from which the
kinds' meaning (`is_word`, `is_extra_word`, `is_line_terminator`)
follows.

**The closures** (link 4). The set visited in a closure is the set of
instructions stamped in its epoch; `Closer::wf` keeps every stamp at
most the epoch, so that a new epoch starts with none visited. The
worklist's invariant (`closing`) says: every seed is visited, everything
visited is in the specification's closure, and every visited instruction
already expanded has its successors visited; with the stack empty the
visited set holds the seeds and is closed under a step, so it holds the
closure (`Nfa::lemma_closure_least`). A search's early answer at the
first `Match` it pops needs only that the instruction is in the closure.
`anchored` is proven by the same law: the instructions it marks hold the
start and are closed under a step at any boundary where `^` does not
hold, and none is a `Set` or `Match`.

**The subsets** (link 5). With the kind and the instructions of each
state found as the witness, the loop over the states keeps "the rows
before this state are the specification's" (`tabled`), the maps of
states and of moves keep "every key maps to the state of its kind and
instructions" (`ids_ok`, `cache_ok`, stated of the keys' elements), and
`Budget::intern` is proven to give the specification's target of a kind
and a set of instructions (`interned`). `construct` is proven to gather
each `Set` instruction's set, what the assertions need and, for an NFA
with no lookaround, none.

**The simulation** (link 6). The specification's threads at a boundary
(`Nfa::threads`: the closure, at that boundary, of the instructions the
sets step to and of the start where the search may begin) hold `Match`
at some boundary exactly when the NFA matches
(`lemma_threads_match`; for an anchored NFA with the start seeded at the
first boundary only, `lemma_threads_match_anchored`). Along the text,
the table's state after k code points is the specification's state of
the kind kept and of the threads' seeds closed over splits
(`lemma_sim_run`); a state's kept instructions carry the closure
(`lemma_closure_of_kept`), and boundaries that agree on the assertions
the NFA reads give one closure (`lemma_closure_agree`). The closure
lemmas follow from three laws (a seed is in the closure, the closure is
closed under a step, and it is the least such set), with no reasoning
about paths.

**The minimisation** (link 7). The refinable partition has a
specification (`Part`): `mark` and `split` are proven against it (after
a split, two elements share a set exactly when they did and their marks
agree). The first partition is proven to put states of different
end-of-input verdicts apart, for any order the sort leaves equal keys
in; the counting sort is proven to list, for each state, exactly the
transitions into it. The refinement's loop keeps two ghost partitions
(`blocks_refining`): one of the states, coarser than the blocks, in one
class of which every cord's targets lie; one of the transitions, coarser
than the cords, by which two states of a block agree on every symbol;
each class holds at most one set already used as a splitter. A cord used
as a splitter cuts its class of transitions in two, a block its class of
states, and when both loops end each class is one set: the blocks are a
congruence of the table (`lemma_blocks_refined`). A congruence's
quotient, numbered by first states with the dead and accepting states
first, computes the verdict of the table it was made from on every
string of symbols (`lemma_quotient_run`). That the result is minimal is
not claimed.

**The scope of the round.** The claim is of the DFA `Dfa::new` builds
for the plan: a forward search, not a pass, of an NFA with no
lookaround. The contracts of links 4, 5 and 7 are conditional on that
mode (`bits == 0`, no pass, not reversed, not anchored by its mode), and
nothing new is claimed of the DFAs of the lookaround plans (the passes,
the reversed DFAs, the DFAs that read lookaround bits), which stay as
P1 to P3b left them.

## What is proven (P4, second round): L3 against its NFA

The second round takes the other rung that runs the NFA:

> Where `Regex::is_match` answers with L3 (the NFA simulation: a pattern
> without lookarounds whose DFA was not built), its answer on every
> string is whether the pattern's NFA matches somewhere in that string.

In the code: `Regex::is_match` ensures
`self.on_l3() ==> r == self.nfa_matches(haystack@)`, beside the first
round's `self.on_dfa() ==> r == self.nfa_matches(haystack@)`, with the
same `nfa_matches`, `Nfa::matches` of the pattern's NFA. The two
automaton rungs so have one proven meaning: for a pattern without
lookarounds that is not an L0 shape, `is_match` is `Nfa::matches`
whichever rung answers. The specification is the first round's,
unchanged (`Nfa::accepts`, `Nfa::matches`, `Nfa::threads`); `lang.rs`
gains theorems, and the threads of a pass (`Nfa::pass_threads`), which
are derived from the runs as the search's threads are and appear in no
claim: a pass's claim is stated by `Nfa::accepts`.

The round proves L3 whole, more than the claim uses, because the
lookaround plans call the same functions:
- the search **with rows**: `pikevm::run_rows`, for any reader of the
  lookarounds' rows, answers `Nfa::matches` with the lookarounds holding
  as the rows say (the main pass of a lookaround plan on L3);
- the search **anchored at the input's start**:
  `pikevm::run_anchored_rows` answers whether the NFA accepts the string
  from its start to some boundary (`prefix_match`; the shortcut of a
  lookahead consulted only at boundary 0, on L3);
- **a pass**, in either direction: `pikevm::pass` sets the bit of every
  boundary at which the NFA, read in the pass's direction, accepts the
  string from some boundary to that one (`pass_row`: for a lookbehind's
  body, some `s[i..j]` that ends there; for a lookahead's, built
  reversed and read right to left, some `s[j..i]` that starts there),
  or, for a negative lookaround, at which it does not. It sets bits and
  clears none: a bit is set afterwards exactly if it was set before or
  `pass_row` holds at its boundary, so a row given clear becomes
  `pass_row` of the body's NFA with the rows it reads, whatever those
  rows are, and the bits past the string's boundaries are as they were.
  The claim is for a caller that gives the string's length and a row
  with a bit for every boundary (`pass_asks`);
- **the rows' reader**: `look::Table::holds` reads the bit its
  specification names (`Rows::looks`).

Nothing is claimed yet of a lookaround plan's answer: that needs the
driver that fills the rows (`look.rs`), the shortcut's analysis and the
DFAs of the passes ("What it does not prove").

### The chain (L3)

Every link is proven. Links 0 and 1 are the first round's (the
validator; membership in a set).

| Link | Statement | Where | Status |
|---|---|---|---|
| a. The set | `SparseSet::contains` and `insert` against the list of instructions held (`list`), for a set that has its invariant (`sound`) | `pikevm.rs` | proven |
| b. The assertions | `Boundary::holds` is `assertion_holds` of the two neighbours; `is_word`, `is_word_ignore_case` and `is_line_terminator` are the specification's | `pikevm.rs` | proven |
| c. The rows | `Rows::holds` reads `Rows::looks`, a ghost function of the trait: `NoRows`, none; `look::Table`, bit `at % 64` of word `index · per_row + at / 64` | `pikevm.rs`, `look.rs` | proven |
| d. The closure | `add_closure` adds to a set that holds `Nfa::closure` of some seeds the closure of those and one more instruction, and says whether it met `Match` | `pikevm.rs` | proven |
| e. The search | `search` answers whether the specification's threads hold `Match` at some boundary (`threads_match`) | `pikevm.rs` | proven, on `u32::from(char)` as documented |
| f. The threads | they hold `Match` at some boundary exactly when the NFA matches (`lemma_threads_match`, the first round's), or, started at the first boundary only, when it accepts from the text's start (`lemma_threads_match_prefix`) | `lang.rs`, ghost only | proven |
| g. The runs | `run_rows`, `run`, `pikevm::is_match` and `run_anchored_rows` carry e and f to `Nfa::matches` and `prefix_match` | `pikevm.rs` | proven |
| h. The entry | `Regex::wf` asks `Nfa::wf` where the plan is L3, `Regex::build` establishes it, `Regex::is_match` carries g to the claim | `lib.rs` | proven |
| i. A pass's threads | the threads of a pass that has read k code points, in either direction (`Nfa::pass_threads`), hold `Match` exactly when the NFA, read in that direction, accepts from some boundary to the pass's (`lemma_pass_threads`) | `lang.rs`, ghost only | proven |
| j. The row | `set_bit` sets one bit and keeps the others (`row_bit`); `read` gives the next code point in the pass's order | `pikevm.rs` | proven |
| k. A pass | `pass_over` writes, at every boundary, whether the pass's threads hold `Match` (`rows_written`); `pass` carries i to `pass_row` | `pikevm.rs` | proven, on `u32::from(char)` as documented |

**The contracts are conditional.** P1 and P2 prove the functions of
`pikevm.rs` for any NFA, validated or not, and their contracts stay so:
no function gains a precondition. Each new fact that needs a validated
NFA, a set with its invariant or a caller's arguments is a
postcondition under that hypothesis (`nfa.wf() ==> ...`,
`old(self).sound() ==> ...`, `pass_asks(..) ==> ...`), so that a caller
that has not the hypothesis loses nothing it had; the facts that need
none are stated outright (`Boundary::holds` and the tests of a code
point, `Rows::holds`, which every reader of rows now has to prove of
its own `looks`, `set_bit`, `read`, a new set's invariant). The one
precondition that asks more is `Regex::wf`, which `is_match` requires
and `Regex::build` ensures: it gains `Nfa::wf` where the plan is L3, as
it gained the DFA's agreement at the first round.

**The sparse set** (link a). The set is two vectors, `dense` (the
instructions held, in the order they entered, in its first `len` slots)
and `sparse` (for each instruction, a slot of `dense`). Its invariant
(`sound`) says each held instruction's `sparse` entry points at its
slot; nothing is said of the other entries, which are stale, and
`contains` is proven to tell them apart (a stale entry points at a slot
that holds another instruction, or past `len`). `insert` is proven to
add an instruction that is missing: that the set has room for it is a
pigeonhole argument (the instructions held are distinct and below the
capacity, and the new one is none of them), which P1 did not need,
since there a full set simply refused.

**The closure** (link d). The worklist's invariant is the DFA's
closures' (`dfa::closing`, the first round's): the instructions seen are
the set's, everything seen is in the specification's closure, and what
is seen and already expanded has its successors seen. A set that
already holds a closure is such a state with nothing left to expand, so
a search can add the closure of one more instruction to it, which is
how L3 builds a boundary's threads: one closure for each thread that
steps over the code point, and one for the start instruction. With the
stack empty the set holds the closure of all the seeds
(`Nfa::lemma_closure_least`). A closure that stops at the first `Match`
it pops answers true of a `Match` that is in the closure, and leaves the
set unfinished, which its contract says; one that goes on (a pass's)
says whether it met one.

**The search** (link e). At the head of its loop, at boundary k, the
set holds the closure there of the instructions that arrived (where the
threads of boundary k - 1 step to over the code point between), without
`Match`, and no earlier boundary's threads held `Match`. The closure of
the start instruction, taken at every boundary by the unanchored search
and at the first by the anchored one, makes the set the specification's
threads at k (`Nfa::threads`, whose seeds are those two kinds). The step
examines the threads in the order they entered and adds the closure, at
boundary k + 1, of each target whose set holds the code point; after m
threads the next set holds the closure of what the first m step to. An
answer of true is a `Match` in some boundary's threads; false at the
input's end, or for the anchored search once no thread is left
(`lemma_threads_none`: no thread starts later), means no boundary's
threads held one.

**The passes** (links i to k). A pass is a search that never stops:
a thread starts at every boundary, and at each the pass writes whether a
closure there reached `Match`. Its threads are specified for either
direction (`Nfa::pass_threads`: after k code points the pass is at
boundary k, or, reading right to left, at boundary n - k), and proven,
as the search's are, to be exactly the instructions that end a run from
the start instruction at some boundary (`lemma_pass_sound`,
`lemma_run_in_pass`). A run's positions go down where the NFA is
compiled reversed, so the k-th boundary and code point a pass reads are
translated into the text's own indices (`pass_at`, `pass_read`) and one
induction serves both directions; no mirrored text is introduced. The
proof of `pass_over` is likewise one for both directions: the boundary
it builds from the code point read last and the one read ahead is the
text's boundary, whichever way it reads, so the assertions and the rows
are read where the specification reads them. A pass's claim asks what
its caller provides and the function cannot check (`pass_asks`): the
NFA of a validated pattern, `n` the string's length when it reads right
to left (the boundaries are counted down from it), and a row with a bit
for every boundary. Bits past the string's boundaries are kept as they
were.

**The scope of the round.** L3: every answer `pikevm.rs` gives. The
claim at `Regex::is_match` is of the plan `Plan::Nfa` only. For a
lookaround plan the pieces proven here are the main pass and the
passes where they run on L3, and the reader of the rows; nothing yet
says that the rows the driver hands them are the lookarounds' truth, so
nothing is claimed of that plan's answer.

## What it does not prove

- **Facts construction keeps that the proof does not state:** that every
  set node's intervals lie within `ranges` (lowering's memo tables give no
  facts: vstd specifies `BTreeMap::get` only for key types whose order it
  knows to obey the laws, and a derived `Ord` is not one); that the IR is
  one tree; that the capturing groups' indices are within `group_count`
  and the named backreferences' runs within the names (`Ast::wf` does not
  state them); that a lookaround body's entry of `Ir::sizes` is at most
  the pattern's E; that the bytes of all of a pattern's DFAs are within
  `max_dfa_bytes` (each DFA's are, and the shared budget only shrinks, but
  their sum is not stated); `max_backref_values`, which only the class
  check enforces; and `max_set_ranges` over the product's output (it is
  checked at each set node the product builds, from a count that starts
  at the input's `set_work`, which `Ir::wf` does not bound).
  The class check's proof needs none of these facts: every slot, group
  and name it reads is looked up guarded, a slot out of range read as
  empty.
- **Construction's language** (P4's kind of claim), but for its last
  stage: that each stage keeps the pattern's meaning, the set operations
  their sets', lowering and the product the pattern's, the NFA the IR's.
  Nor that the class check refuses exactly the patterns outside the
  class, or that its counts bound the values the product builds. P3b
  proves shapes, sizes and termination only; P4's first round proves that
  the DFA of a search keeps its NFA's language, and no more (the second
  round is of a matcher, not of construction).
- **The other answers against the NFA:** `is_match`'s answer where the
  plan is neither the DFA nor L3: L0's shapes, and the lookaround plans.
  Of a lookaround plan the second round proves the parts that run on L3
  (the main pass, the passes, the shortcut's anchored search, each for
  whatever rows it is given, and the rows' reader); not proven are the
  driver in `look.rs` (that the NFAs it runs passed the validator, the
  hypothesis of every claim above: `Nfa::body` ensures the shape of a
  body's NFA and not `Nfa::wf`, though the function it builds with
  proves it, and `Regex::wf` asks `Nfa::wf` of no NFA of a lookaround
  plan; that each pass is given the rows of the lookarounds inside it,
  a clear row of its own with a bit for every boundary, and the
  string's length; that the passes run innermost first), the
  shortcut's analysis (`only_at_start`: that a row with
  only its first bit computed decides nothing else), and the DFAs of the
  passes and of a main pass that reads lookaround bits, which run right
  to left, write a bit at every boundary or read the rows' bits in their
  symbols (the contracts of the first round's links 4, 5 and 7 are
  stated for a forward search that reads none). Nor that the DFA is
  minimal, or that construction does not refuse an NFA it could have
  built: the claim is of the DFA that was built.
- **That the specification is the intended one:** `Nfa::matches` is the
  top of the chain so far. It is read against `ARCHITECTURE.md`'s account
  of the instructions and ECMA-262's of the assertions; until the next
  rounds prove the NFA against the IR and the IR against ECMA-262,
  nothing machine-checked says it is the pattern's meaning.
- **Code outside the proof in construction's files**, called only from
  code it does not cover: `codec::intervals` and `codec::contains` (the
  tests and the table generator), and the callers of `Dfa::states` (the
  `Debug` output, the census, the fuzzing code, the tests).
- **The parser's verdicts** (P4's kind of claim): that it accepts exactly
  ECMA-262's `u`-mode grammar with its early errors, and that an error's
  span lies within the pattern on character boundaries. test262's syntax
  tests, the unit tests and the fuzz target `parse` are the evidence.
- **The bound of a whole call:** that `is_match` takes at most
  4·(k + 1)·(E + 1)·(n + 1) steps, k + 1 rungs of at most one bound each.
  Each rung's bound is proven (P2); their sum is by reading: the driver
  runs each lookaround's pass once and the main pass once, and the counters
  cannot be carried through its closures. Construction proves each NFA
  within twice its E, the pattern's E (a product's E' too) within
  `max_expanded_size`, and lowering's k within `max_lookarounds` (P3b);
  that a body's E is at most the pattern's is not stated (above).
- **The counter's placement:** that the ghost counter is incremented
  beside every `count.step()` is read from the code (a rule for every
  later change: `PLAN.md`, Decisions); the fuzz target counts the steps
  themselves.
- **Functional correctness** (P4, of which two stages are proven, the
  DFA and L3 against the NFA): that
  the verdict is ECMA-262's. The tests, the reference matcher, the
  differential suite against V8 and fuzzing are the evidence there
  (`PLAN.md`, "Testing").
- **Code built only for the tests or the fuzz crate** (`cfg(test)`,
  `es_regex_fuzzing`, `es_regex_reference`): the reference matcher, the
  oracles' runs on L3, the step counter `Steps`.

## What it trusts

- **Verus and Z3** (the release below), and **vstd's specifications** of
  `core` and `alloc` that the proof calls: `Vec`, slices and their
  iterators, `Option`, `Result`, ranges, `mem::swap`, integer conversions,
  `str::chars` and its iterator (`next`, and `next_back` through
  `DoubleEndedIterator`); and for the parser, its model of a `str` as the
  UTF-8 encoding of its code points (`str::as_bytes`, `str::len`,
  `char::len_utf8`, the `SliceIndex` specifications for `str`),
  `String`, `Vec`'s `IntoIter`, `Iterator`'s `any`, `map` and `collect`,
  and the traits `PartialEq`, `Ord` and `Clone`; and for construction
  (P3b), `BTreeMap` and `BTreeSet` (whose lookups and insertions it
  specifies only for key types whose order it knows to obey the laws), and
  more of `Vec` (`insert`, `append`, `split_off`, `resize`,
  `extend_from_slice`, `vec![x; n]`). For the class check,
  `BTreeMap::iter` and `clear`, `Iterator::all` and `any` on a slice's
  iterator, `<[T]>::first`, `Option::ok_or_else` and
  `Option::unwrap_or_default`.
- **`src/trusted.rs`**: what this vstd does not specify, each item saying
  no more than the function's documentation, most of them only that it
  returns:
  - `axiom_str_len`: a `&str` holds at most `isize::MAX` code points (no
    allocation exceeds `isize::MAX` bytes; a code point takes at least one
    byte). The counters of code points and boundaries rest on it, and,
    from P4's second round, that L3's search and passes number the
    boundaries as the specification does.
  - `axiom_str_bytes` (P3): a `&str` holds at most `isize::MAX` bytes, the
    same fact in bytes (it implies the one above). The parser's byte
    offsets rest on it.
  - The two searches of a slice, `<[T]>::binary_search_by` and
    `<[T]>::partition_point`: they return without a panic, for a
    comparator or predicate that does; from P3b, `partition_point`'s
    result is at most the slice's length, where the product inserts at
    it; and from P4 each gives the result its documentation states, of a
    slice it is documented for. `binary_search_by`, of a slice sorted as
    the comparator orders it (`searched_at`: the elements the comparator
    can only call `Less`, then those it can only call `Equal`, then those
    it can only call `Greater`): `Ok` of an index among the `Equal` ones,
    or, if there is none, `Err` of the index where they would be.
    `partition_point`, of a slice its predicate partitions
    (`partitioned_at`): the index of the first element of the second
    part. Nothing is said of a slice not so ordered, whose result the
    documentation leaves unspecified. Membership in a set (`set_contains`)
    and the alphabet's lookup (`Alphabet::class`) rest on them.
  - `axiom_char_code` (P4): `u32::from` of a `char` is its code point, as
    the conversion's documentation says; vstd gives the conversion no
    meaning. The alphabet's lookup rests on it, and, from P4's second
    round, L3's step over a code point (`pikevm::search`, `pass_over`).
  - Return without a panic, nothing proven of the result: `Chars::count`,
    `str::contains`, `str::starts_with`, `str::ends_with`,
    `str::char_indices`, `Rev::nth`, `Layout::array`, `Layout::new`; and
    for the parser (P3) `<[T]>::sort_by` (for a comparator that does),
    `<[T]>::contains`, `str::trim_start_matches`, `str::bytes`,
    `core::str::from_utf8`, `char::from_u32`, `char::is_ascii_alphabetic`,
    `char::is_ascii_digit`, `char::is_ascii_alphanumeric`, `u8::is_ascii`,
    `u8::is_ascii_alphabetic`, and `Option::get_or_insert_with` (calling
    its function only for `None`).
  - With their documented results: `Option::is_none_or`,
    `Option::is_some_and`, `Option<&T>::copied`, `Result::unwrap_or`,
    `Result::or_else`, `Result::is_ok_and`; `Vec::try_reserve_exact` leaves the contents as
    they were; `handle_alloc_error` does not return; `str::find`'s index
    and `String::len` are at most `isize::MAX`. For the parser (P3):
    `str::get`, what the index's `SliceIndex::get` gives, as vstd
    specifies `<[T]>::get` (for a range of bytes, the slice exactly when
    its ends lie within the string on character boundaries, holding those
    bytes; P1 and P2 took it only to return); `char::to_digit`, for a
    radix of 2 to 36, a digit below the radix; `u8::is_ascii_digit`,
    whether the byte is `0` to `9`; `Option::filter`, `Option::map_or`,
    `bool::then_some`, `Ordering::then`, `Ordering::then_with`, and
    `mem::take` (the value, its place left with the default).
  - Declarations without specification: the types `Layout`, `LayoutError`
    and `CharIndices`, and the traits `Pattern`, `Searcher` and
    `ReverseSearcher` (named by the `str` functions' bounds); for the
    parser, the types `Utf8Error` and `Bytes`.
  - For construction (P3b), in a section for what several of its modules
    call and one per module, so that a module's proof is read with what it
    trusts:
    - Exact, as documented: `<[T]>::split_last` (the last element and
      the ones before it, or `None` for an empty slice), `mem::replace`
      (the new value stored, the old one returned), `Option::transpose`,
      `u32::from(bool)`, and `CodePointSet`'s derived `Clone`, which gives
      the same intervals: it clones its one field, a vector of pairs of
      `u32`, and this Verus gives a derived `Clone` no specification unless
      it is a copy, nor vstd one to a tuple's. And `axiom_pair_cloned`,
      from the class check's round: a pair's clone is the pair of its
      elements' clones, as `core`'s `impl Clone for (A, B)` makes it (this
      Verus refuses a specification of a tuple's `Clone`, a built-in
      impl); lowering's intervals, appended by `extend_from_slice`, which
      clones each, rest on it.
    - What they keep: `<[T]>::sort_unstable` keeps the length and the
      elements, as a multiset (a permutation), and so, from the class
      check's round, does `<[T]>::sort_by_key`, calling its key function
      on the slice's elements only (for one that returns on them; it was
      taken to keep the length, for one that returns on every value);
      `Vec::retain` leaves the vector no longer than it was, and so does
      `Vec::dedup`, which from P4 also keeps the elements: every element
      left was held, and, for a type whose `==` obeys the laws, every
      element held equals one left (its documentation: it "removes
      consecutive repeated elements"; the subset construction's kinds
      and moves rest on it); `<[T]>::to_vec` gives the slice's length,
      each element a clone; `Vec::shrink_to_fit` keeps the contents;
      `<[T]>::fill` keeps the length and, from P4, makes every element a
      clone of the value (its documentation: it "fills `self` with
      elements by cloning `value`"; that a closure starts with no
      instruction visited when the epoch wraps rests on it).
    - The entry API of `BTreeMap`: `BTreeMap::entry` gives the entry of its
      key, with the map as it was and the map as it will be when the
      entry's borrow ends (three uninterpreted functions of the entry,
      `entry_key`, `entry_map`, `entry_final`); `Entry` is transparent, so
      that its two variants can be matched, `VacantEntry` and
      `OccupiedEntry` opaque; `Entry::or_default` gives the key's value,
      the default inserted first if it had none, the map otherwise as it
      was, which it says, as vstd's `BTreeMap::insert` does, only of a key
      type whose order obeys the laws; from P4 `Entry::or_insert` says
      the same with the value given in place of the default (its
      documentation: it "ensures a value is in the entry by inserting the
      default if empty, and returns a mutable reference to the value";
      the minimisation's numbering of the states' verdicts rests on it;
      it only returned before); `VacantEntry::insert` returns.
    - Return without a panic, nothing proven of the result: `Map::fold`,
      and `fold`, `find_map` and `position` of a slice's iterator (for a
      function or predicate callable on every element),
      `<[T]>::binary_search` and `<[T]>::binary_search_by_key` (on `u32`
      keys), `Vec::capacity`, and `usize::div_ceil` for a divisor other
      than 0 (it panics on 0), and `mem::drop` (its body is empty); the
      type of a map's owning iterator, opaque.
    - Bounds on lengths, each from `core`'s rule that no allocation and no
      slice spans more than `isize::MAX` bytes (the `Layout` rules;
      `slice::from_raw_parts`'s safety contract, which every slice meets),
      which vstd's sequences do not carry, as `axiom_str_len`:
      `axiom_vec_len` and `axiom_slice_len`, at most `isize::MAX` values
      of a type of at least one byte, a marker trait (`AtLeastOneByte`)
      implemented only for types that plainly are (`u32`, `usize`, a
      vector, a pair whose first element is one, the product's `Atom`);
      `axiom_intervals_len` and `axiom_interval_vec_len`, a slice or a
      vector of intervals `(u32, u32)` at most `isize::MAX / 8` of them;
      `axiom_u32s_len`, a slice of `u32` at most `isize::MAX / 4`; and
      `axiom_insts_len`, an NFA's instructions at most `isize::MAX`. The
      sums of two lengths, and the charges of one more than a length, rest
      on them.
    - Orders of keys, for maps searched by a borrowed key, which vstd
      states only for a key searched by its own type:
      `axiom_vec_slice_ordering_matches`, a `Vec<T>` is ordered as the
      slice it borrows as (as `Borrow` requires of the two), and
      `axiom_slice_key_ordering`, a key `&[T]` is ordered as the `[T]` it
      points to (`core`'s `impl Ord for &A` compares the referents).
    - Orders that obey the laws (P4), for maps whose lookups vstd
      specifies only of such keys, and states for the integers and their
      tuples, not for a vector or a slice: `axiom_vec_u32_ord` and
      `axiom_vec_u64_ord`, the order of a `Vec<u32>` and of a `Vec<u64>`
      (`Ord for Vec<T>` "implements ordering of vectors,
      lexicographically"), and `axiom_intervals_ord`, the order of a key
      `&[(u32, u32)]` (`Ord for [T]`, lexicographic, through `Ord for
      &A`). With the laws, two keys that compare equal are one key of
      the model: a vector is taken to be its elements, which vstd does
      not state of a `Vec`; what the proofs conclude of two keys is
      stated of their elements. The subset construction's maps of states
      and of moves, the gathering of the distinct sets and the
      minimisation's numbering rest on them. And
      `axiom_slice_key_lookup` (P4): a lookup by a slice in a map keyed
      by `&[(u32, u32)]` finds the key that is that slice, which vstd
      states only for a key looked up by its own type; the gathering of
      the distinct sets rests on it.
- **vstd's `Iterator::any`** on `str::bytes`'s iterator (the property
  escape's name test), for which vstd has no model of the items: taken to
  return, as vstd's specification of `any` says of every iterator.
- **In place, taken by its contract:** `literal::any_line`, the gap
  shape's `s.split(is_line_terminator).any(f)` out of line, TRUSTED to
  return, calling `f` on parts of `s` (Verus cannot specify `str::split`:
  `Pattern`'s searcher is a generic associated type, which this release
  does not handle). For the parser (P3), each TRUSTED to return, nothing
  proven of its result:
  - `unicode::lookup` and `unicode::lookup_lone`, a property name's or
    value's lookup: a search of Table 64's six names and binary searches
    of the generated name tables (`unicode/tables.rs`), statics that this
    Verus does not bring into a proof, short of annotating the generated
    file, which only `tools/ucd-gen` writes.

  (`unicode::id_sets`, ID_Start and ID_Continue decoded for a group name
  outside ASCII, taken by its contract at P3, is proven from P3b; and
  `backref::classify`, the backreference class check, with `languages`
  and `Ir::groups`, which P3b took by contract, is proven from the class
  check's round.) For construction (P3b):
  - `backref::into_entries` and `backref::next_entry`, the two calls of a
    `for` loop over a map by value (`BTreeMap::into_iter` and the
    iterator's `next`): the iterator is of the map's entries, an entry it
    yields is a key of the map with its value (said, as vstd says of
    `BTreeMap::iter`, of a key type whose order obeys the laws), and it
    ends, its entries left decreasing at every entry. No more than
    `into_iter`'s documentation, and a map's finiteness.
  - The readers of the generated tables (`unicode/mod.rs`: `gc_leaves`,
    `gc_groups`, `scripts`, `scx_listed`, `scx_added`, `binary`,
    `fold_inverse`, `fold_tables`, `id_tables`), each TRUSTED to return a
    table, or the two indices of ID_Start and ID_Continue, and claiming
    nothing of what it holds: this Verus does not bring the generated
    statics into a proof (`cannot find constant`), nor the two index
    constants (declared outside `verus!`), and `tables.rs` is written only
    by `tools/ucd-gen`. What is built from them is proven whatever the
    bytes: the decoder stops at a malformed table's first fault, and every
    set it builds has `CodePointSet::wf`.
  - Two of the fixed sets of `set.rs`, `DIGIT` and `SPACE`, constants
    whose values the proof does not see: it takes each as some slice of
    intervals and claims nothing of what it holds, and the code that
    reads them is proven for any slice (lowering and the analysis make
    sets of them by `from_ranges`, which normalises any intervals). The
    other three (`WORD`, `WORD_IGNORE_CASE`, `LINE_TERMINATOR`) are, from
    P4, read by the verifier: each is a constant with a postcondition,
    proven equal to its specification (`spec_word` and the two others),
    which the alphabet's kinds are proven from.
- **Not about behaviour:** the derived `Clone` of `Regex` and `Ir` is not
  verified (`external_derive`; this Verus does not support the `Clone` of
  their fields), that of `CodePointSet` is taken by its specification
  (above), and Verus's notice about derived `Clone` impls without a
  specification is turned off. `CodePointSet`'s derived `Default`, the empty
  set, is not checked against the type's invariant, which it meets (no
  intervals). `Ir` and `backref::Summary`, opaque to P1's
  proof, are visible to it from P3b.
- **The boundary**, read from the code until P3b, is proven:
  `Regex::is_match` requires `Regex::wf`, which a caller outside the proof
  cannot state, and `Regex::build`, which makes every `Regex` (through
  `Regex::new` and `Regex::with_options`, and a helper of the tests),
  ensures it. That a clone of a `Regex` has it too rests on the derived
  `Clone`, which copies every field: read, not proven (above).

## Controls

Every proof has controls: broken copies of `src/`, each changing one thing
the proof must see, each of which Verus must reject. `tools/verus.sh p1`
verifies `src/` and then P1's sixteen copies, `tools/verus.sh p2` P2's
nine, `tools/verus.sh p3` P3's eighteen, `tools/verus.sh p3b` P3b's
120 (97, and 23 from the class check's round), `tools/verus.sh p4` P4's
94 (54 from the first round, 40 from the second), and
`tools/verus.sh proof`, the gate of a merge, all 257 of them.
P4's are the series l, in the chain's order as the links were proven:
l01 to l14 the validator, membership, the lookup, the loop and the
composition; l15 to l21 the simulation; l22 to l29 the closures; l30 to
l39 the subsets and the sets' order by index; l40 to l47 the alphabet;
l48 to l54 the minimisation; then the second round's, L3: l55 to l57
the sparse set, l58 to l62 the assertions, l63 to l65 the rows, l66 to
l71 the closure, l72 to l77 the search, l78 to l81 the runs and the
entry, l82 to l93 the passes, l94 the rows again. P3b's are named by module:
e the parser's facts that lowering hands on to the class check (e19,
e20; the parser's letter), f lowering and the integration (`lib.rs`), g
the backreference product and its class check, h the NFA's construction,
i the DFA's construction and minimisation, j the analysis and the plan,
k the sets and the Unicode decoding.

| control | what is broken | caught by |
|---|---|---|
| c01 | L3: a closure pushes an instruction already in its set | termination (`decreases`), loop invariant |
| c02 | L3: the search steps to the next boundary without reading a code point | loop invariant |
| c03 | L3: the sparse set grows past its capacity | assertion |
| c04 | a pass on L3 reads no code point | loop invariant |
| c05 | a row's bit set with a shift that may reach 64 | shift overflow |
| c06 | the DFA validator without its bound on the lookaround bits | postcondition |
| c07 | the DFA validator with the classes unbounded | precondition |
| c08 | `Dfa::wf` without the stride's bound | precondition (`s · stride + symbol`) |
| c09 | a pass on L1 reads no code point | termination and loop invariant |
| c10 | a lookaround bit set past the symbol's six | loop invariant |
| c11 | L0: the code point counter counts two | loop invariant |
| c12 | L0: the gap's closure without its bound on `i` | overflow (`i + first.len()`) |
| c13 | L0: the ASCII bitmap read with a shift that may reach 128 | shift overflow |
| c14 | the passes: a row split past the buffer's end | precondition (`split_at_mut`) |
| c15 | the rows: a bit read with a shift that may reach 64 | shift overflow |
| c16 | `Regex::is_match` without the validator's postcondition | precondition |
| d01 | L3: a closure counts a popped instruction twice | loop invariant, postcondition |
| d02 | L3: the search examines a thread twice | loop invariant, precondition |
| d03 | a pass on L3 takes a boundary's step twice | loop invariant (before the loop), precondition |
| d04 | a pass on L3 examines a thread twice | loop invariant |
| d05 | L1: the search's end step taken twice | postcondition |
| d06 | L1 with rows: two table steps a code point | loop invariant |
| d07 | a pass on L1: the end step taken twice | postcondition |
| d08 | the NFA validator accepts 3·E instructions | the closure's postcondition |
| d09 | the bound without its + 1 on E | assertion (the bound's lemma) |
| e01 | the parser: `bump` moves one byte past the character | postcondition (`pos` within the pattern) |
| e02 | the main loop: `\|` ends an alternative without moving on | termination (`decreases`) |
| e03 | `hex4` checks four bytes and steps five | postcondition |
| e04 | `\u{...}` without its bound on the value | loop invariant (`v <= 0x10FFFF`, which keeps `v * 16 + d` from overflowing) |
| e05 | `\x` checks one hex digit and steps two bytes | postcondition |
| e06 | `{n,m}` without its closing brace checked | postcondition |
| e07 | the bound on E checked one node late | postcondition |
| e08 | a group counted twice, the count passing `pos` | postcondition (what keeps `group_count + 1` from overflowing) |
| e09 | a group's alternatives begin past the end of `alts` | overflow, postcondition |
| e10 | a concatenation's list one past its children | overflow, precondition (an index past the end) |
| e11 | the duplicate names' walk: a node pushes itself again | termination (`decreases`) |
| e12 | a named group's position one past `named` | loop invariant (an index past the end) |
| e13 | `has_group_name`: the scan does not move on | termination (`decreases`) |
| e14 | a class atom read without moving on | postcondition (progress) |
| e15 | a class's first item counted one late | loop invariant, underflow (its length) |
| e16 | `parse` without `axiom_str_bytes` | precondition |
| e17 | a low surrogate's range check widened | underflow |
| e18 | a digit's value taken without the digit test | underflow (`d - b'0'`) |
| e19 | the class check's facts from the parser: `{n,m}` with n > m not refused, a repetition's bounds out of order | postcondition |
| e20 | the tree handed on with the largest group count, so that one more need not fit a 32-bit `usize` | postcondition (`Ast::ordered`) |
| f01 | lowering's walk: a concatenation enters itself again for each child | loop invariant (at the end of the loop's body) |
| f02 | lowering's walk: a non-capturing group enters itself, not its body | postcondition |
| f03 | lowering's walk: a concatenation entered without its exit, so its children's results are never taken | loop invariant (before the loop) |
| f04 | a node's size not checked against the limit | overflow (the running bound plus it) |
| f05 | the running bound on E unchecked: the nodes pass `max_expanded_size` | postcondition |
| f06 | one lookaround more than `max_lookarounds` accepted | overflow, precondition |
| f07 | a set node's intervals not charged: the sets pass `max_set_ranges` | postcondition |
| f08 | a concatenation's list one past its children | precondition |
| f09 | a repetition `{0}` counts its body no times: the nodes pass the bound on E | assertion (the multiplier at least 1) |
| f10 | a backreference's group one past `ref_groups` | postcondition (`refs_within`) |
| f11 | the root taken as the first node, whose size need not bound the IR's | postcondition |
| f12 | `Ir::sizes`: a list's sizes summed without saturating | overflow |
| f13 | a class's `\d`, `\s`, `\w` bit shifted past the `u8` | shift overflow |
| f14 | a new set's intervals stored twice | postcondition (`within`), precondition |
| f15 | lowering's contract without `Ir::wf`, which the NFA's construction requires | precondition (in `Regex::build`) |
| f16 | `Plan::new`'s contract without its guarantee that it plans no lookarounds | postcondition (of `Regex::build`) |
| f17 | `Plan::new`'s contract without its DFA's `Dfa::wf` | postcondition (of `Regex::build`) |
| f18 | the class check's facts from lowering: a set from the memo of property sets taken without its type's invariant | assertion |
| f19 | a repetition's minimum one past what was written | precondition (`push`: its bounds in order) |
| f20 | the IR's group count one more than the tree's | loop invariant (before the loop) |
| f21 | `Ir::groups` gives a named reference the numbered list too | postcondition |
| f22 | `Ir::set` reads its slot one interval on | postcondition |
| g01 | the product: a charge without its check, the work past `max_backref_work` | postcondition |
| g02 | the product's size checked one node late | postcondition |
| g03 | a set's size with its bounds swapped | underflow (`lo - hi`) |
| g04 | a concatenation's list one past its children: a child not built before its parent | overflow, precondition |
| g05 | a context's new entry inserted one past its place | overflow, precondition (an index past the end) |
| g06 | a backreference's literal: a child that is not a node built | loop invariant (at the end of the loop's body) |
| g07 | the substitution: a step not charged | termination, loop invariant |
| g08 | the copy's walk: a node pushes itself again | termination (`decreases`) |
| g09 | the paths' walk: a child's list read one node on, so that a node may push itself | overflow, precondition |
| g10 | the odometer over a path's sets: a digit not reset when it passes its set | loop invariant |
| g11 | a shared prefix made without its charge: the prefixes, and their depths, no longer bounded by the work | postcondition |
| g12 | a prefix's chain: the walk stays on the prefix | termination (`decreases`) |
| g13 | the merge of one context: a round of lifting not charged | loop invariant |
| g14 | the spine's evaluation: an alternation's frame does not move on to its next child | termination (`decreases`, at a `continue`) |
| g15 | the output IR: a result that is not the node emitted, a child not before its parent | loop invariant, overflow |
| g16 | the output IR: a node's expanded size not checked, E' past the limits | loop invariant |
| g17 | the output IR: the nodes reached not counted against twice `max_backref_product` | loop invariant |
| g18 | the product's root: an alternation over a node the evaluation did not return | loop invariant |
| g19 | a set node built, its intervals counted but not checked against `max_set_ranges` | postcondition |
| g20 | the class check: a node made its own parent, so the walks up the tree need not end | loop invariant (at the end of the loop's body) |
| g21 | the depths' pass does not move on (and reads past the nodes) | termination (`decreases`), precondition |
| g22 | the first walk up steps while the depths are equal: past the root | termination (`decreases`), loop invariant |
| g23 | the joint walk up without its checks for the root: it indexes `NONE` | precondition |
| g24 | the sealed walk without its check for the root | termination (`decreases`), loop invariant |
| g25 | a group with no node given to a backreference to read | loop invariant (before the loop), precondition |
| g26 | the class check's charge without its check: the work handed on past `max_backref_work` | postcondition |
| g27 | the count of backreferences that read nothing: its subtraction turned round | underflow |
| g28 | a spine node set for every group without a reader | loop invariant |
| g29 | the backreferences, sorted, taken without the lemma that a permutation keeps them nodes | loop invariant (before the loop), precondition |
| g30 | the sort key reads the node after: past the nodes | precondition |
| g31 | `languages` without the work's check | loop invariant |
| g32 | a language pushed twice: not one per node | loop invariant |
| g33 | `languages` without `Ir::ordered` | assertion, precondition |
| g34 | a set's classes charged by resetting the work, which may shrink | loop invariant (before the loop) |
| h01 | the NFA: a group compiles itself again, where it compiled its body | postcondition |
| h02 | a concatenation's task does not move on to the child before | postcondition |
| h03 | a mandatory copy's task does not count down | postcondition |
| h04 | an optional copy's task does not count down | postcondition |
| h05 | the alternatives' loop pushes without moving on | assertion, loop invariant |
| h06 | the construction without `Ir::wf`: a child need not come before its parent | assertion |
| h07 | a loop's split patched by index, where it was read by `get_mut` | precondition (an index past the end) |
| h08 | an alternation's splits read one entry past the end | loop invariant (before the loop) |
| h09 | a child's offset added unchecked (it overflows a 32-bit `usize`) | overflow |
| h10 | the intervals' total added unchecked (it overflows a `u32`) | overflow |
| h11 | the renumbering forgets `Match`, at 0 | underflow |
| h12 | the NFA returned without its validator: no bound against E | postcondition |
| h13 | `match_last` without its precondition, on no instruction | underflow, precondition |
| i01 | minimisation: a split puts back a set it took off the touched list | termination (`decreases`, at a `continue`), loop invariant |
| i02 | minimisation: a split numbers its sets past the length of `first` | loop invariant, assertion |
| i03 | minimisation: `Partition::wf` without its bound on the elements, so `m + 1` may overflow | overflow |
| i04 | minimisation: the refinement does not move on to the next cord | termination (`decreases`), precondition |
| i05 | minimisation: a block's end-of-input verdicts copied twice | loop invariant, assertion |
| i06 | minimisation: a representative for every state whose block has an id, not one per block | precondition |
| i07 | closures: a visit pushes an instruction already stamped | postcondition |
| i08 | closures: an instruction recorded twice | loop invariant |
| i09 | the anchoring test: an instruction not marked seen is expanded again | assertion |
| i10 | closures: one unit of work past the limit accepted | postcondition |
| i11 | construction: the lookarounds' count unchecked, so a symbol's bits are unbounded | loop invariant (before the loop) |
| i12 | construction: one state more than `max_dfa_states` | overflow, postcondition |
| i13 | construction: the bytes checked before the new state, not with it | postcondition |
| i14 | the alphabet: the merge of the pieces and the set's bounds does not move past a piece | termination (`decreases`), loop invariant, precondition |
| i15 | the alphabet: a class made at the limit, past `MAX_CLASSES` | loop invariant |
| i16 | construction: the closures' work limit is all the work left, not one DFA's share | postcondition |
| j01 | the analysis's walk compiles a group again, where it pushed its body | assertion |
| j02 | an alternation's set gathered with its node pushed back | termination (`decreases`) |
| j03 | a concatenation's children pushed without moving on | precondition (an index past the end) |
| j04 | a literal's alternatives flattened with the alternation pushed back | loop invariant (before the loop) |
| j05 | the analysis's walk without `Ir::wf` | loop invariant (before the loop) |
| j06 | anchoring reads a node's bit by index, where it was by `get` | precondition (an index past the end) |
| j07 | a concatenation's last children read one past the end | precondition (an index past the end) |
| j08 | the leading `^`s counted one past the end | overflow, precondition |
| j09 | the run's one item read from an empty middle | precondition (an index past the end) |
| j10 | the gap read at the position found, unchecked | precondition (an index past the end) |
| j11 | L0's ASCII bitmap set with a shift that may reach 128 (`CharSet::new`) | shift overflow |
| j12 | a lookaround's slot by index | precondition (an index past the end) |
| j13 | one pass short: a lookaround without its pass | loop invariant, postcondition |
| j14 | the walk from the code points consumed marks nothing seen | assertion, termination |
| j15 | the shared budget's share divided by the automata left, unclamped | division by zero |
| j16 | the bytes a DFA took given back to the budget | postcondition |
| j17 | the automata left not counted down | postcondition |
| k01 | the complement without its stop at U+10FFFF | loop invariant |
| k02 | `normalize`'s merge test without saturation | overflow (`last.1 + 1`) |
| k03 | the intersection: on equal ends neither list moves on | loop invariant |
| k04 | the complement without `axiom_interval_vec_len` | overflow (`len + 2`) |
| k05 | the union keeps touching intervals apart: not a set | assertion |
| k06 | a clipped piece ends on the first surrogate: not a set | postcondition |
| k07 | `from_ranges` without its bound on `lo`: a piece past U+10FFFF | precondition |
| k08 | the intersection keeps an empty piece: not a set | loop invariant |
| k09 | the complement's gap taken when the interval starts at `next` | underflow (`lo - 1`) |
| k10 | the decoder adds a gap unchecked | overflow |
| k11 | the decoder without its stop past U+10FFFF | overflow, postcondition |
| k12 | the decoder: a number read that does not move on | postcondition |
| k13 | the work count added unsaturated | overflow |
| k14 | the case closure counts an interval searched but not the entries visited | loop invariant |
| k15 | Script_Extensions decodes a table without counting its work | postcondition |
| k16 | `normalize` without its precondition: the set it makes need not have the type's invariant | the type invariant (a value constructed that may not meet it) |
| l01 | the NFA's validator lets through intervals that touch, as before P4 | loop invariant |
| l02 | the validator leaves a split's second target unchecked | assertion |
| l03 | the validator lets `Match` be any instruction | assertion |
| l04 | membership: the search's verdict inverted | postcondition |
| l05 | the alphabet's lookup reads the interval before the code point's | postcondition |
| l06 | L1's loop reads the entry from the wrong row | assertion |
| l07 | L1's loop takes a missing end-of-input verdict as true | postcondition |
| l08 | L1's loop takes the dead state for the accepting one | postcondition |
| l09 | what the loop requires of a DFA, without the starts' order | assertion |
| l10 | the DFA's validator without its test of the starts' order | postcondition |
| l11 | the minimisation's contract unread in `with_mode` | assertion |
| l12 | `Dfa::build` asks for a pass, of which nothing is claimed | postcondition |
| l13 | the needs said to cover `^` under `m` without the line terminators | postcondition |
| l14 | `Regex::wf` without the DFA against its NFA | postcondition |
| l15 | the simulation without its hypothesis on anchoring | precondition |
| l16 | the specification's next state without the start instruction | postcondition |
| l17 | an NFA called anchored though its start reaches a set where `^` does not hold | assertion |
| l18 | the specification reads the input's end as another code point | assertion |
| l19 | a state that keeps no assertion | loop invariant, assertion |
| l20 | the threads seeded at the first boundary only, whatever the search | assertion |
| l21 | an alphabet whose bitmaps may miss a class its set holds | assertion |
| l22 | a closure's epoch wraps without the stamps cleared | postcondition |
| l23 | the closure over splits leaves a split's second target unvisited | precondition |
| l24 | a boundary's closure passes the assertions that do not hold | precondition |
| l25 | a boundary's closure passes the lookarounds whose bit is clear | precondition |
| l26 | a search's closure answers false at the `Match` it pops | postcondition |
| l27 | the anchoring test stops at `$` and passes `^` | loop invariant |
| l28 | the anchoring test passes over a set instruction | loop invariant |
| l29 | `Closer::wf` without the stamps' bound | postcondition |
| l30 | the subset construction sends a class to the dead state where the closure holds `Match` | loop invariant |
| l31 | a state's move takes the sets that do not hold the class | precondition |
| l32 | a next state without the start instruction of an unanchored search | assertion |
| l33 | a state with instructions taken for the dead state | postcondition |
| l34 | a set instruction given the first set, whatever its own | loop invariant |
| l35 | the subsets' claim made for an NFA that reads lookarounds | assertion |
| l36 | the end-of-input verdict read as before another code point | precondition |
| l37 | `construct` without the invariant that an NFA with no lookaround gathers none | precondition |
| l38 | a boundary's closure with the kinds before and after swapped | precondition |
| l39 | `Nfa::wf` without the sets' order by index | assertion |
| l40 | the refinement renames a split class's pieces outside the set too | postcondition, precondition |
| l41 | an interval's upper bound cut one code point early | precondition |
| l42 | the set's side not flipped at a bound | precondition |
| l43 | a piece that ends at U+0080 left out of the lookup's table | precondition |
| l44 | a class's bit set in the wrong place of a set's bitmap | precondition |
| l45 | the line terminators refined only for `^` under `m`, not for `$` | postcondition |
| l46 | a refined partition said to be done without `\b` under `i`'s set | precondition |
| l47 | the word characters' constant differing from its specification | postcondition |
| l48 | the minimised rows keep the old states' numbers | loop invariant |
| l49 | the refinement never takes block 1 as a splitter | loop invariant |
| l50 | the counting sort counts a transition under the state before its target | precondition |
| l51 | the first partition takes all the states as one run | loop invariant |
| l52 | a split leaves the old set its marked part as well | assertion |
| l53 | a block as a splitter marks transitions by slot number | assertion |
| l54 | a cord as a splitter marks its transitions' symbols, not their sources | assertion |
| l55 | L3's set: the test reads a slot past the set's length, so that an instruction of an earlier boundary counts as held | postcondition (the closure's) |
| l56 | the set adds an instruction without pointing its index at it | assertion |
| l57 | the set adds an instruction it holds | precondition |
| l58 | `\b` decided as `\B` | postcondition |
| l59 | `^` under `m` holds only at the input's start | postcondition |
| l60 | the line terminators without U+2029 | postcondition |
| l61 | the word characters without `_` | postcondition |
| l62 | the word characters under `i` without U+212A | postcondition |
| l63 | the rows of a pattern without lookarounds say that every one holds | postcondition |
| l64 | a lookaround's row read at the wrong word | assertion |
| l65 | a lookaround's bit read inverted | postcondition (the closure's) |
| l66 | L3's closure leaves a split's second target out | precondition (`lemma_l3_done`) |
| l67 | the closure passes the assertions that do not hold | precondition (`lemma_l3_done`) |
| l68 | the closure reads a lookaround's row at boundary 0, wherever it is | precondition (`lemma_l3_done`) |
| l69 | a closure that stops at `Match` says it found none | postcondition |
| l70 | a closure that goes on past `Match` does not say it met it | precondition |
| l71 | the closure adds a split's first target without expanding it | precondition (`lemma_l3_visit`) |
| l72 | the unanchored search starts a thread at the first boundary only | precondition (`lemma_search_seeded`) |
| l73 | the step takes the sets that do not hold the code point | precondition (`lemma_step_moved`) |
| l74 | the anchored search gives up while it has threads | precondition |
| l75 | the step closes what arrives with the assertions of the boundary before the code point | precondition |
| l76 | the search forgets the code point before the boundary | loop invariant |
| l77 | the search answers true at the input's end | postcondition |
| l78 | the unanchored run searches anchored | postcondition |
| l79 | the anchored run searches unanchored | postcondition |
| l80 | `Regex::wf` without the NFA's validator where the plan is L3 | postcondition |
| l81 | `is_match` answers the opposite of L3's verdict | postcondition |
| l82 | a pass's bit set at the wrong place of its word | assertion |
| l83 | a pass reads the code points from the wrong end | postcondition |
| l84 | a pass writes a row negated | precondition (`lemma_pass_bit`) |
| l85 | a pass's step keeps only its last closure's answer | precondition (`lemma_pass_step_moved`) |
| l86 | a pass forgets, at the start instruction's closure, a `Match` that arrived | precondition (`lemma_pass_seeded`) |
| l87 | a pass read right to left takes a boundary's neighbours in the order read | postcondition (the closure's) |
| l88 | a pass read right to left counts its boundaries up | precondition (`lemma_pass_step_start`) |
| l89 | a pass read right to left starts at boundary 0 | precondition (`lemma_pass_start`) |
| l90 | a lookahead's pass read left to right | assertion |
| l91 | a pass carries a boundary's `Match` to the next boundary | loop invariant |
| l92 | the specification's pass starts a thread at its first boundary only | assertion |
| l93 | a lookbehind's pass given the opposite polarity | assertion |
| l94 | the rows' reader takes a word past the table's end as a set bit | postcondition |

A control that removed a function's `verus_spec` would make the function
unverified rather than wrong, so each control keeps its function verified.
f15 to f17 each remove one clause of a contract: the function stays
verified, and its caller, `Regex::build`, fails; the integration has no
code of its own that could break `Regex::wf` otherwise, since every
automaton it plans comes from `Dfa::new` or `Looks::new`.
g29 removes a lemma's call, g33 and k16 a clause of a precondition: the
function stays verified, and its body fails.

At the gate of P4's first round six copies also took a function's body
past its resource limit (f01 and f18 `Lower::exit`'s, f05
`Lower::build_set`'s, g30 the class check's, k07 and k04
`CodePointSet::complement`'s), and k04 reported the limit alone; which
copies did moved from round to round (f21 and g20 at the class check's),
because the costs of those proofs moved with what else was in the
solver's context, and a failing proof makes the proofs after it in its
module cost more. At the gate of P4's second round, run before the
upkeep round merged, four did: f04, k07, k04, and l19, that of
`lemma_closure_of_kept`, the lemma that reads the definition l19
changes; none of the second round's 40 copies did. The upkeep round,
from the first round's tree, made those proofs steady (`METRICS.md`,
"Proof upkeep: steady solver costs", with the costs): at its gate no
copy took a body past its limit, each caught by the definite error the
table gives it at the default limit. At the gate of the tree the two
merged into (2026-12-04), one copy does: l19, beside the loop invariant
it was written for; f04, k07 and k04 each report their definite error
alone (k04 the overflow at `len + 2`). A copy that passes a limit is
rejected, but that is weaker evidence than the error.

Of P4's, l16, l18, l19 and l20 change a definition of the specification
(`Abs::next`, the end's kind, `Nfa::kept`, `Nfa::seeds`) and l13, l17,
l21, l39 and l46 weaken a clause of a contract between two links: the code
stays as it is, and the theorem that reads the definition or the clause
no longer follows. l09, l14 and l29 remove a clause of an invariant
(`Dfa::wf`, `Regex::wf`, `Closer::wf`), l11 a `reveal` and l15, l35 and
l37 a hypothesis or an invariant of a proof. The others change the code.
l47 changes a constant of `set.rs`, which no longer equals its
specification. Of the second round's, l80 removes a clause of an
invariant (`Regex::wf`) and l92 changes a definition of the pass's
theory (`Nfa::pass_seeds`): the theorem that reads it no longer
follows, and neither does the code's proof, which builds the seeds the
definition named. The other 38 change the code, each in one place: a
wrong index, a wrong bit, a wrong boundary, a wrong direction, a
verdict inverted or lost.

Two of P1's controls matched text the second round changed, and were
rewritten to break what they broke: c15 (the rows' shift, now in a
closure with its types written out) and c16 (`is_match`'s contract,
which has a line more). c15 is still caught by the shift's overflow.

## Running it

`tools/verus.sh proof` runs Verus offline through `tools/runner.sh` (in
the container `ES_REGEX_CONTAINER` names, or on the machine) and takes
the machine lock (`LOCK`) for each run; `tools/verus.sh <file.rs>
[flags]` runs anything else. Elsewhere, the same Verus release and its
vstd are what is needed: `verus src/lib.rs --crate-type=lib
--edition=2021`. The tool is pinned like a compiler: Verus
0.2026.10.04.426d8b0 with its Z3 4.16.0, on rustc 1.98.1, es-regex's
compiler. CI does not run it.

Since P4's second round and the upkeep round merged, `src/` verifies
900 items (the second round alone: 884; the first round: 841; the class
check's round: 603) in about 48 s. The whole gate,
`src/` and its copies, took 3 h 13 min on the maintainer's PC at the
first round, with 217 copies and the machine to itself, nearly all of
it the copies; the second round's, with 257, ran for 8 h 26 min while
other runs took the machine lock in turn with it throughout, which
does not say what it takes alone; the merged tree's, with 257, ran
for 3 h 41 min, sharing the lock with documentation builds. Two
functions need solver settings of their own, and are the likeliest to
stop verifying when Verus or vstd moves: the product's spine evaluation
(`Build::eval`), a raised resource limit
(`verifier::rlimit(400)`; about a minute on its own), and the DFA's
subset construction (`subsets`), a solver of its own
(`verifier::spinoff_prover`), which it needs only in the whole crate,
where the other modules' facts are in the solver's context too.

The default limit is 30 million of the solver's resource units for each
query; `--time-expanded --output-json` gives each function's cost, the
sum of its queries (its body's, and one for each loop proven on its
own). At the upkeep round (`METRICS.md`, "Proof upkeep: steady solver
costs"; `src/` then verifies 857 items), over Z3's default seed and
seeds 1 to 5 (`--smt-option smt.random_seed=N`), the dearest under the
default limit are `subsets` (14.9 to 16.2 million in all, no query
above 7.5 million) and `minimise_table` (12.6 to 13.7, no query above
9.9), both steady; every other such function costs less than 10
million in all. `Build::eval` costs 57.3 to 238.7 million of its 1,200.
A cost near its limit that moves severalfold over the seeds, or between
trees in which the function is the same, is the sign of a proof about
to stop verifying on an unrelated change. At the upkeep round the
causes were a fact about a sequence stated by neighbours, with a
trigger its own instances made again (`ranges_wf`, now triggered on
`r[k].0`), and two functions and a lemma each proven as one query too
large (their loops now isolated, the lemma in parts). P4's second
round's own proofs use a fifth of the limit at most (`add_closure`,
6.1 million; the search 3.5, a pass 3.2; at its own gate, before the
upkeep round merged).
