#!/usr/bin/env bash
# Verus, for the proof track (PLAN.md, "Proof track"; docs/VERIFICATION.md).
# Run on the HOST; every Verus run goes through tools/runner.sh: in the
# container ES_REGEX_CONTAINER names, or on this machine.
#
#   tools/verus.sh proof       # src/ as it is, verified whole, then every
#                              #   rung's broken copies, each of which must
#                              #   FAIL: the gate of a merge
#   tools/verus.sh p1          # src/, then P1's copies (the matching loops
#                              #   panic-free, overflow-free, terminating)
#   tools/verus.sh p2          # src/, then P2's copies (the step bound)
#   tools/verus.sh p3          # src/, then P3's copies (the parser
#                              #   panic-free, overflow-free, terminating)
#   tools/verus.sh p3b         # src/, then P3b's copies (the rest of
#                              #   construction)
#   tools/verus.sh p4          # src/, then P4's copies (the DFA and L3
#                              #   against the NFA)
#   tools/verus.sh <file.rs> [verus flags...]   # anything else, as given
#
# The release is the prebuilt Verus 0.2026.10.04.426d8b0 (x86-linux), the one
# smalti-json pins (its tools/verus.sh records the zip's sha256 and how it
# was installed; nothing from it ran at install), unzipped at VERUS_DIR (by
# default $HOME/verus/verus-0.2026.10.04.426d8b0, expanded by the runner's
# shell, so $HOME is the runner's). It pins rustc 1.98.1, es-regex's
# compiler, and loads that toolchain's librustc_driver; nothing is added to
# the toolchain. Pinned like a compiler: a move is a scheduled step of its
# own.
#
# Guards, as smalti-json's: RUSTUP_AUTO_INSTALL=0, so a toolchain mismatch
# fails rather than downloading; an explicit VERUS_Z3_PATH; the proxies
# pointed at a dead port; no `cargo verus` (it would fetch vstd from
# crates.io): the release's own vstd. Niced (VERUS_NICE, 10 by default).
#
# The lock: each Verus run takes the machine lock (LOCK, set as
# tools/runner.sh says), one run per hold, so a proof never overlaps a timed
# run. VERUS_NO_LOCK=1 when the caller holds it already.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
# shellcheck source=tools/runner.sh
. "$ROOT/tools/runner.sh"
# The repository's own directory, from a worktree too (whose bench/out/ is
# the main checkout's), for the scratch copies.
MAIN="$(cd "$(git -C "$ROOT" rev-parse --path-format=absolute --git-common-dir)/.." && pwd -P)"
OUT="$MAIN/bench/out/verus"
# Kept literal: the runner's shell expands it, in verus() below.
VERUS_DIR="${VERUS_DIR:-\$HOME/verus/verus-0.2026.10.04.426d8b0}"
CRATE=(--crate-type=lib --edition=2021)
mkdir -p "$OUT"

# verus <args...>: run Verus through the runner from this tree's root.
verus() {
    local args root lock=(flock "$LOCK")
    [ "${VERUS_NO_LOCK:-0}" = 1 ] && lock=()
    args=$(printf ' %q' "$@")
    root="$(runner_path "$ROOT")" || exit 1
    runner_cmd
    "${lock[@]}" "${RUN[@]}" bash -lc "[ ! -f \"\$HOME/.cargo/env\" ] || . \"\$HOME/.cargo/env\"; cd $(printf %q "$root") \
      && export RUSTUP_AUTO_INSTALL=0 VERUS_Z3_PATH=$VERUS_DIR/z3 \
         http_proxy=http://127.0.0.1:9 https_proxy=http://127.0.0.1:9 \
         HTTP_PROXY=http://127.0.0.1:9 HTTPS_PROXY=http://127.0.0.1:9 \
      && exec nice -n ${VERUS_NICE:-10} $VERUS_DIR/verus$args"
}

# expect <ok|fail> <label> <verus args...>: one line of verdict (as
# smalti-json's). A control is caught when Verus reports a verification
# error, and the line names it.
expect() {
    local want=$1 label=$2 out rc=0
    shift 2
    out=$(verus "$@" --triggers-mode silent 2>&1) || rc=$?
    local res
    res=$(grep -E '^verification results' <<<"$out" | tail -1)
    if [ "$want" = ok ] && [ $rc -eq 0 ] && grep -q ' 0 errors' <<<"$res"; then
        printf 'ok    %-34s %s\n' "$label" "$res"
    elif [ "$want" = fail ] && [ $rc -ne 0 ] \
            && { { [ -n "$res" ] && ! grep -q ' 0 errors' <<<"$res"; } \
            || grep -qE '^error: (could not prove termination|possible arithmetic underflow/overflow|possible bit shift underflow/overflow|(pre|post)condition not satisfied|assertion failed|(loop )?invariant not satisfied|decreases not satisfied)' <<<"$out"; }; then
        # (A verification error. A termination failure can end Verus before
        # its results line.)
        printf 'ok    %-34s caught: %s\n' "$label" \
            "$(grep -E '^error: ' <<<"$out" | grep -v aborting | sort -u | sed 's/^error: //' | paste -sd';')"
    else
        printf 'FAIL  %-34s wanted %s, rc=%s, %s\n' "$label" "$want" "$rc" "${res:-no verification result}"
        printf '%s\n' "$out" > "$OUT/fail-$label.log"
        grep -E '^error' <<<"$out" | head -5 | sed 's/^/      /'
        return 1
    fi
}

# m <name> <perl substitution> <file>: a copy of src/ in $d with one file
# changed, which must differ from it.
m() {
    mkdir -p "$d/$1"
    cp -r src "$d/$1/"
    perl -0pi -e "$2" "$d/$1/src/$3"
    if cmp -s "$d/$1/src/$3" "src/$3"; then echo "control $1 did not apply" >&2; exit 1; fi
}

# p1_controls: P1's broken copies (METRICS.md, P1): the matching loops
# panic-free, overflow-free and terminating, and the DFA's validator.
p1_controls() {
    # L3, termination: a closure pushes an instruction already in the set,
    # so its stack need not empty.
    m c01_closure_pushes_twice 's/                if set\.insert\(x\) \{\n                    stack\.push\(x\);\n                \}/                set.insert(x);\n                stack.push(x);/' pikevm.rs
    # L3, termination: the search steps to the next boundary without reading
    # a code point.
    m c02_search_reads_nothing 's/        let after = chars\.next\(\);/        let after = at;/' pikevm.rs
    # L3, overflow: the sparse set grows past its capacity (its slot is
    # always the first).
    m c03_set_past_capacity 's/self\.dense\.get_mut\(self\.len\)/self.dense.get_mut(0)/' pikevm.rs
    # A lookaround's pass on L3, termination: a boundary reads no code point.
    m c04_pass_reads_nothing 's/        let following = read::<REV>\(&mut chars\);/        let following = ahead;/' pikevm.rs
    # A row's bit: the shift may reach 64 (a `u64` shifted by its width).
    m c05_set_bit_shift_64 's/        \*w \|= 1 << \(at % 64\);/        *w |= 1 << (at % 65);/' pikevm.rs
    # L1, the validator: no bound on the lookaround bits, so it may accept a
    # DFA whose symbol shift overflows.
    m c06_check_bits_unbounded 's/        let looks_ok = self\.bits <= MAX_LOOK_BITS && self\.looks\.len\(\) == self\.bits;/        let looks_ok = self.looks.len() == self.bits;/' dfa.rs
    # L1, the validator: the classes unbounded, so the stride is.
    m c07_check_classes_unbounded 's/\(1\.\.=MAX_CLASSES\)\.contains\(&a\.len\)/(1..=usize::MAX).contains(\&a.len)/' dfa.rs
    # L1, overflow: what the loops require of a DFA without the stride's
    # bound, so `s * stride + symbol` may overflow.
    m c08_wf_stride_unbounded 's/\n        &&& self\.stride <= MAX_CLASSES \* 64\n/\n/' dfa.rs
    # L1, a pass, termination: the loop reads no code point.
    m c09_dfa_pass_reads_nothing 's/        while let Some\(c\) = read::<REV>\(&mut chars\) \{/        while let Some(c) = Some(\x27a\x27) {/' dfa.rs
    # L1, overflow: a lookaround's bit set past the symbol's six, so the
    # symbol, and the table index, are no longer bounded.
    m c10_look_bit_past_six 's/                b \|= 1 << j;/                b |= 1 << (j + 6);/' dfa.rs
    # L0, overflow: the code point counter counts two.
    m c11_run_counts_two 's/                            n \+= 1;/                            n += 2;/' literal.rs
    # L0, overflow: the gap's closure without its precondition, so
    # `i + first.len()` may overflow.
    m c12_gap_unbounded 's/                            #\[cfg_attr\(verus_keep_ghost, verus_spec\(\n                                requires\n                                    i <= isize::MAX,\n                            \)\)\]\n//' literal.rs
    # L0, a set: the ASCII bitmap read with a shift that may reach 128.
    m c13_ascii_shift_past 's/        if c < 128 \{\n            \(self\.ascii >> c\)/        if c < 256 {\n            (self.ascii >> c)/' literal.rs
    # The lookaround passes, a panic: a row split at a point past the end.
    m c14_split_past_end 's/buf\.split_at_mut\(from\.min\(buf\.len\(\)\)\)/buf.split_at_mut(from)/' look.rs
    # The rows, a row's bit read with a shift that may reach 64.
    # (The closure's line and, since P4, its postcondition.)
    m c15_holds_shift_64 's/\*x >> \(at % 64\) & 1 != 0/*x >> (at % 65) \& 1 != 0/g' look.rs
    # The entry: `is_match` without the validators' postcondition (still
    # verified).
    m c16_is_match_unchecked 's/    #\[cfg_attr\(verus_keep_ghost, verus_spec\(r =>\n        requires\n            self\.wf\(\),\n        ensures\n            self\.on_dfa\(\) ==> r == self\.nfa_matches\(haystack\@\),\n            self\.on_l3\(\) ==> r == self\.nfa_matches\(haystack\@\),\n    \)\)\]\n    pub fn is_match/    #[cfg_attr(verus_keep_ghost, verus_verify)]\n    pub fn is_match/' lib.rs
}

# p2_controls: P2's broken copies (METRICS.md, P2): the step bound. Each
# does a step more than the bound allows (the counter's increment beside
# `count.step()` doubled), or breaks the bound's arithmetic or the NFA's
# validator.
p2_controls() {
    # L3: a closure counts a popped instruction twice.
    m d01_closure_step_twice 's/(        count\.step\(\);\n        #\[cfg\(verus_keep_ghost\)\]\n        proof! \{ \*steps = \*steps \+ 1; \}\n)(        match nfa\.insts)/$1$1$2/' pikevm.rs
    # L3: the search examines a thread twice (the first such loop, the
    # search's).
    m d02_search_examines_twice 's/(            count\.step\(\);\n            #\[cfg\(verus_keep_ghost\)\]\n            proof! \{ \*steps = \*steps \+ 1; \}\n)(            if let Some\(&Inst::Set \{)/$1$1$2/' pikevm.rs
    # A pass on L3: a boundary's step taken twice.
    m d03_pass_boundary_twice 's/(        count\.step\(\);\n        #\[cfg\(verus_keep_ghost\)\]\n        proof! \{ \*steps = \*steps \+ 1; \}\n)(        if matched != negative \{)/$1$1$2/' pikevm.rs
    # A pass on L3: a thread examined twice (the last such loop, the pass's).
    m d04_pass_examines_twice 's/^(.*)(            count\.step\(\);\n            #\[cfg\(verus_keep_ghost\)\]\n            proof! \{ \*steps = \*steps \+ 1; \}\n)(            if let Some\(&Inst::Set \{)/$1$2$2$3/s' pikevm.rs
    # L1: the search's end step taken twice (n + 2).
    m d05_dfa_end_twice 's/(        count\.step\(\);\n        #\[cfg\(verus_keep_ghost\)\]\n        proof! \{ \*steps = \*steps \+ 1; \}\n)(        self\.eoi\.get\(usize::from\(s\)\))/$1$1$2/' dfa.rs
    # L1 with rows: two table steps a code point.
    m d06_dfa_rows_step_twice 's/(            count\.step\(\);\n            #\[cfg\(verus_keep_ghost\)\]\n            proof! \{ \*steps = \*steps \+ 1; \}\n)(            #\[cfg\(verus_keep_ghost\)\]\n            proof! \{ lemma_index)/$1$1$2/' dfa.rs
    # A pass on L1: the end step taken twice.
    m d07_dfa_pass_end_twice 's/(        count\.step\(\);\n        #\[cfg\(verus_keep_ghost\)\]\n        proof! \{ \*steps = \*steps \+ 1; \}\n)(        let end = usize::from\(s\) << self\.bits \| self\.bits_at\(rows, at\);\n        if self\.eoi)/$1$1$2/' dfa.rs
    # The NFA's validator accepts 3·E instructions.
    m d08_nfa_three_e 's/n <= expanded_size\.saturating_mul\(2\)/n <= expanded_size.saturating_mul(3)/' nfa.rs
    # The bound the fuzz target checks, without its + 1 on E.
    m d09_cap_without_one 's/    4 \* \(e \+ 1\) \* \(n \+ 1\)\n\}/    4 * e * (n + 1)\n}/' pikevm.rs
}

# p3_controls: P3's broken copies (METRICS.md, P3): the parser panic-free,
# overflow-free and terminating. Each reads past the pattern, fails to move
# on, overflows, or drops a bound check that the proof relies on.
p3_controls() {
    # A character read, `pos` moved one byte past it: beyond the pattern.
    m e01_bump_past_char 's/(let c = self\.peek\(\)\?;\n        self\.pos \+= c\.len_utf8\(\));/$1 + 1;/' parse.rs
    # The main loop, termination: `|` ends an alternative without moving on.
    m e02_bar_reads_nothing 's/(                    self\.alts\.push\(alt\);\n)                    self\.bump\(\);\n/$1/' parse.rs
    # Four hex digits checked, five bytes stepped: past the pattern's end.
    m e03_hex4_steps_five 's/        self\.pos \+= 4;/        self.pos += 5;/' parse.rs
    # `\u{...}` without its bound: the value overflows as digits are read.
    m e04_braced_escape_unbounded 's/\n                if v > MAX \{\n                    return None;\n                \}//' parse.rs
    # `\x`: one digit checked, two bytes stepped.
    m e05_hex_escape_one_digit 's/b\.get\(1\)\.and_then\(/b.get(0).and_then(/' parse.rs
    # `{n,m}` without its closing brace checked: `pos` one past the end.
    m e06_brace_unclosed 's/if n2 == 0 \|\| !matches!\(after\.get\(1 \+ n2\), Some\(b\x27\}\x27\)\) \{/if n2 == 0 {/' parse.rs
    # The bound on E checked one node late: past `max_expanded_size`.
    m e07_size_checked_late 's/if self\.expanded_lower > u64::from\(self\.opts\.max_expanded_size\) \{/if self.expanded_lower > u64::from(self.opts.max_expanded_size) + 1 {/' parse.rs
    # A group counted twice: the count passes `pos`, which keeps
    # `group_count + 1` from overflowing.
    m e08_group_counted_twice 's/                self\.group_count = n;/                self.group_count = n.saturating_add(1);/' parse.rs
    # A group's alternatives begin past the end of `alts`.
    m e09_alts_base_past 's/            alts_base: self\.alts\.len\(\),/            alts_base: self.alts.len() + 1,/' parse.rs
    # A concatenation's list one past its children: an index past the end.
    m e10_concat_list_past 's/let first = off\(self\.children\.len\(\)\);/let first = off(self.children.len() + 1);/' parse.rs
    # The duplicate names' walk, termination: a node pushes itself again.
    m e11_walk_revisits 's/                    stack\.push\(\(body, false\)\);/                    stack.push((id, false));/' parse.rs
    # A named group's position one past `named`: an index past the end.
    m e12_position_past 's/                \*p = off\(k\);/                *p = off(k + 1);/' parse.rs
    # `has_group_name`, termination: the scan does not move on.
    m e13_scan_reads_nothing 's/(            _ => \{\}\n        \}\n)        i \+= 1;\n(    \}\n    false\n\})/$1$2/' parse.rs
    # A class atom read without moving on: the class's loop need not end.
    m e14_class_atom_stays 's/(            Some\(c\) => \{\n)                self\.bump\(\);\n(                return Ok\(ClassAtom::Char)/$1$2/' parse.rs
    # A class's first item counted one late: its length underflows.
    m e15_class_first_late 's/let first = off\(self\.class_items\.len\(\)\);/let first = off(self.class_items.len() + 1);/' parse.rs
    # `parse` without the axiom that a `&str` holds at most `isize::MAX`
    # bytes, which the offsets plus one rest on.
    m e16_no_length_axiom 's/    #\[cfg\(verus_keep_ghost\)\]\n    proof! \{ crate::trusted::axiom_str_bytes\(pattern\); \}\n//' parse.rs
    # A low surrogate's range check widened: its offset underflows.
    m e17_low_surrogate_unchecked 's/\(0xDC00\.\.=0xDFFF\)\.contains\(&t\)/(0..=0xDFFF).contains(\&t)/' parse.rs
    # A digit's value taken without the digit test: `d - b\x270\x27` underflows.
    m e18_digit_untested 's/\n        if !d\.is_ascii_digit\(\) \{\n            break;\n        \}//' parse.rs
}

# p3b_controls: P3b's broken copies (METRICS.md, P3b): the rest of
# construction panic-free, overflow-free and terminating, one function per
# module, each control named by its module's letter: f lowering, g the
# backreference product, h the NFA's construction, i the DFA's
# construction and minimisation, j the analysis and the plan, k the sets
# and the Unicode decoding; e, the parser's letter, for the facts it
# hands on to the class check.
p3b_controls() {
    p3b_parse_controls
    p3b_lower_controls
    p3b_backref_controls
    p3b_nfa_controls
    p3b_dfa_controls
    p3b_plan_controls
    p3b_sets_controls
}

# The parser's facts that lowering hands on to the class check
# (`Ast::ordered`; P3b, the class check).
p3b_parse_controls() {
    # `{n,m}` with n > m not refused: a repetition's bounds out of order.
    m e19_quantifier_order_unchecked 's/                    \} else \{\n                        min > max\n                    \};/                    } else {\n                        false\n                    };/' parse.rs
    # The tree handed on with the largest group count: one more need not
    # fit a (32-bit) `usize`.
    m e20_group_count_max 's/            group_count: p\.group_count,/            group_count: u32::MAX,/' parse.rs
}

# Lowering (`ir.rs`).
p3b_lower_controls() {
    # The walk, termination: a concatenation enters itself again for each
    # child.
    m f01_concat_enters_itself 's/                    stack\.push\(Task::Enter\(kids\[i\], flags\)\);/                    stack.push(Task::Enter(id, flags));/' ir.rs
    # The walk, termination: a non-capturing group enters itself, not its
    # body.
    m f02_group_enters_itself 's/(                capture: None,\n                body,\n            \} => \{\n                stack\.push\(Task::Enter\()body/$1id/' ir.rs
    # The walk: a concatenation entered without its exit, so its
    # children's results are never taken.
    m f03_concat_without_exit 's/(            NodeKind::Concat \{ first, len \} \| NodeKind::Alt \{ first, len \} => \{\n)                stack\.push\(Task::Exit\(id\)\);\n/$1/' ir.rs
    # A node's size unchecked against the limit: the running bound plus it
    # may overflow.
    m f04_size_unfiltered 's/        let size = size\n            \.filter\(\n.*?\n            \)\n            \.ok_or_else/        let size = size\n            .ok_or_else/s' ir.rs
    # The running bound unchecked: the nodes pass `max_expanded_size`.
    m f05_pending_unchecked 's/\n        if pending > max \{\n            return Err\(self\.too_large\(n\)\);\n        \}//' ir.rs
    # One lookaround more than `max_lookarounds` accepted.
    m f06_lookaround_one_more 's/if index >= self\.opts\.max_lookarounds \{/if index > self.opts.max_lookarounds {/' ir.rs
    # A set node's intervals not charged: the sets pass `max_set_ranges`.
    m f07_set_uncharged 's/        self\.charge\(u64::from\(slot\.1\), n\)\?;\n//' ir.rs
    # A concatenation's list one past its children: past `children`.
    m f08_concat_list_past 's/                    IrKind::Concat \{ first, len \}\n                \} else \{/                    IrKind::Concat { first: first.saturating_add(1), len }\n                } else {/' ir.rs
    # A repetition `{0}` counts its body no times: the nodes pass the bound
    # on E.
    m f09_repeat_counts_none 's/\n                    Some\(m\) => m\.max\(1\),/\n                    Some(m) => m,/' ir.rs
    # A backreference's group one past `ref_groups`.
    m f10_backref_group_past 's/(                    named: false,\n                    )first,/$1first: first.saturating_add(1),/' ir.rs
    # The root taken as the first node: its size need not bound the IR's.
    m f11_root_first_node 's/    ir\.root = results\.pop\(\)\.unwrap_or\(0\);/    ir.root = 0;/' ir.rs
    # `Ir::sizes`, overflow: a list's sizes summed without saturating.
    m f12_sizes_unsaturated 's/                        t = t\.saturating_add\(of\(c\)\);/                        t = t + of(c);/' ir.rs
    # A class's `\d`, `\s`, `\w` bit shifted past the `u8`.
    m f13_perl_bit_past 's/let bit = 1 << \(p as u8\);/let bit = 1 << (p as u8 + 3);/' ir.rs
    # A new set's intervals stored twice: more than its slot counts.
    m f14_ranges_stored_twice 's/(        self\.ir\.ranges\.extend_from_slice\(s\.ranges\(\)\);\n)/$1$1/' ir.rs
    # The integration (`lib.rs`, `Regex::build`): lowering's contract without
    # `Ir::wf`, which the NFA's construction requires.
    m f15_lower_without_wf 's/        r matches Ok\(ir\) ==> ir\.wf\(\),\n//' ir.rs
    # `Plan::new` may plan lookarounds, whose automata nothing validated.
    m f16_plan_may_look 's/\n            !\(r is Look\),//' lib.rs
    # `Plan::new`'s DFA not known to have passed its validator.
    m f17_plan_dfa_unvalidated 's/\n            r matches Plan::Dfa\(d\) ==> d\.wf\(\),//' lib.rs
    # The class check's facts (`Ir::ordered`; P3b, the class check): a set
    # from the memo of property sets taken without its type's invariant,
    # so the intervals stored need not be written low end first.
    m f18_memo_set_without_invariant 's/            s\.lemma_wf\(\);\n//' ir.rs
    # A repetition's minimum one past what was written: its bounds may be
    # out of order.
    m f19_repeat_min_past 's/(                    IrKind::Repeat \{\n)                        min,\n(                        max,\n                        greedy,\n                        body,\n                    \},\n                    &n,)/$1                        min: min.saturating_add(1),\n$2/' ir.rs
    # The IR's group count one more than the tree's: one more again need
    # not fit a (32-bit) `usize`.
    m f20_group_count_one_more 's/            group_count: ast\.group_count,/            group_count: ast.group_count.saturating_add(1),/' ir.rs
    # `Ir::groups` gives a named reference the numbered list too.
    m f21_groups_both_lists 's/        let numbered = if named \{\n            &\[\]\[\.\.\]\n        \} else \{\n            self\.ref_groups\.get\(range\.clone\(\)\)\.unwrap_or\(&\[\]\)\n        \};/        let numbered = self.ref_groups.get(range.clone()).unwrap_or(\&[]);/' ir.rs
    # `Ir::set` reads its slot one interval on: not the slot.
    m f22_set_slot_shifted 's/\.get\(first\.\.first\.saturating_add\(len as usize\)\)/.get(first.saturating_add(1)..first.saturating_add(len as usize))/' ir.rs
}

# The backreference product (`backref.rs`).
p3b_backref_controls() {
    # A charge without its check: the work passes `max_backref_work`.
    m g01_charge_unchecked 's/        if self\.work > u64::from\(self\.opts\.max_backref_work\) \{\n            return Err\(work_error\(self\.opts, self\.span\)\);\n        \}\n//' backref.rs
    # The product's size checked one node late: past `max_backref_product`.
    m g02_product_checked_late 's/if self\.built > u64::from\(self\.opts\.max_backref_product\) \{/if self.built > u64::from(self.opts.max_backref_product) + 1 {/' backref.rs
    # A set's size, its bounds swapped: `lo - hi` underflows.
    m g03_set_size_swapped 's/t\.saturating_add\(u64::from\(hi - lo\) \+ 1\)/t.saturating_add(u64::from(lo - hi) + 1)/' backref.rs
    # A concatenation's list one past its children: a node whose children
    # are not all built before it, which the walks of the arena rest on.
    m g04_concat_list_past 's/self\.push\(IrKind::Concat \{ first, len \}, start, end\)/self.push(IrKind::Concat { first, len: len + 1 }, start, end)/' backref.rs
    # A context's new entry inserted one past its place: past the end.
    m g05_with_insert_past 's/        c\.insert\(at, \(g, v\)\);/        c.insert(at + 1, (g, v));/' backref.rs
    # A backreference's literal, a child that is not a node built.
    m g06_reader_kid_unbuilt 's/kids\.push\(self\.push\(IrKind::Set \{ first, len \}, node\.start, node\.end\)\?\);/kids.push(self.push(IrKind::Set { first, len }, node.start, node.end)? + 1);/' backref.rs
    # The substitution's walk, termination: a step that is not charged.
    m g07_subst_uncharged 's/(        while let Some\(\(id, done\)\) = stack\.pop\(\) \{\n)            self\.charge\(1\)\?;\n(            let n = self\.node\(id\)\?;)/$1$2/' backref.rs
    # The copy's walk, termination: a node pushes itself again.
    m g08_copy_revisits 's/stack\.push\(\(body, false\)\);(\n\s+#\[cfg\(verus_keep_ghost\)\]\n\s+proof! \{\n\s+lemma_walk_push\(st0, \(id, true\), b\);)/stack.push((id, false));$1/' backref.rs
    # The paths' walk, termination: a child's list read one node on, so
    # that a node may push itself.
    m g09_paths_child_ahead 's/(let kids = self\.out_list\(first, len\)\.to_vec\(\);\n\s+#\[cfg\(verus_keep_ghost\)\]\n\s+proof! \{\n\s+lemma_walk_push\(st0, \(id, true\), wb\);)/let kids = self.out_list(first + 1, len).to_vec();\n                    #[cfg(verus_keep_ghost)]\n                    proof! {\n                        lemma_walk_push(st0, (id, true), wb);/' backref.rs
    # The odometer over a path's sets, a digit not reset when it passes its
    # set: the next step's `+ 1` is unbounded.
    m g10_odometer_no_reset 's/(                            break;\n                        \}\n)                        \*d = 0;\n/$1/' backref.rs
    # A shared prefix made without its charge: the prefixes, and so their
    # depths, are no longer bounded by the work.
    m g11_fork_uncharged 's/(        let id = u32::try_from\(self\.forks\.len\(\)\)\.map_err\(\|_\| self\.product_error\(\)\)\?;\n)        self\.charge\(1\)\?;\n/$1/' backref.rs
    # A prefix's chain, termination: the walk stays on the prefix.
    m g12_chain_stays 's/                Some\(p\) => p\.parent,\n                None => None,\n            \};/                Some(_) => Some(x),\n                None => None,\n            };/' backref.rs
    # The merge of one context, termination: a round of lifting that is
    # not charged.
    m g13_lift_uncharged 's/(            for e in joined \{\n)                self\.charge\(1\)\?;\n/$1/' backref.rs
    # The spine's evaluation, termination: an alternation's frame that
    # does not move on to its next child.
    m g14_alt_frame_stays 's/                                idx: idx \+ 1,\n(                                ctx,\n                                acc,\n                                waiting: true,)/                                idx,\n$1/' backref.rs
    # The output IR, a result that is not the node emitted: a child that
    # does not come before its parent.
    m g15_finish_child_unemitted 's/            res\.push\(new\);/            res.push(new + 1);/' backref.rs
    # The output IR, a node's expanded size not checked: E\x27 past the limits.
    m g16_finish_size_unchecked 's/            if size > max \{\n                return Err\(too_large\(&self\)\);\n            \}\n//' backref.rs
    # The output IR, the nodes reached not counted against twice
    # `max_backref_product`.
    m g17_finish_uncounted 's/                if built > 2 \* u64::from\(self\.opts\.max_backref_product\) \{\n                    return Err\(self\.product_error\(\)\);\n                \}\n//' backref.rs
    # The product's root, an alternation over a node the evaluation did
    # not return: a child that may not be built.
    m g18_root_kid_unbuilt 's/        kids\.push\(o\);/        kids.push(o.saturating_add(1));/' backref.rs
    # A set node built with its intervals counted but not checked against
    # `max_set_ranges`.
    m g19_set_cost_unchecked 's/            if self\.set_cost > u64::from\(self\.opts\.max_set_ranges\) \{/            if false {/' backref.rs
    # The class check (`classify`, `languages`; P3b, the class check). A
    # node made its own parent: the walks up the tree need not end.
    m g20_parent_is_self 's/(                    if let Some\(p\) = parent\.get_mut\(c as usize\) \{\n                        \*p = )i;/${1}c;/' backref.rs
    # The depths' pass, termination: it does not move on (and reads past
    # the nodes).
    m g21_depth_pass_stays 's/(    while i > 0 \{\n        i -= )1;(\n        let p = parent\[i\];)/${1}0;$2/' backref.rs
    # The first walk up steps while the depths are equal: past the root.
    m g22_depth_walk_equal 's/while depth\[a as usize\] > depth\[b as usize\] \{/while depth[a as usize] >= depth[b as usize] {/' backref.rs
    # The joint walk up without its checks for the root: it indexes `NONE`.
    m g23_lca_walk_past_root 's/while a != b && a != NONE && b != NONE \{/while a != b {/' backref.rs
    # The sealed walk without its check for the root.
    m g24_sealed_walk_past_root 's/(                            up = parent\[up as usize\];\n)                            if up == NONE \{\n                                break;\n                            \}\n/$1/' backref.rs
    # A group with no node given to a backreference to read: the class's
    # passes index `NONE`.
    m g25_group_node_unfiltered 's/r == \(\*\*gn != NONE\),/r == (**gn != 0),/; s/\{ \*\*gn != NONE \}/{ **gn != 0 }/' backref.rs
    # The class check's charge without its check: the work it hands on may
    # pass `max_backref_work`.
    m g26_class_charge_unchecked 's/    if \*work > u64::from\(opts\.max_backref_work\) \{\n        return Err\(work_error\(opts, span\)\);\n    \}\n//' backref.rs
    # The unset count's subtraction turned round: it underflows.
    m g27_unset_turned_round 's/readers\.len\(\) - readable\.len\(\)/readable.len() - readers.len()/' backref.rs
    # A spine node set for every group without a reader: the spine need not
    # be empty where nothing was charged.
    m g28_spine_unread_group 's/(    for g in 0\.\.last_reader\.len\(\) \{\n        let l = last_reader\[g\];\n)        if l > 0 \{/$1        if l == 0 {/' backref.rs
    # The backreferences, sorted, taken without the lemma that a
    # permutation keeps them nodes (the sort's specification).
    m g29_sorted_readers_unproven 's/    proof! \{ lemma_permuted_ids\(readers_before_sort, readers\@, n as nat\); \}\n/    proof! { }\n/' backref.rs
    # The sort key reads the node after: past the nodes.
    m g30_sort_key_past 's/\(ir\.nodes\[\*x as usize\]\.start, \*x\)/(ir.nodes[*x as usize + 1].start, *x)/' backref.rs
    # The languages without the work's check: the work they hand back may
    # pass the limit.
    m g31_languages_work_unchecked 's/                        if \*work > max_work \{\n                            return None;\n                        \}\n//' backref.rs
    # A language pushed twice: not one per node, so the class's passes may
    # read past them.
    m g32_language_pushed_twice 's/        lang\.push\(l\);\n/        lang.push(l);\n        lang.push(l);\n/' backref.rs
    # The languages without the IR's order: a set's size or a repetition's
    # count may underflow.
    m g33_languages_unordered 's/(        ir\.wf\(\),\n)        ir\.ordered\(\),\n(    ensures\n        r matches Some\(v\) ==> v\@\.len\(\) == ir\.nodes\@\.len\(\),)/$1$2/' backref.rs
    # A set's classes charged by resetting the work: it may shrink.
    m g34_canonical_work_reset 's/\*work = work\.saturating_add\(1 \+ es\.len\(\) as u64\);/*work = 1 + es.len() as u64;/' backref.rs
}

# The NFA's construction (`nfa.rs`).
p3b_nfa_controls() {
    # A group compiles itself again, where it compiled its body: the
    # construction need not end.
    m h01_group_rebuilds_itself 's/(            IrKind::Group \{ body, \.\. \} => \{\n                self\.tasks\.push\(Task::Build \{ node: )body(, next \}\);)/${1}node$2/' nfa.rs
    # A concatenation's task does not move on to the child before.
    m h02_concat_stays 's/                        idx: idx - 1,\n/                        idx,\n/' nfa.rs
    # A mandatory copy's task does not count down.
    m h03_mandatory_stays 's/(Task::Mandatory \{\n                        body,\n                        left: )left - 1,/${1}left,/' nfa.rs
    # An optional copy's task does not count down.
    m h04_optional_stays 's/(Task::Optional \{\n                        body,\n                        next,\n                        left: )left - 1,/${1}left,/' nfa.rs
    # The alternatives' loop pushes without moving on.
    m h05_alternatives_stay 's/                    idx -= 1;\n//' nfa.rs
    # The construction without the IR's shape (`Ir::wf`): a child need not
    # come before its parent.
    m h06_without_ir_shape 's/        &&& self\.ir\.wf\(\)\n//' nfa.rs
    # A loop's split patched by index, where it was read by `get_mut`.
    m h07_split_by_index 's/let inst = self\n                    \.insts\n                    \.get_mut\(split as usize\)\n                    \.ok_or\(BuildError::Malformed\)\?;/let inst = &mut self.insts[split as usize];/' nfa.rs
    # An alternation's splits read one entry past the end.
    m h08_alternatives_past_end 's/let mut i = init\.len\(\);/let mut i = alts.len();/' nfa.rs
    # A child's offset added unchecked (it overflows a 32-bit usize).
    m h09_child_offset_unchecked 's/let i = \(first as usize\)\n            \.checked_add\(idx as usize\)\n            \.ok_or\(BuildError::Malformed\)\?;/let i = first as usize + idx as usize;/' nfa.rs
    # The intervals' total added unchecked (it overflows a u32).
    m h10_sets_total_unchecked 's/total = total\.checked_add\(len\)\.ok_or\(BuildError::Malformed\)\?;/total += len;/' nfa.rs
    # The renumbering forgets `Match`, at 0: it underflows.
    m h11_renumber_without_match 's/let map = \|pc: Pc\| if pc == 0 \{ n - 1 \} else \{ pc - 1 \};/let map = |pc: Pc| pc - 1;/' nfa.rs
    # The NFA returned without its validator: no bound against E.
    m h12_unchecked_size 's/        if !nfa\.check\(e\) \{\n            return Err\(BuildError::Malformed\);\n        \}\n//' nfa.rs
    # `match_last` without its precondition, `Match` emitted: `n - 1`
    # underflows on no instruction.
    m h13_match_last_on_none 's/        requires\n            self\.insts\@\.len\(\) >= 1,\n        ensures\n            r matches Ok\(n\) ==> n\.looks == self\.looks,/        ensures\n            r matches Ok(n) ==> n.looks == self.looks,/' nfa.rs
}

# The DFA's construction and minimisation (`dfa.rs`).
p3b_dfa_controls() {
    # Minimisation, termination: a split puts back a set it took off the
    # touched list, so the list need not empty.
    m i01_split_retouches 's/                put\(&mut self\.marked, s, 0\)\?;\n                continue;/                self.touched.push(s);\n                continue;/' dfa.rs
    # Minimisation: a split numbers its sets past the length of `first`,
    # so the loops over the sets need not end.
    m i02_split_sets_past_first 's/            self\.sets = z\.checked_add\(1\)\?;/            self.sets = z.checked_add(2)?;/' dfa.rs
    # Minimisation, overflow: without its bound on the elements, a set's
    # count of marked elements may be `u32::MAX`, and `m + 1` overflows.
    m i03_partition_elems_unbounded 's/\n        &&& self\.elems\@\.len\(\) <= u32::MAX\n/\n/' dfa.rs
    # Minimisation, termination: the refinement does not move on to the
    # next cord.
    m i04_refinement_stays 's/(    while c < cords\.sets \{.*?        blocks\.split\(\)\?;\n)        c \+= 1;\n/$1/s' dfa.rs
    # Minimisation, size: a block's end-of-input verdicts copied twice,
    # so the result may exceed the states it came from.
    m i05_eoi_copied_twice 's/(        out_eoi\.extend_from_slice\(eoi\.get\(from\.\.from\.checked_add\(width\)\?\)\?\);\n)/$1$1/' dfa.rs
    # Minimisation, size: a representative for every state whose block
    # has an id, not one per block.
    m i06_reps_per_state 's/        if at\(&id, bl\)\? == u32::MAX \{/        if at(\&id, bl)? != 0 {/' dfa.rs
    # Closures, termination: a visit pushes an instruction already
    # stamped, so the stack need not empty.
    m i07_visit_restamps 's/            if \*s != self\.epoch \{/            if *s != self.epoch || pc == 0 {/' dfa.rs
    # Closures, size: an instruction recorded twice, so the closure may
    # exceed the instructions.
    m i08_closure_records_twice 's/                Some\(_\) => out\.push\(pc\),/                Some(_) => {\n                    out.push(pc);\n                    out.push(pc);\n                }/' dfa.rs
    # The anchoring test, termination: an instruction not marked seen is
    # expanded again.
    m i09_anchored_unmarked 's/        \*s = true;\n(        #\[cfg\(verus_keep_ghost\)\]\n        proof! \{ lemma_count_ne_update\(s0, true)/$1/' dfa.rs
    # Closures, the work limit: one unit past the limit is accepted.
    m i10_closure_work_past_cap 's/        if self\.work > self\.cap \{\n            Err\(Refusal::Work\)/        if self.work > self.cap.saturating_add(1) {\n            Err(Refusal::Work)/' dfa.rs
    # Construction: the lookarounds' count unchecked, so a symbol's bits,
    # and the shift that makes the width, are unbounded.
    m i11_looks_unchecked 's/    if looks\.len\(\) > MAX_LOOK_BITS \{\n        return Err\(Refusal::Lookarounds\);\n    \}\n//' dfa.rs
    # Construction, the state budget: one state more than `max_dfa_states`.
    m i12_states_one_past 's/        if count >= self\.max_states \{/        if count > self.max_states {/' dfa.rs
    # Construction, the byte budget: the bytes checked before the new
    # state, not with it.
    m i13_bytes_checked_short 's/        if self\.bytes_for\(count \+ 1\)\.is_none_or\(/        if self.bytes_for(count).is_none_or(/' dfa.rs
    # The alphabet, termination: the merge of the pieces and the set's
    # bounds does not move past a piece.
    m i14_merge_stays 's/(                cur_cls = self\.cls\.get\(i\)\.copied\(\)\.ok_or\(Refusal::Invalid\)\?;\n)                i \+= 1;\n/$1/' dfa.rs
    # The alphabet: a class made at the limit, past `MAX_CLASSES`.
    m i15_classes_past_max 's/                if self\.classes >= MAX_CLASSES \{/                if self.classes > MAX_CLASSES {/' dfa.rs
    # Construction, the work budget: the closures' limit is all the work
    # left, not one DFA's.
    m i16_work_cap_shared 's/    closer\.cap = \(max_states as u64\)\.saturating_mul\(WORK_PER_STATE\)\.min\(work\);/    closer.cap = work;/' dfa.rs
}

# The analysis and the plan (`analysis.rs`, `literal.rs`, `look.rs`; the
# plan in `lib.rs` is the lowering's f16 and f17).
p3b_plan_controls() {
    # The analysis's walk compiles a group again, where it pushed its body:
    # the walk need not end.
    m j01_items_group_again 's/                stack\.push\(body\);\n/                stack.push(n);\n/' analysis.rs
    # An alternation's set gathered with the node it came from pushed back:
    # the walk need not end.
    m j02_as_set_keeps_node 's/                Some\(open\(ir, n\)\?\)\n/                stack.push(n);\n                Some(open(ir, n)?)\n/' analysis.rs
    # A concatenation's children pushed without moving on.
    m j03_children_stay 's/                    j -= 1;\n                    stack\.push\(kids\[j\]\);/                    stack.push(kids[j]);/' analysis.rs
    # The alternatives of a literal flattened with the alternation pushed
    # back: the walk need not end.
    m j04_literals_keep_alternation 's/(        match open\(ir, n\)\? \{\n            IrKind::Alt \{ first, len \} => \{\n)/${1}                stack.push(n);\n/' analysis.rs
    # The walk without the IR's shape (`Ir::wf`).
    m j05_items_without_ir_shape 's/(verus_spec\(r =>\n    requires\n        )ir\.wf\(\),(\n\)\)\]\n#\[cfg_attr\(verus_keep_ghost, verifier::loop_isolation\(false\)\)\]\nfn items\()/${1}true,$2/' analysis.rs
    # Anchoring reads a node's bit by index, where it was by `get`: a child
    # outside the IR panics.
    m j06_anchoring_unchecked_bit 's/let get = \|v: &\[bool\], i: u32\| v\.get\(i as usize\)\.copied\(\)\.unwrap_or\(false\);/let get = |v: &[bool], i: u32| v[i as usize];/' analysis.rs
    # A concatenation's last children read one past the end.
    m j07_anchoring_end_past_end 's/                    j -= 1;\n                    let c = kids\[j\];/                    let c = kids[j];\n                    j -= 1;/' analysis.rs
    # The leading `^`s counted one past the end.
    m j08_leading_past_end 's/while lead < all\.len\(\) && is\(&all\[lead\]/while lead <= all.len() \&\& is(\&all[lead]/' analysis.rs
    # The run's one item read from an empty middle.
    m j09_run_of_nothing 's/    if middle\.len\(\) == 1 \{\n        if let IrKind::Repeat/    if middle.len() <= 1 {\n        if let IrKind::Repeat/' analysis.rs
    # The gap read at the position found, unchecked.
    m j10_gap_unchecked 's/= \*middle\.get\(at\)\? else \{/= middle[at] else {/' analysis.rs
    # L0's ASCII bitmap shifted by 128.
    m j11_charset_bit_128 's/for c in lo\.\.hi\.min\(127\) \+ 1 \{/for c in lo..hi.min(128) + 1 {/' literal.rs
    # A lookaround's slot by index: an index outside k panics.
    m j12_slot_by_index 's/let slot = nodes\.get_mut\(index as usize\)\.ok_or\(BuildError::Malformed\)\?;/let slot = \&mut nodes[index as usize];/' look.rs
    # One pass short: a lookaround without its pass.
    m j13_one_pass_short 's/        for m in 0\.\.nodes\.len\(\) \{\n            let \(look, behind, negative\) = nodes\[m\];/        for m in 1..nodes.len() {\n            let (look, behind, negative) = nodes[m];/' look.rs
    # The walk from the code points consumed marks nothing seen: it need
    # not end.
    m j14_nothing_seen 's/if core::mem::replace\(s, true\) \{/if core::mem::replace(s, false) {/' look.rs
    # The shared budget's share divided by the automata left, unclamped:
    # it divides by zero once none is left.
    m j15_share_by_zero 's/let left = self\.left\.max\(1\);/let left = self.left;/' look.rs
    # The bytes a DFA took given back to the budget.
    m j16_bytes_refilled 's/self\.opts\.max_dfa_bytes = self\.opts\.max_dfa_bytes\.saturating_sub\(used\);/self.opts.max_dfa_bytes = self.opts.max_dfa_bytes.saturating_add(used);/' look.rs
    # The automata left not counted down.
    m j17_left_stays 's/        self\.left = self\.left\.saturating_sub\(1\);\n//' look.rs
}

# The set operations and the Unicode decoding (`set.rs`, `unicode/`).
p3b_sets_controls() {
    # The complement without its stop at MAX: `hi + 1` overflows (for a
    # vector of intervals that is not a set's).
    m k01_complement_past_max 's/            if hi >= MAX \{\n                done = true;\n                break;\n            \}\n//' set.rs
    # The merge's test without saturation: `last.1 + 1` overflows
    # (`normalize`, the first merge).
    m k02_merge_unsaturated 's/Some\(last\) if lo <= last\.1\.saturating_add\(1\) =>/Some(last) if lo <= last.1 + 1 =>/' set.rs
    # The intersection, termination: on equal ends neither list moves on.
    m k03_intersection_stalls 's/            \} else \{\n                j \+= 1;\n            \}/            } else if ahi > bhi {\n                j += 1;\n            }/' set.rs
    # The complement without the length axiom: `len + 2` may overflow.
    m k04_complement_no_length_axiom 's/(    pub\(crate\) fn complement\(&self\) -> Self \{\n        #\[cfg\(verus_keep_ghost\)\]\n        proof! \{\n)            crate::trusted::axiom_interval_vec_len\(&self\.ranges\);\n/$1/' set.rs
    # The union keeps touching intervals apart: not a set (adjacent).
    m k05_union_touching_apart 's/(            match v\.last_mut\(\) \{\n                Some\(last\) if lo <= )last\.1\.saturating_add\(1\)/$1last.1/' set.rs
    # A clipped piece ends on the first surrogate: not a set.
    m k06_clip_into_block 's/        v\.push\(\(lo, SURROGATE_FIRST - 1\)\);/        v.push((lo, SURROGATE_FIRST));/' set.rs
    # `from_ranges` without its bound on `lo`: a piece past MAX.
    m k07_from_ranges_unclamped 's/            if lo <= hi && lo <= MAX \{/            if lo <= hi {/' set.rs
    # The intersection keeps an empty piece (`lo > hi`): not a set.
    m k08_intersection_empty_piece 's/            if lo <= hi \{\n                v\.push\(\(lo, hi\)\);/            {\n                v.push((lo, hi));/' set.rs
    # The complement's gap taken when the interval starts at `next`:
    # `lo - 1` underflows at 0.
    m k09_complement_gap_unchecked 's/            if lo > next \{/            if lo >= next {/' set.rs
    # The decoder adds a gap unchecked: a malformed table overflows `lo`.
    m k10_interval_unchecked_gap 's/    let lo = next\.checked_add\(gap\)\?;/    let lo = *next + gap;/' unicode/codec.rs
    # The decoder without its stop past U+10FFFF: an interval past the
    # code points, and `hi + 1` may overflow.
    m k11_interval_past_max 's/    if hi > MAX_CODE_POINT \{\n        return None;\n    \}\n//' unicode/codec.rs
    # A number read that does not move on: the decoder's loop need not end.
    m k12_varint_stands_still 's/        \*i \+= 1;\n//' unicode/codec.rs
    # The work count added unsaturated: it may overflow.
    m k13_load_work_wraps 's/\*work = work\.saturating_add\(\(out\.len\(\) - before\) as u64\);/*work = *work + (out.len() - before) as u64;/' unicode/mod.rs
    # The case closure counts an interval searched but not the entries
    # visited, each of which may add an interval.
    m k14_closure_entries_uncounted 's/\*work = work\.saturating_add\(1 \+ entries\.len\(\) as u64\);/*work = work.saturating_add(1);/' unicode/mod.rs
    # Script_Extensions decodes a table without counting it: the set
    # outgrows the work counted.
    m k15_scx_listed_uncounted 's/load\(scx_listed\(\), &mut listed, work\);/load(scx_listed(), &mut listed, &mut 0);/' unicode/mod.rs
    # `normalize` without its precondition: the set it makes need not have
    # the type's invariant (P3b, the class check).
    m k16_normalize_unrequired 's/        requires\n            all_intervals_wf\(v\@\),\n(        ensures\n            r\@\.len\(\) <= v\@\.len\(\),)/$1/' set.rs
}

# p4_controls: P4's broken copies (METRICS.md, P4): the DFA against its
# NFA, then L3 against it.
p4_controls() {
    # The NFA's validator lets through intervals that touch, as it did
    # before P4: the DFA's alphabet is wrong for them.
    m l01_ordered_lets_touch 's/        if i > 0 && set\[i - 1\]\.1 \+ 1 >= lo \{/        if i > 0 \&\& set[i - 1].1 >= lo {/' nfa.rs
    # The validator leaves a split's second target unchecked.
    m l02_check_split_target 's/                Inst::Split\(a, b\) => \(a as usize\) < n && \(b as usize\) < n,/                Inst::Split(a, _) => (a as usize) < n,/' nfa.rs
    # The validator lets `Match` be any instruction.
    m l03_check_match_anywhere 's/                Inst::Match => n\.checked_sub\(1\) == Some\(i\),/                Inst::Match => true,/' nfa.rs
    # Membership: the search's verdict inverted.
    m l04_contains_inverted 's/    set\.binary_search_by\(by\)\.is_ok\(\)/    set.binary_search_by(by).is_err()/' nfa.rs
    # The alphabet's lookup reads the interval before the code point's.
    m l05_class_one_before 's/            i\.checked_sub\(1\)\n                \.and_then\(/            i.checked_sub(2)\n                .and_then(/' dfa.rs
    # L1's loop reads the entry from the wrong row.
    m l06_run_wrong_row 's/                \.get\(usize::from\(s\) \* self\.stride \+ class\)/                .get(usize::from(s) + class)/' dfa.rs
    # L1's loop takes the end-of-input verdict of a state without one as
    # true.
    m l07_run_end_true 's/        self\.eoi\.get\(usize::from\(s\)\)\.copied\(\)\.unwrap_or\(false\)/        self.eoi.get(usize::from(s)).copied().unwrap_or(true)/' dfa.rs
    # L1's loop takes the dead state for the accepting one.
    m l08_run_dead_accepts 's/(                \) == \(s == ACCEPT\)\);\n            \}\n            if s <= ACCEPT \{\n                return s == )ACCEPT;/${1}DEAD;/' dfa.rs
    # What the loop requires of a DFA, without the starts' order: the
    # lookup's class is not known to be the specification's.
    m l09_wf_starts_unordered 's/        \/\/ \(P4\): the alphabet.s starts in order, for the lookup.s meaning\.\n        &&& self\.alphabet\.sorted\(\)\n//' dfa.rs
    # The DFA's validator without its test of the starts' order.
    m l10_check_starts_unordered 's/            && increasing\(&a\.starts\)\n//' dfa.rs
    # The minimisation's contract unread: the DFA's tables are not known to
    # keep the construction's verdicts.
    m l11_minimised_unread 's/                reveal\(minimised\);\n//' dfa.rs
    # `Dfa::build` asks for a pass, of which nothing is claimed.
    m l12_build_a_pass 's/            pass: false,\n            anchored: false,\n        \};\n        Self::with_mode/            pass: true,\n            anchored: false,\n        };\n        Self::with_mode/' dfa.rs
    # The needs said to cover `^` under `m` without telling the line
    # terminators apart.
    m l13_covers_line_start 's/            Assertion::LineStart => self\.start && self\.line_before,/            Assertion::LineStart => self.start,/' dfa.rs
    # What `is_match` requires, without the DFA against its NFA.
    m l14_wf_unrecognised 's/            Plan::Dfa\(d\) => d\.wf\(\) && d\.recognises\(self\.nfa\),/            Plan::Dfa(d) => d.wf(),/' lib.rs
    # The simulation without its hypothesis on anchoring: tables whose
    # states do not all hold the start instruction, for an NFA that is not
    # anchored at the input's start.
    m l15_anchoring_unasked 's/        needs_cover\(nfa, needs\),\n        unanchored \|\| nfa\.start_anchored\(\),\n/        needs_cover(nfa, needs),\n/' dfa.rs
    # The specification's next state without the start instruction.
    m l16_next_without_start 's/class\)\.union\(self\.extra\),/class),/' dfa.rs
    # An NFA called anchored though the start's closure holds a set where
    # `^` does not hold.
    m l17_anchored_with_sets 's/==> !\(self\.insts\@\[q as int\] is Set\) && !\(self\.insts\@\[q as int\] is Match\)/==> !(self.insts\@[q as int] is Match)/' lang.rs
    # The input's end read as another code point.
    m l18_end_kind_other 's/        end_kind: K_END,/        end_kind: K_OTHER,/' dfa.rs
    # A state that keeps no assertion either.
    m l19_kept_drops_assertions 's/ISet::new\(\|q: Pc\| s\.contains\(q\) && self\.has\(q\) && !\(self\.insts\@\[q as int\] is Split\)\)/ISet::new(|q: Pc| s.contains(q) \&\& self.has(q) \&\& !(self.insts\@[q as int] is Split) \&\& !(self.insts\@[q as int] is Assert))/' lang.rs
    # The threads seeded with the start instruction at the first boundary
    # only, whatever the search.
    m l20_seeds_first_only 's/                if unanchored \{\n                    iset!\[self\.start\]\n                \} else \{\n                    ISet::empty\(\)\n                \},/                ISet::empty(),/' lang.rs
    # An alphabet whose bitmaps may miss a class its set holds.
    m l21_bitmap_one_way 's/(class_bit\(self\.holds\@\[i\], self\.alphabet\.spec_class\(ch\)\)\n                )<==>( #\[trigger\] in_set\(sets\[i\], ch as u32\)\))/$1==>$2/' dfa.rs
    # A closure's new epoch on wrap-around without the stamps cleared: an
    # instruction stamped long ago counts as visited.
    m l22_fresh_wrap_unfilled 's/        if self\.epoch == 0 \{\n            self\.stamp\.fill\(0\);/        if self.epoch == 0 {/' dfa.rs
    # The closure over splits leaves a split's second target unvisited.
    m l23_splits_one_way 's/                    self\.visit\(y\);\n//' dfa.rs
    # A boundary's closure passes the assertions that do not hold.
    m l24_boundary_assert_unheld 's/if holds\(a, before, after\) \{/if !holds(a, before, after) {/' dfa.rs
    # A boundary's closure passes the lookarounds whose bit is clear.
    m l25_boundary_look_bit_clear 's/if bits >> bit & 1 != 0 \{/if bits >> bit \& 1 == 0 {/' dfa.rs
    # A search's closure answers false at the `Match` it pops.
    m l26_search_match_false 's/                        return Ok\(true\);/                        return Ok(false);/' dfa.rs
    # The anchoring test, read left to right, stops at `$` and passes `^`.
    m l27_anchored_wrong_anchor 's/matches!\(a, Assertion::InputStart\)/matches!(a, Assertion::InputEnd)/' dfa.rs
    # The anchoring test passes over a set instruction.
    m l28_anchored_set_passed 's/            Some\(Inst::Set \{ \.\. \} \| Inst::Match\) \| None => return false,/            Some(Inst::Match) | None => return false,\n            Some(Inst::Set { .. }) => {}/' dfa.rs
    # What a closure requires, without the stamps' bound: a new epoch may
    # be a stamp already.
    m l29_wf_without_stamps 's/        &&& stamps_le\(self\.stamp\@, self\.epoch\)\n//' dfa.rs
    # The subset construction sends a class to the dead state where the
    # boundary's closure holds `Match`.
    m l30_accept_to_dead 's/table\.push\(ACCEPT\);/table.push(DEAD);/' dfa.rs
    # A state's move takes the sets that do not hold the class.
    m l31_move_not_holding 's/if holds_c \{/if !holds_c {/' dfa.rs
    # A next state without the start instruction of an unanchored search.
    m l32_no_extra_seed 's/seeds\.extend_from_slice\(extra\);//' dfa.rs
    # A state with instructions taken for the dead state.
    m l33_intern_empty 's/if state\.is_empty\(\) \{/if !state.is_empty() {/' dfa.rs
    # A set instruction given the first set, whatever its own.
    m l34_set_of_zero 's/\*slot = id;/*slot = 0;/' dfa.rs
    # The subsets' claim for an NFA that reads lookarounds, of which the
    # specification's boundary knows nothing.
    m l35_subsets_with_looks 's/&& closer\.nfa\.wf\(\) && closer\.nfa\.no_looks\(\);/\&\& closer.nfa.wf();/' dfa.rs
    # The end-of-input verdict read as before another code point.
    m l36_end_kind_other 's/roles\(kept, end_kind\)/roles(kept, K_OTHER)/' dfa.rs
    # `construct` without the invariant that an NFA with no lookaround
    # gathers none.
    m l37_looks_ungathered 's/            nfa\.no_looks\(\) ==> looks\@\.len\(\) == 0,\n//' dfa.rs
    # A boundary's closure with the kinds before and after swapped.
    m l38_roles_swapped 's/let \(before, after\) = roles\(kept, g\);/let (after, before) = roles(kept, g);/' dfa.rs
    # `Nfa::wf` without the sets' order by index: the set of an instruction
    # numbered past `u32::MAX` is not known to be in order.
    m l39_wf_sets_by_pc_only 's/        &&& forall\|i: int\| 0 <= i < self\.insts\@\.len\(\) ==> #\[trigger\] self\.set_ordered\(i\)\n//' lang.rs
    # The alphabet's refinement renames a split class's pieces outside the
    # set as well as those inside.
    m l40_join_renames_all 's/let c = if inn && r != 0 \{ r \} else \{ c \};/let c = if r != 0 { r } else { c };/' dfa.rs
    # An interval's upper bound cut one code point early.
    m l41_bound_off_by_one 's/points\.push\(hi \+ 1\);/points.push(hi);/' dfa.rs
    # The set's side not flipped at a bound: every piece after the first
    # bound counted inside.
    m l42_merge_stays_inside 's/if b == Some\(p\) \{\n(\s+)cur_in = !cur_in;/if b == Some(p) {\n$1cur_in = true;/' dfa.rs
    # A piece that ends at U+0080 left out of the lookup's table.
    m l43_piece_at_128_unlisted 's/            if hi >= 128 \{/            if hi > 128 {/' dfa.rs
    # A class's bit set in the wrong place of a set's bitmap.
    m l44_bitmap_bit_32 's/\*w \|= 1 << \(c % 64\);/*w |= 1 << (c % 32);/' dfa.rs
    # The line terminators refined only for `^` under `m`, not for `$`.
    m l45_line_after_unrefined 's/if needs\.line_before \|\| needs\.line_after \{\n(\s+#\[cfg\(verus_keep_ghost\)\]\n\s+proof_decl! \{\n\s+let ghost cuts1)/if needs.line_before {\n$1/' dfa.rs
    # A refined partition said to be done without `\b` under `i`'s set a
    # union of classes.
    m l46_done_without_word_i 's/&&& needs\.word_i ==> uniform\(self\.cuts\@, self\.cls\@, set::spec_word_ignore_case\(\)\)/\&\&\& needs.word_i ==> true/' dfa.rs
    # The word characters' constant differing from its specification.
    m l47_word_constant_changed 's/\(0x5F, 0x5F\), \(0x61, 0x7A\)\];/(0x5F, 0x60), (0x61, 0x7A)];/' set.rs
    # The minimised rows keep the old states' numbers.
    m l48_rows_not_renumbered 's/out\.push\(new_id\(t\)\? \| \(t & !mask\)\);/out.push(t);/' dfa.rs
    # The refinement never takes block 1 as a splitter.
    m l49_block_one_no_splitter 's/let \(mut b, mut c\) = \(1u32, 0u32\);/let (mut b, mut c) = (2u32, 0u32);/' dfa.rs
    # The counting sort counts a transition under the state before its
    # target.
    m l50_incoming_miscounted 's/let slot = offs\.get_mut\(usize::from\(h & mask\) \+ 1\)\?;/let slot = offs.get_mut(usize::from(h \& mask))?;/' dfa.rs
    # The first partition takes all the states as one run: states of
    # different verdicts stay together.
    m l51_first_partition_one_run 's/while j < order\.len\(\) && outputs\.get\(order\[j\] as usize\) == o \{/while j < order.len() {/' dfa.rs
    # A split leaves the old set its marked part as well.
    m l52_split_keeps_marked 's/put\(&mut self\.first, s, j\)\?;/put(\&mut self.first, s, f)?;/' dfa.rs
    # A block as a splitter marks transitions by their slot's number, not
    # the transitions into its states.
    m l53_cords_marked_by_slot 's/cords\.mark\(at\(&incoming, j\)\?\)\?;/cords.mark(j)?;/' dfa.rs
    # A cord as a splitter marks its transitions' symbols, not their
    # source states.
    m l54_blocks_marked_by_symbol 's/blocks\.mark\(t \/ k\)\?;/blocks.mark(t % k)?;/' dfa.rs

    # L3 against its NFA (METRICS.md, "P4, L3 against its NFA").
    # The sparse set's test reads a slot past its length: an instruction
    # of an earlier boundary counts as held.
    m l55_set_contains_stale 's/\{ self\.dense\.get\(\.\.self\.len\)\?\.get\(\*i as usize\) \}/{ self.dense.get(*i as usize) }/' pikevm.rs
    # The set adds an instruction without pointing its index at it.
    m l56_set_insert_unindexed 's/        \*back = i;\n/        *back = 0;\n/' pikevm.rs
    # The set adds an instruction it holds.
    m l57_set_insert_held 's/        if self\.contains\(pc\) \{\n            return false;\n        \}\n//' pikevm.rs
    # `\b` decided as `\B`.
    m l58_word_boundary_inverted 's/Assertion::WordBoundary => is_word\(self\.before\) != is_word\(self\.after\),/Assertion::WordBoundary => is_word(self.before) == is_word(self.after),/' pikevm.rs
    # `^` under `m` that holds only at the input's start.
    m l59_line_start_no_terminator 's/Assertion::LineStart => self\.before\.is_none_or\(is_line_terminator\),/Assertion::LineStart => self.before.is_none(),/' pikevm.rs
    # The line terminators without U+2029.
    m l60_line_terminator_no_ps 's/matches!\(c, \x27\\n\x27 \| \x27\\r\x27 \| \x27\\u\{2028\}\x27 \| \x27\\u\{2029\}\x27\)/matches!(c, \x27\\n\x27 | \x27\\r\x27 | \x27\\u{2028}\x27)/' pikevm.rs
    # The word characters without `_`.
    m l61_word_no_underscore 's/Some\(\x27a\x27\.\.=\x27z\x27 \| \x27A\x27\.\.=\x27Z\x27 \| \x270\x27\.\.=\x279\x27 \| \x27_\x27\)/Some(\x27a\x27..=\x27z\x27 | \x27A\x27..=\x27Z\x27 | \x270\x27..=\x279\x27)/' pikevm.rs
    # The word characters under `i` without U+212A.
    m l62_word_i_no_kelvin 's/Some\(\x27\\u\{17F\}\x27 \| \x27\\u\{212A\}\x27\)/Some(\x27\\u{17F}\x27)/' pikevm.rs
    # The rows of a pattern without lookarounds say that every one holds.
    m l63_no_rows_hold 's/(    fn holds\(&self, _index: u32, _at: usize\) -> bool \{\n        )false/${1}true/' pikevm.rs
    # A lookaround's row read at the wrong word.
    m l64_table_wrong_word 's/            \.saturating_add\(at \/ 64\);/            .saturating_add(at \/ 32);/' look.rs
    # A lookaround's bit read inverted.
    m l65_table_bit_inverted 's/\{ \*x >> \(at % 64\) & 1 != 0 \}/{ *x >> (at % 64) \& 1 == 0 }/' look.rs
    # A closure leaves a split's second target out.
    m l66_closure_split_one_way 's/                if set\.insert\(y\) \{\n                    stack\.push\(y\);\n                \}\n//' pikevm.rs
    # A closure passes the assertions that do not hold.
    m l67_closure_assert_unheld 's/if b\.holds\(a\) && set\.insert\(next\) \{/if !b.holds(a) \&\& set.insert(next) {/' pikevm.rs
    # A closure reads a lookaround's row at the first boundary, wherever
    # it is.
    m l68_closure_look_at_zero 's/if rows\.holds\(index, b\.at\) && set\.insert\(next\) \{/if rows.holds(index, 0) \&\& set.insert(next) {/' pikevm.rs
    # A closure that stops at `Match` says it found none.
    m l69_closure_stop_false 's/(                    return )true(;\n                \}\n                matched = true;)/${1}false$2/' pikevm.rs
    # A closure that goes on past `Match` does not say it met it.
    m l70_closure_match_unsaid 's/                matched = true;\n//' pikevm.rs
    # A closure adds a split's first target without expanding it.
    m l71_closure_unexpanded 's/                if set\.insert\(x\) \{\n                    stack\.push\(x\);\n                \}/                set.insert(x);/' pikevm.rs
    # The unanchored search starts a thread at the first boundary only.
    m l72_search_start_first_only 's/        if \(!anchored \|\| index == 0\) && \{\n(            #\[cfg\(verus_keep_ghost\)\]\n            proof_with!\(\n                Tracked\(&mut \*steps\),\n                Ghost\(arrived)/        if index == 0 \&\& {\n$1/' pikevm.rs
    # The step takes the sets that do not hold the code point.
    m l73_search_step_not_holding 's/if set_contains\(nfa\.set\(first, len\), u32::from\(c\)\) && \{/if !set_contains(nfa.set(first, len), u32::from(c)) \&\& {/' pikevm.rs
    # The anchored search gives up while it has threads.
    m l74_search_gives_up 's/if anchored && current\.as_slice\(\)\.is_empty\(\) \{/if anchored \&\& !current.as_slice().is_empty() {/' pikevm.rs
    # The step closes what arrives with the assertions of the boundary
    # before the code point.
    m l75_search_step_old_boundary 's/add_closure::<C, R, true>\(nfa, &mut next, &mut stack, to, nb, rows, count\)/add_closure::<C, R, true>(nfa, \&mut next, \&mut stack, to, b, rows, count)/' pikevm.rs
    # The search forgets the code point before the boundary.
    m l76_search_before_lost 's/        before = Some\(c\);\n        at = after;/        before = None;\n        at = after;/' pikevm.rs
    # The search answers true at the input's end.
    m l77_search_end_true 's/(lemma_search_end\(nfa, text, rows, un, index as nat, current, before, chars\.remaining\(\)\);\n                \}\n            \}\n            return )false;/${1}true;/' pikevm.rs
    # The unanchored run searches anchored.
    m l78_run_rows_anchored 's/    search\(nfa, haystack, rows, false, count\)/    search(nfa, haystack, rows, true, count)/' pikevm.rs
    # The anchored run searches unanchored.
    m l79_run_anchored_unanchored 's/    search\(nfa, haystack, rows, true, count\)/    search(nfa, haystack, rows, false, count)/' pikevm.rs
    # What `is_match` requires, without the NFA's validator where the plan
    # is L3.
    m l80_wf_l3_unvalidated 's/            Plan::Nfa\(_\) => self\.nfa\.wf\(\),\n//' lib.rs
    # `is_match` answers the opposite of L3's verdict.
    m l81_is_match_l3_inverted 's/Plan::Nfa\(_\) => pikevm::is_match\(&self\.nfa, haystack\),/Plan::Nfa(_) => !pikevm::is_match(\&self.nfa, haystack),/' lib.rs
    # L3's passes.
    # A row's bit set at the wrong place of its word.
    m l82_set_bit_wrong_bit 's/        \*w \|= 1 << \(at % 64\);/        *w |= 1 << (at % 32);/' pikevm.rs
    # A pass reads the code points from the wrong end.
    m l83_read_wrong_end 's/    if REV \{\n        chars\.next_back\(\)/    if !REV {\n        chars.next_back()/' pikevm.rs
    # A pass writes a row negated.
    m l84_pass_row_negated 's/        if matched != negative \{\n            set_bit\(out, index\);/        if matched == negative {\n            set_bit(out, index);/' pikevm.rs
    # A pass's step keeps only its last closure's answer.
    m l85_pass_step_forgets 's/                    matched \|= \{\n/                    matched = {\n/' pikevm.rs
    # A pass forgets, at the start instruction's closure, a `Match` that
    # arrived.
    m l86_pass_start_forgets 's/        matched \|= \{\n/        matched = {\n/' pikevm.rs
    # A pass read right to left takes a boundary's neighbours in the
    # order read.
    m l87_pass_boundary_unswapped 's/(            if reverse \{\n                Boundary \{\n                    before: )ahead(,\n                    after: )prev,/${1}prev${2}ahead,/' pikevm.rs
    # A pass read right to left counts its boundaries up.
    m l88_pass_index_up 's/            index\.saturating_sub\(1\)/            index.saturating_add(1)/' pikevm.rs
    # A pass read right to left starts at boundary 0.
    m l89_pass_starts_at_zero 's/    let mut index = if reverse \{ n \} else \{ 0 \};/    let mut index = if reverse { 0 } else { 0 };/' pikevm.rs
    # A lookahead's pass read left to right.
    m l90_pass_wrong_direction 's/pass_over::<C, R, true>\(nfa, haystack\.chars\(\), n, true, negative, rows, out, count\);/pass_over::<C, R, false>(nfa, haystack.chars(), n, false, negative, rows, out, count);/' pikevm.rs
    # A pass carries a boundary's `Match` to the next boundary.
    m l91_pass_match_carried 's/(                crate::trusted::axiom_char_code\(\);\n            \}\n        \}\n)        matched = false;\n/$1/' pikevm.rs
    # The specification's pass starts a thread at its first boundary
    # only.
    m l92_pass_seeds_first_only 's/(                pass_read\(text, rev, \(k - 1\) as nat\),\n            \))\.union\(iset!\[self\.start\]\)/$1/' lang.rs
    # A lookbehind's pass given the opposite polarity.
    m l93_pass_polarity 's/(pass_over::<C, R, false>\(nfa, haystack\.chars\(\), n, false, )negative(, rows, out, count\);)/${1}!negative$2/' pikevm.rs
    # The rows' reader takes a word past the table's end as a set bit: the
    # closure and the word's index stay right, and the answer no longer
    # is the table's specification (`Rows::looks`, as `Table` gives it).
    m l94_table_missing_word_holds 's/        self\.words\.get\(w\)\.is_some_and\(\n/        self.words.get(w).is_none_or(\n/' look.rs
}

# run_controls <rung...>: verifies src/, then each rung's copies, which must
# all fail.
run_controls() {
    fails=0
    expect ok src src/lib.rs "${CRATE[@]}" || fails=1
    d="$OUT/controls.$$"
    mkdir -p "$d"
    rd="$(runner_path "$d")" || exit 1
    for r in "$@"; do "${r}_controls"; done
    for n in $(ls "$d" | sort); do
        expect fail "$n" "$rd/$n/src/lib.rs" "${CRATE[@]}" || fails=1
    done
    echo "copies in $d"
    exit $fails
}

case "${1:-}" in
proof)
    # Every rung: the gate of a merge (PLAN.md, Decisions).
    run_controls p1 p2 p3 p3b p4
    ;;
p1 | p2 | p3 | p3b | p4)
    run_controls "$1"
    ;;
'' | -h | --help)
    sed -n 2,18p "$0"
    exit 2
    ;;
*)
    verus "$@"
    ;;
esac
