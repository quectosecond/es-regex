#!/usr/bin/env bash
# Coverage-guided fuzzing of es-regex with libFuzzer (PLAN.md, "Testing";
# fuzz/README.md). Runs on the host; every build and run goes through
# tools/runner.sh: in the container ES_REGEX_CONTAINER names, or on this
# machine, niced, inside the machine lock (LOCK).
#
#   tools/fuzz.sh build  [target...]                  # all targets by default
#   tools/fuzz.sh run    <target> [libFuzzer options...]
#   tools/fuzz.sh replay <target> <file-or-dir>...
#   tools/fuzz.sh tmin   <target> <crash-file> [libFuzzer options...]
#   tools/fuzz.sh cmin   <target>                     # minimise corpus/<target>
#   tools/fuzz.sh seed                                # the starting corpus
#
# Targets: parse differential bound (fuzz/fuzz_targets/).
#
# `run` passes libFuzzer options through after its defaults (a later option
# wins): one job, one worker, a bounded -max_total_time (FUZZ_SECONDS, 60 by
# default), a per-input timeout and a per-target -max_len. Corpus:
# fuzz/corpus/<target>; crashes: fuzz/artifacts/<target>/; logs: fuzz/logs/.
#
# The lock: every build and run takes the machine lock (LOCK, set as
# tools/runner.sh says), one command per hold, with no time limit, so a fuzz
# run never overlaps a timed one. Set FUZZ_NO_LOCK=1 when the caller holds it
# already.
#
# No cargo-fuzz (the maintainer's rule, as in smalti-json). What it would do
# for a build is the RUSTFLAGS below, copied from smalti-json's tools/fuzz.sh,
# which took them from cargo-fuzz 0.13.2, src/project.rs lines 136-152
# (--target, so that the flags skip build scripts; --release with
# line-tables-only debug info) and 177-282 (the flags), for
# `cargo fuzz build -O -a` on x86_64 linux with no sanitizer: es-regex has no
# unsafe code and neither has the harness, so a sanitizer would watch only
# libFuzzer. `-a` (debug assertions) is also set in fuzz/Cargo.toml's release
# profile, with overflow checks. Two cfgs of es-regex's own are added:
# es_regex_reference (the reference matcher) and es_regex_fuzzing (the rungs
# one by one with their step counters, src/fuzzing.rs); a default build sets
# neither.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
# shellcheck source=tools/runner.sh
. "$ROOT/tools/runner.sh"
FUZZ="$ROOT/fuzz"
TRIPLE=x86_64-unknown-linux-gnu
TARGETS="parse differential bound"
SECONDS_DEFAULT="${FUZZ_SECONDS:-60}"

CFGS="--cfg es_regex_reference --cfg es_regex_fuzzing"
FLAGS="-Cpasses=sancov-module"
FLAGS+=" -Cllvm-args=-sanitizer-coverage-level=4"
FLAGS+=" -Cllvm-args=-sanitizer-coverage-inline-8bit-counters"
FLAGS+=" -Cllvm-args=-sanitizer-coverage-pc-table"
FLAGS+=" -Cllvm-args=-sanitizer-coverage-trace-compares"
FLAGS+=" --cfg fuzzing"
FLAGS+=" -Cllvm-args=-simplifycfg-branch-fold-threshold=0"
FLAGS+=" -Cllvm-args=-sanitizer-coverage-stack-depth"
FLAGS+=" -Cdebug-assertions"
FLAGS+=" -Ccodegen-units=1"
# Not from cargo-fuzz: declares the cfg, so that check-cfg does not warn.
FLAGS+=" --check-cfg=cfg(fuzzing)"
FLAGS+=" $CFGS"

die() { echo "fuzz.sh: $*" >&2; exit 1; }

# in_dev <env...> -- <command...>: run through the runner, in fuzz/, niced,
# inside the machine lock.
in_dev() {
  local envs=() dir
  while [ "$1" != "--" ]; do envs+=("$1"); shift; done
  shift
  dir="$(runner_path "$FUZZ")" || exit 1
  runner_cmd "${envs[@]}"
  local lock=(flock "$LOCK")
  [ "${FUZZ_NO_LOCK:-0}" = 1 ] && lock=()
  "${lock[@]}" "${RUN[@]}" bash -lc \
    '[ ! -f "$HOME/.cargo/env" ] || . "$HOME/.cargo/env"; cd "$1"; shift; exec nice -n 19 "$@"' _ "$dir" "$@"
}

check_target() { case " $TARGETS " in *" $1 "*) ;; *) die "unknown target '$1' ($TARGETS)" ;; esac; }
bin() { echo "target/$TRIPLE/release/$1"; }

need_vendor() {
  [ -d "$ROOT/vendor/fuzz/libfuzzer-sys-0.4.13" ] \
    || die "dependencies not vendored; run tools/fetch_fuzz_deps.sh (on the host)"
}

cmd_build() {
  need_vendor
  local bins=()
  for t in "${@:-$TARGETS}"; do
    for tt in $t; do check_target "$tt"; bins+=(--bin "$tt"); done
  done
  in_dev "RUSTFLAGS=$FLAGS" -- cargo build --release --locked --target "$TRIPLE" "${bins[@]}"
}

max_len() {
  case "$1" in parse) echo 4096 ;; *) echo 1024 ;; esac
}

cmd_run() {
  local t="$1"; shift
  check_target "$t"
  [ -x "$FUZZ/$(bin "$t")" ] || die "$(bin "$t") not built; tools/fuzz.sh build $t"
  mkdir -p "$FUZZ/corpus/$t" "$FUZZ/artifacts/$t" "$FUZZ/logs"
  local log; log="logs/$t-$(date +%Y%m%d-%H%M%S).log"
  local opts=(-jobs=1 -workers=1 -max_total_time="$SECONDS_DEFAULT" -timeout=10
    -max_len="$(max_len "$t")" -print_final_stats=1 -dict=regex.dict
    -artifact_prefix="artifacts/$t/")
  local rc=0
  # The full libFuzzer output goes to the log; the terminal gets the summary.
  # Under -jobs the fuzzing process is a child that writes fuzz-<job>.log in
  # fuzz/: appended to the log and removed.
  in_dev -- bash -c 'log="$1"; shift; rm -f fuzz-*.log; "$@" > "$log" 2>&1; rc=$?
    for f in fuzz-*.log; do [ -f "$f" ] && { cat "$f" >> "$log"; rm -f "$f"; }; done
    grep -E "^#[0-9]+[[:space:]]+(INITED|DONE)|^stat::|^==[0-9]+==|^SUMMARY|panicked at|Test unit written|^Done " "$log" | tail -n 40
    exit $rc' \
    _ "$log" "$(bin "$t")" "${opts[@]}" "$@" "corpus/$t" || rc=$?
  echo "log: fuzz/$log (rc=$rc)" >&2
  return "$rc"
}

cmd_replay() {
  local t="$1"; shift
  check_target "$t"
  [ $# -gt 0 ] || die "replay: give files or directories"
  local rel=() p
  for p in "$@"; do rel+=("$(runner_path "$p")") || exit 1; done
  # Each input once, through the same entry point as fuzzing; no mutation.
  in_dev -- bash -c 'b="$1"; shift; find "$@" -type f -print0 | xargs -0 -r -n 500 "$b" -timeout=10 2>&1 | grep -E "^(==|SUMMARY)|panicked" ; exit "${PIPESTATUS[1]}"' \
    _ "$(bin "$t")" "${rel[@]}"
  echo "replay $t: clean" >&2
}

cmd_tmin() {
  local t="$1" crash="$2"; shift 2; check_target "$t"
  local rel; rel="$(runner_path "$crash")" || exit 1
  in_dev -- "$(bin "$t")" -minimize_crash=1 -runs=100000 -timeout=10 \
    -exact_artifact_path="$rel.min" "$@" "$rel" 2>&1 | tail -5
  echo "minimised: $crash.min" >&2
}

cmd_cmin() {
  local t="$1"; check_target "$t"
  local new="corpus/$t.min.$$"
  in_dev -- bash -c 'mkdir -p "$2" && "$1" -merge=1 -timeout=10 -max_len="$4" "$2" "$3" 2>&1 | tail -3' \
    _ "$(bin "$t")" "$new" "corpus/$t" "$(max_len "$t")"
  rm -rf "$FUZZ/corpus/$t.old"
  mv "$FUZZ/corpus/$t" "$FUZZ/corpus/$t.old"
  mv "$FUZZ/$new" "$FUZZ/corpus/$t"
  rm -rf "$FUZZ/corpus/$t.old"
  echo "corpus/$t: $(find "$FUZZ/corpus/$t" -type f | wc -l) files" >&2
}

# The starting corpus: tests/common's generator, test262's harvested u-mode
# patterns and the JSON-Schema-Test-Suite's patterns, written by seedgen
# (fuzz/src/bin/seedgen.rs, built without instrumentation in its own target
# directory), then merged into each target's corpus, keeping what adds
# coverage (-merge=1). Third-party data is not committed, so neither is the
# corpus.
cmd_seed() {
  need_vendor
  for t in $TARGETS; do
    [ -x "$FUZZ/$(bin "$t")" ] || die "build first: tools/fuzz.sh build"
  done
  in_dev "RUSTFLAGS=$CFGS" -- cargo build --release --locked --quiet --bin seedgen \
    --target-dir target-tools
  local raw="corpus/_seed" root
  root="$(runner_path "$ROOT")" || exit 1
  rm -rf "$FUZZ/$raw"
  in_dev -- target-tools/release/seedgen "$root" "$raw"
  for t in $TARGETS; do
    local from=raw; [ "$t" = parse ] && from=parse
    mkdir -p "$FUZZ/corpus/$t"
    in_dev -- bash -c '"$@" 2>&1 | tail -2' _ "$(bin "$t")" -merge=1 -timeout=10 \
      -max_len="$(max_len "$t")" "corpus/$t" "$raw/$from"
  done
  rm -rf "${FUZZ:?}/$raw"
}

case "${1:-}" in
  build) shift; cmd_build "$@" ;;
  run) shift; [ $# -ge 1 ] || die "run <target> [options]"; cmd_run "$@" ;;
  replay) shift; [ $# -ge 2 ] || die "replay <target> <file-or-dir>..."; cmd_replay "$@" ;;
  tmin) shift; [ $# -ge 2 ] || die "tmin <target> <crash>"; cmd_tmin "$@" ;;
  cmin) shift; [ $# -eq 1 ] || die "cmin <target>"; cmd_cmin "$@" ;;
  seed) shift; cmd_seed ;;
  *) sed -n '2,37p' "$0"; exit 2 ;;
esac
