#!/usr/bin/env bash
# The es-regex benchmark (PLAN.md, "Measurement"; bench/README.md), driven
# from the host. Every build and run goes through tools/runner.sh: in the
# container ES_REGEX_CONTAINER names, or on this machine, inside the machine
# lock (LOCK), with no time limit; a build or a check takes it for one
# command, a timed session for the whole session.
#
#   tools/bench.sh build [NAME] [LAYOUT]
#       a timed binary: NAME (three characters; default esb) built under
#       LAYOUT into bench/target/LAYOUT, copied to bench/out/<machine>/
#       NAME-LAYOUT-a with its byte-identical copy NAME-LAYOUT-b (the A/A
#       pair), and a record of the build beside them. Layouts: d16 (the
#       default: the compiler's alignment), f64 (every function aligned to
#       64 bytes), l64 (loops too), n23 and n23f (d16 and f64 under the
#       nightly, the next compiler; unscored), and npi, a diagnostic: d16
#       linked as a non-PIE executable, its code at one fixed address in
#       every process while the heap and stacks stay randomised (METRICS.md,
#       round 1; never a scored layout).
#   tools/bench.sh tools
#       the check binary (es-regex's reference matcher compiled in) and
#       `tables`, into bench/target/check: never timed
#   tools/bench.sh workload
#       data/bench/workload.txt, from json-schema-check's checkout beside
#       this one (JSC to name another), which only this command needs
#   tools/bench.sh check
#       the verdict check (every engine against es-regex, es-regex against
#       V8 through tools/node_oracle.mjs and against its reference matcher):
#       data/bench/exclusions.txt, the report in data/bench/check.txt
#   tools/bench.sh session SESSION RUNS BINARY...
#       a timed session into bench/out/<machine>/SESSION/: RUNS runs, each
#       running every BINARY once, in turn, the order reversed on even runs
#   tools/bench.sh smoke [BINARY]
#       a few seconds of the timing loop on a few patterns, to see that it
#       works: printed, never recorded, not a measurement
#   tools/bench.sh tables ARGS...
#       bench/target/check/release/tables ARGS, in bench/out/<machine>/
#
# A session's knobs, the same for every process of it, and recorded in each
# file (sessions are compared only with sessions of the same knobs):
#   MODE=match|compile    is_match rows (default) or compilation rows
#   ENGINES=es,regex,...  default every engine but es2 (bench/src/engines.rs)
#   SETS=tuning,...       default tuning,heldout,lookaround
#   SAMPLES, WARMUP, TARGET_US   default 5, 1, 1000: many short processes
#                         rather than a few long ones, with RUNS at least 12
#                         (METRICS.md, round 1, Decision 2026-11-08)
# and its machine: MACHINE (default zen3), BENCH_CPU (the core it is pinned
# to, default 4, smalti-json's), QUIET_LOAD and QUIET_WAIT (wait before each
# process until the one-minute load is below 1.5, for at most 1800 s), and
# SESSION_MAX (default 3600 s: no process starts that the longest one so far
# says would end past it). Each process runs under `env -i` with one fixed
# environment, through a name and arguments of fixed length (smalti-json's
# rules: both move stack addresses), at the default priority.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
# shellcheck source=tools/runner.sh
. "$ROOT/tools/runner.sh"
JSC="${JSC:-$(dirname "$ROOT")/json-schema-check}"
MACHINE="${MACHINE:-zen3}"
OUT="$ROOT/bench/out/$MACHINE"
CHECK_BIN="target/check/release"

die() { echo "bench.sh: $*" >&2; exit 1; }

# in_dev <env...> -- <command...>: one command through the runner, in
# bench/, inside the machine lock, with the toolchain on PATH.
in_dev() {
  local envs=() dir
  while [ "$1" != "--" ]; do envs+=("$1"); shift; done
  shift
  dir="$(runner_path "$ROOT/bench")" || exit 1
  runner_cmd "${envs[@]}"
  flock "$LOCK" "${RUN[@]}" bash -lc \
    '[ ! -f "$HOME/.cargo/env" ] || . "$HOME/.cargo/env"; cd "$1"; shift; exec "$@"' _ "$dir" "$@"
}

rev() { # repository: its HEAD, +dirty if its tracked files differ from it
  local c d
  c=$(git -C "$1" --no-optional-locks rev-parse --short=12 HEAD 2>/dev/null) || { echo unknown; return; }
  d=$(git -C "$1" --no-optional-locks status --porcelain --untracked-files=no 2>/dev/null | head -c1)
  echo "$c${d:++dirty}"
}

cmd_build() {
  local name="${1:-esb}" layout="${2:-d16}" flags="" toolchain=""
  [ "${#name}" = 3 ] || die "NAME is three characters (the binaries' names have one length)"
  case "$layout" in
    d16) ;;
    f64) flags="-C llvm-args=-align-all-functions=6" ;;
    l64) flags="-C llvm-args=-align-loops=64" ;;
    n23) toolchain=nightly ;;
    n23f) toolchain=nightly; flags="-C llvm-args=-align-all-functions=6" ;;
    npi) flags="-C relocation-model=static" ;;
    *) die "LAYOUT is d16, f64, l64, n23, n23f or npi" ;;
  esac
  local envs=("RUSTFLAGS=$flags")
  [ -n "$toolchain" ] && envs+=("RUSTUP_TOOLCHAIN=$toolchain")
  in_dev "${envs[@]}" -- bash -c 'cargo build --release --locked --bin es-regex-bench \
    --target-dir "target/$1" && rustc --version > "target/$1/rustc-version.txt"' _ "$layout"
  local rustc
  rustc=$(cat "$ROOT/bench/target/$layout/rustc-version.txt")
  mkdir -p "$OUT"
  local bin="$name-$layout"
  cp "$ROOT/bench/target/$layout/release/es-regex-bench" "$OUT/$bin-a"
  cp "$ROOT/bench/target/$layout/release/es-regex-bench" "$OUT/$bin-b"
  {
    echo "built $(date -u +%FT%TZ): $bin-a and its copy $bin-b"
    echo "layout: $layout"
    echo "rustc: $rustc"
    echo "RUSTFLAGS: \"$flags\""
    echo "RUSTUP_TOOLCHAIN: \"$toolchain\""
    echo "es-regex: $(rev "$ROOT")"
    echo "md5: $(md5sum < "$OUT/$bin-a" | cut -c1-12)"
  } > "$OUT/build-$bin.txt"
  cat "$OUT/build-$bin.txt"
}

cmd_tools() {
  in_dev "RUSTFLAGS=--cfg es_regex_reference" -- \
    cargo build --release --locked --target-dir target/check
}

need_tools() {
  [ -x "$ROOT/bench/$CHECK_BIN/es-regex-bench" ] || die "no check binary: tools/bench.sh tools"
}

cmd_workload() {
  need_tools
  [ -d "$JSC/data/bench" ] || die "no $JSC/data/bench (json-schema-check's tools/fetch_bench_data.sh)"
  mkdir -p "$ROOT/data/bench"
  local cjsc
  cjsc="$(runner_path "$JSC")" || exit 1
  in_dev -- "$CHECK_BIN/es-regex-bench" workload "$cjsc" ../data/bench/workload.txt
}

cmd_check() {
  need_tools
  [ -f "$ROOT/data/bench/workload.txt" ] || die "no data/bench/workload.txt: tools/bench.sh workload"
  in_dev -- bash -c "$CHECK_BIN/es-regex-bench check ../data/bench/workload.txt \
    ../data/bench/exclusions.txt --node ../tools/node_oracle.mjs --reference \
    > ../data/bench/check.txt"
  sed -n '1,/^every exclusion/p' "$ROOT/data/bench/check.txt"
  echo "(the full report, every exclusion listed: data/bench/check.txt)"
}

# The inner loop of a session, run by bash through the runner while this
# script holds the lock: $1 session dir, $2 runs, $3 the binary's command
# (run or compile), $4 the files' label (match or compile), $5 cpu,
# $6 engines, $7 sets, $8 samples, $9 warmup, ${10} target_us,
# ${11} session_max, ${12} quiet_load, ${13} quiet_wait, then the binaries.
SESSION_LOOP='
set -euo pipefail
session=$1 runs=$2 cmd=$3 label=$4 cpu=$5 engines=$6 sets=$7 samples=$8 warmup=$9
target=${10} smax=${11} qload=${12} qwait=${13}
shift 13
mkdir -p "$session"
pin=()
if taskset -c "$cpu" true 2>/dev/null; then pin=(taskset -c "$cpu"); else
  echo "taskset is not allowed here: the processes run unpinned" >&2; fi
wait_quiet() {
  local waited=0 l
  while :; do
    l=$(cut -d" " -f1 /proc/loadavg)
    if awk -v l="$l" -v m="$qload" "BEGIN { exit !(l < m) }"; then
      [ "$waited" -gt 0 ] && echo "quiet after ${waited}s (load $l)" >&2
      return 0
    fi
    if [ "$waited" -ge "$qwait" ]; then
      echo "machine not quiet: load $l >= $qload after ${waited}s; stopping" >&2
      exit 3
    fi
    [ "$waited" -eq 0 ] && echo "waiting for a quiet machine (load $l >= $qload)..." >&2
    sleep 15
    waited=$((waited + 15))
  done
}
start=$(date +%s) longest=0
for run in $(seq 1 "$runs"); do
  bins=("$@")
  if [ $((run % 2)) = 0 ]; then
    rev=(); for ((i=${#bins[@]}-1; i>=0; i--)); do rev+=("${bins[i]}"); done; bins=("${rev[@]}")
  fi
  for b in "${bins[@]}"; do
    elapsed=$(( $(date +%s) - start ))
    if [ $((elapsed + longest)) -gt "$smax" ]; then
      echo "stopping before run $run of $b: ${elapsed}s spent, the longest process took ${longest}s, the cap is ${smax}s" >&2
      exit 4
    fi
    wait_quiet
    t=$(date +%s)
    log="$session/$label.$b.$run.txt"
    {
      echo "# load $(cut -d" " -f1-3 /proc/loadavg) cpu $cpu${pin[*]:+ pinned} nice $(nice) $(date -u +%FT%TZ) binary $b run $run"
      env -i PATH=/usr/bin:/bin LANG=C "${pin[@]}" "./$b" "$cmd" \
        ../../../data/bench/workload.txt ../../../data/bench/exclusions.txt \
        --engines "$engines" --sets "$sets" \
        --samples "$samples" --warmup "$warmup" --target-us "$target"
    } > "$log"
    d=$(( $(date +%s) - t )); [ "$d" -gt "$longest" ] && longest=$d
    echo "$log (${d}s)" >&2
  done
done
echo "session done in $(( $(date +%s) - start ))s" >&2
'

cmd_session() {
  [ $# -ge 3 ] || die "session SESSION RUNS BINARY..."
  local session=$1 runs=$2; shift 2
  local label="${MODE:-match}" cmd
  case "$label" in match) cmd=run ;; compile) cmd=compile ;; *) die "MODE is match or compile" ;; esac
  for b in "$@"; do
    [ -x "$OUT/$b" ] || die "no $OUT/$b: tools/bench.sh build"
    [ "${#b}" = "${#1}" ] || die "the binaries' names differ in length"
  done
  [ -f "$ROOT/data/bench/exclusions.txt" ] || die "no data/bench/exclusions.txt: tools/bench.sh check"
  mkdir -p "$OUT/$session"
  runner_cmd -w "$OUT"
  flock "$LOCK" "${RUN[@]}" bash -c "$SESSION_LOOP" _ \
    "$session" "$runs" "$cmd" "$label" "${BENCH_CPU:-4}" \
    "${ENGINES:-es,regex,lite,jsc,fancy,regress,perex}" "${SETS:-tuning,heldout,lookaround}" \
    "${SAMPLES:-5}" "${WARMUP:-1}" "${TARGET_US:-1000}" "${SESSION_MAX:-3600}" \
    "${QUIET_LOAD:-1.5}" "${QUIET_WAIT:-1800}" "$@"
}

cmd_smoke() {
  local b="${1:-esb-d16-a}"
  [ -x "$OUT/$b" ] || die "no $OUT/$b: tools/bench.sh build"
  [ -f "$ROOT/data/bench/exclusions.txt" ] || die "no data/bench/exclusions.txt: tools/bench.sh check"
  echo "# A functional check of the timing loop: a few patterns, short samples."
  echo "# NOT A MEASUREMENT: nothing here is recorded or comparable."
  in_dev -- bash -c "cd out/$MACHINE && ./$b run ../../../data/bench/workload.txt \
    ../../../data/bench/exclusions.txt --limit 3 --samples 3 --warmup 1 --target-us 200"
}

cmd_tables() {
  need_tools
  mkdir -p "$OUT"
  in_dev -- bash -c 'cd "out/$1" && exec "../../$2/tables" "${@:3}"' _ "$MACHINE" "$CHECK_BIN" "$@"
}

[ $# -ge 1 ] || { sed -n '2,36p' "$0" >&2; exit 2; }
cmd=$1; shift
case "$cmd" in
  build) cmd_build "$@" ;;
  tools) cmd_tools ;;
  workload) cmd_workload ;;
  check) cmd_check ;;
  session) cmd_session "$@" ;;
  smoke) cmd_smoke "$@" ;;
  tables) cmd_tables "$@" ;;
  *) sed -n '2,36p' "$0" >&2; exit 2 ;;
esac
