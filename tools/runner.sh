# shellcheck shell=bash
# Where the tools' builds and processes run. Sourced, not run, by
# tools/bench.sh, tools/fuzz.sh, tools/verus.sh and tools/fetch_node.sh.
# Every variable is optional:
#
#   ES_REGEX_CONTAINER  the name of a podman container in which every build
#                       and process runs (`podman exec`; the container must
#                       exist, and is started if it is stopped). Unset or
#                       empty: they run directly on this machine.
#   ES_REGEX_MOUNT      HOST_DIR:CONTAINER_DIR, the directory the container
#                       mounts and where it appears inside it. HOST_DIR is
#                       resolved physically (symbolic links followed) before
#                       a path is compared with it; a path outside it is an
#                       error. Unset: a path is the same inside and outside.
#                       Read only when ES_REGEX_CONTAINER is set.
#   LOCK                the machine lock: a file that every build, run and
#                       timed session holds with flock(1), one command per
#                       hold, so that none of them overlaps a timed run.
#                       Default: bench/out/machine.lock in the repository's
#                       main checkout (from a worktree too), its directory
#                       created.
#
# They may also be set in tools/runner.local, an untracked file (below).
#
# For example, with the checkout under ~/src, which the container `build`
# mounts at /src:
#
#   ES_REGEX_CONTAINER=build ES_REGEX_MOUNT="$HOME/src:/src" tools/fuzz.sh build
#
# It provides:
#
#   runner_path PATH
#       prints PATH, a path on this machine, as the runner sees it
#   runner_cmd [-w DIR] [VAR=value...]
#       fills the array RUN with the prefix that runs a command there, in
#       DIR (a path on this machine) with the variables set; the caller runs
#       `flock "$LOCK" "${RUN[@]}" bash -lc '...'` (an array, because
#       flock(1) runs a program, not a shell function)
#
# The tools' commands load rustup's $HOME/.cargo/env where that file exists
# ($HOME as the runner sees it); otherwise the toolchain on PATH serves.

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  echo "runner.sh is sourced by the tools, not run" >&2
  exit 2
fi

runner_die() { echo "${0##*/}: $*" >&2; exit 1; }

# The repository's main checkout: the directory above the git directory that
# every worktree shares, or this checkout's own root outside git.
_runner_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
if _runner_git="$(git -C "$_runner_root" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)"; then
  _runner_main="$(cd "$_runner_git/.." && pwd -P)"
else
  _runner_main="$_runner_root"
fi
# A machine's own settings, untracked (`.gitignore`): `tools/runner.local` in
# the main checkout, a shell file that sets the variables above. Variables
# already set in the environment take precedence over it.
if [ -f "$_runner_main/tools/runner.local" ]; then
  _runner_env_container="${ES_REGEX_CONTAINER-}" _runner_env_mount="${ES_REGEX_MOUNT-}" _runner_env_lock="${LOCK-}"
  # shellcheck source=/dev/null
  . "$_runner_main/tools/runner.local"
  [ -z "$_runner_env_container" ] || ES_REGEX_CONTAINER="$_runner_env_container"
  [ -z "$_runner_env_mount" ] || ES_REGEX_MOUNT="$_runner_env_mount"
  [ -z "$_runner_env_lock" ] || LOCK="$_runner_env_lock"
fi
if [ -z "${LOCK:-}" ]; then
  LOCK="$_runner_main/bench/out/machine.lock"
  mkdir -p "${LOCK%/*}"
fi

RUN=()

runner_path() {
  local p="$1" abs host inside
  if [ -d "$p" ]; then
    abs="$(CDPATH='' cd -P -- "$p" && pwd -P)" || exit 1
  else
    abs="$(CDPATH='' cd -P -- "$(dirname -- "$p")" 2>/dev/null && pwd -P)" \
      || runner_die "no directory $(dirname -- "$p"), for $p"
    abs="${abs%/}/$(basename -- "$p")"
  fi
  if [ -z "${ES_REGEX_CONTAINER:-}" ] || [ -z "${ES_REGEX_MOUNT:-}" ]; then
    printf '%s\n' "$abs"
    return 0
  fi
  case "$ES_REGEX_MOUNT" in
    ?*:?*) ;;
    *) runner_die "ES_REGEX_MOUNT is HOST_DIR:CONTAINER_DIR, not '$ES_REGEX_MOUNT'" ;;
  esac
  host="${ES_REGEX_MOUNT%%:*}"
  inside="${ES_REGEX_MOUNT#*:}"
  host="$(CDPATH='' cd -P -- "$host" 2>/dev/null && pwd -P)" \
    || runner_die "no directory ${ES_REGEX_MOUNT%%:*} (ES_REGEX_MOUNT)"
  host="${host%/}"
  inside="${inside%/}"
  case "$abs" in
    "$host") printf '%s\n' "${inside:-/}" ;;
    "$host"/*) printf '%s\n' "$inside/${abs#"$host"/}" ;;
    *) runner_die "$abs is outside ${ES_REGEX_MOUNT%%:*}, the directory the container mounts (ES_REGEX_MOUNT)" ;;
  esac
}

runner_cmd() {
  local dir="" w e
  if [ "${1:-}" = -w ]; then
    dir="$2"
    shift 2
  fi
  if [ -z "${ES_REGEX_CONTAINER:-}" ]; then
    RUN=(env)
    [ -z "$dir" ] || RUN+=(-C "$dir")
    RUN+=("$@")
    return 0
  fi
  command -v podman >/dev/null || runner_die "ES_REGEX_CONTAINER is set and podman is not installed"
  podman container exists "$ES_REGEX_CONTAINER" \
    || runner_die "no podman container named $ES_REGEX_CONTAINER (ES_REGEX_CONTAINER)"
  podman start "$ES_REGEX_CONTAINER" >/dev/null 2>&1 || true
  RUN=(podman exec)
  if [ -n "$dir" ]; then
    w="$(runner_path "$dir")" || exit 1
    RUN+=(-w "$w")
  fi
  for e in "$@"; do RUN+=(-e "$e"); done
  RUN+=("$ES_REGEX_CONTAINER")
}
