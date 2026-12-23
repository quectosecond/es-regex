#!/usr/bin/env bash
# Fetches test262's RegExp tests into data/test262/ (never committed). Run it
# on the host, not in a container:
#
#   tools/fetch_test262.sh
#
# WHAT IS FETCHED (approved by the maintainer, 2026-11-07; PLAN.md, D1)
#
#   test262 (github.com/tc39/test262) at commit
#     e4fbf57745c6aae3d1f12f181ecef78b1665d812 (main, 2026-11-06), whose
#     generated property-escape tests state "Unicode v17.0.0", the version
#     the engine's tables are pinned to (PLAN.md, "Unicode data"). GitHub's
#     tarball of that commit, kept in data/download/; only these are
#     extracted: test/built-ins/RegExp, test/language/literals/regexp,
#     test/annexB/built-ins/RegExp, harness/, LICENSE.
#     Licence: BSD-3-Clause ("Ecma International", LICENSE in the tarball).
#
# The tarball is checked against the sha256 below; a mismatch deletes it and
# stops. TEST262_SHA256=unpinned (only on the first fetch, before a pin
# exists) prints the hash and stops without extracting. GitHub generates
# tarballs on demand, so if it ever changes how it builds them the hash
# moves: check the new tarball's contents against the commit before changing
# the pin.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in the container." >&2
  exit 1
fi

TEST262_COMMIT=e4fbf57745c6aae3d1f12f181ecef78b1665d812
TEST262_SHA256=01b5c93c8960a549375fd9d8085d06aadcc96cd29cf6bc137eff32ac98d592eb

mkdir -p data/download
tarball="data/download/test262-$TEST262_COMMIT.tar.gz"
have=""
[ -f "$tarball" ] && have=$(sha256sum "$tarball" | cut -d' ' -f1)
if [ -n "$have" ] && [ "$have" = "$TEST262_SHA256" ]; then
  echo "have the test262 tarball" >&2
else
  if [ -z "$have" ]; then
    echo "fetching test262 $TEST262_COMMIT" >&2
    curl -sSfL --max-time 900 -o "$tarball" \
      "https://codeload.github.com/tc39/test262/tar.gz/$TEST262_COMMIT"
    have=$(sha256sum "$tarball" | cut -d' ' -f1)
  fi
  if [ "$TEST262_SHA256" = unpinned ]; then
    echo "unpinned: $tarball has sha256 $have ($(stat -c %s "$tarball") bytes)" >&2
    echo "check its contents, then pin TEST262_SHA256 in this script" >&2
    exit 3
  fi
  if [ "$have" != "$TEST262_SHA256" ]; then
    echo "CHECKSUM MISMATCH for $tarball: expected $TEST262_SHA256, got $have" >&2
    rm -f "$tarball"
    exit 1
  fi
fi

rm -rf data/test262
mkdir -p data/test262
tar -xzf "$tarball" -C data/test262 --strip-components=1 --wildcards \
  '*/test/built-ins/RegExp/*' \
  '*/test/language/literals/regexp/*' \
  '*/test/annexB/built-ins/RegExp/*' \
  '*/harness/*' \
  '*/LICENSE'
echo "$TEST262_COMMIT" > data/test262/COMMIT
echo "test262's RegExp tests in data/test262 ($(find data/test262 -type f | wc -l) files)" >&2
