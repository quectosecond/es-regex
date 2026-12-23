#!/usr/bin/env bash
# Fetches the JSON-Schema-Test-Suite into data/suite/ (never committed), for
# its pattern tests. Run it on the host, not in a container:
#
#   tools/fetch_suite.sh
#
# WHAT IS FETCHED (approved by the maintainer, 2026-11-07; PLAN.md, D3)
#
#   JSON-Schema-Test-Suite (github.com/json-schema-org/JSON-Schema-Test-Suite)
#     at commit 245a45abc90190c0bff04d97e6d2b541b4bb9f12 (main, 2026-11-03),
#     the commit and checksum json-schema-check pins, as GitHub's tarball of
#     that commit. Licence: MIT ("Copyright (c) 2012 Julian Berman", LICENSE
#     in the tarball).
#
# The tarball is checked against the sha256 below; a mismatch deletes it and
# stops.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in the container." >&2
  exit 1
fi

SUITE_COMMIT=245a45abc90190c0bff04d97e6d2b541b4bb9f12
SUITE_SHA256=b60bdf58fd414e9b86c8be70b03e3b2d596b8bc3bc822a2083d86041cea4b20e

mkdir -p data/download
tarball="data/download/suite-$SUITE_COMMIT.tar.gz"
if [ -f "$tarball" ] && [ "$(sha256sum "$tarball" | cut -d' ' -f1)" = "$SUITE_SHA256" ]; then
  echo "have the suite tarball" >&2
else
  echo "fetching JSON-Schema-Test-Suite $SUITE_COMMIT" >&2
  curl -sSfL --max-time 300 -o "$tarball" \
    "https://codeload.github.com/json-schema-org/JSON-Schema-Test-Suite/tar.gz/$SUITE_COMMIT"
  got=$(sha256sum "$tarball" | cut -d' ' -f1)
  if [ "$got" != "$SUITE_SHA256" ]; then
    echo "CHECKSUM MISMATCH for $tarball: expected $SUITE_SHA256, got $got" >&2
    rm -f "$tarball"
    exit 1
  fi
fi
rm -rf data/suite
mkdir -p data/suite
tar -xzf "$tarball" -C data/suite --strip-components=1
echo "$SUITE_COMMIT" > data/suite/COMMIT
echo "the suite in data/suite" >&2
