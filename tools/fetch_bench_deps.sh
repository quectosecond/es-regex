#!/usr/bin/env bash
# Fetches the benchmark crate's dependencies (PLAN.md, C2, and C3's perex)
# into vendor/bench/, a `cargo vendor`-shaped directory that needs no
# crates.io index at build time (never committed). Run it on the host,
# not in a container:
#
#   tools/fetch_bench_deps.sh
#
# WHAT IS FETCHED (approved by the maintainer, 2026-11-07)
#
#   The engines es-regex is measured against, for measurement and
#   differential testing only, never linked into the engine:
#     regex 1.13.1, regex-automata 0.4.18, regex-syntax 0.8.11,
#     aho-corasick 1.1.5, memchr 2.8.3     the yardstick (`jsonschema`'s
#                                          engine for every pattern that
#                                          needs no backtracking)
#     regex-lite 0.1.9                     the engine es-regex replaces
#     fancy-regex 0.19.2, bit-set 0.8.0,
#     bit-vec 0.8.0                        `jsonschema`'s default engine
#     perex 0.1.18                         an ECMAScript engine, no deps
#     regress 0.12.0                       an ECMAScript engine; its only
#                                          dependency at default features is
#                                          memchr (hashbrown is behind its
#                                          non-default `alloc` feature)
#   The first nine at the versions and checksums json-schema-check's
#   bench/Cargo.lock pins (audited in its bench/README.md: no build script
#   or proc-macro among them); perex and regress at the sparse index's
#   `cksum` for those versions (index.crates.io, read 2026-11-08).
#   Licences: MIT OR Apache-2.0 (the regex crates, regex-lite, bit-set,
#   bit-vec, regress), Unlicense OR MIT (memchr, aho-corasick), MIT
#   (fancy-regex), MIT AND Unicode-3.0 (perex).
#
# A checksum mismatch deletes the file and stops.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in the container." >&2
  exit 1
fi

CRATES_DIR="$PWD/vendor/bench-crates"
VENDOR_DIR="$PWD/vendor/bench"
mkdir -p "$CRATES_DIR"

# name version sha256-of-the-.crate
PINS=$(cat <<'EOF'
regex 1.13.1 f020237b6c8eed93db2e2cb53c00c60a8e1bc73da7d073199a1180401450218d
regex-automata 0.4.18 ad8553b9b26413251cbf30e620595c7a41b3887f03da04579c0e6b0d6a06b4b2
regex-syntax 0.8.11 d6f6ff9a378485b298a5286656da665ba74413d36db0979633275d2e708145d4
aho-corasick 1.1.5 c982642fa9e8606056828ee9a8505737230110bb1099153c79efe865c59d12ba
memchr 2.8.3 cf8baf1c55e62ffcace7a9f06f4bd9cd3f0c4beb022d3b367256b91b87513d98
regex-lite 0.1.9 cab834c73d247e67f4fae452806d17d3c7501756d98c8808d7c9c7aa7d18f973
fancy-regex 0.19.2 d301f5bf187b3c295fce6468d3875037a0bccc5f6b151c63cac2f85babf21912
bit-set 0.8.0 08807e080ed7f9d5433fa9b275196cfc35414f66a0c79d864dc51a0d825231a3
bit-vec 0.8.0 5e764a1d40d510daf35e07be9eb06e75770908c27d411ee6c92109c9840eaaf7
perex 0.1.18 bc3ab87775130bf16e00a4dfff7032755ec762ba5021c7e2db9470b87fd51c1b
regress 0.12.0 32eef8b209c3c1c15dbad02c1f30f9539f00dc7253e0cbcdaae442a50a09d7c1
EOF
)

while read -r name vers sum; do
  [ -n "$name" ] || continue
  f="$CRATES_DIR/$name-$vers.crate"
  if [ -f "$f" ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$sum" ]; then
    echo "have $name $vers" >&2
    continue
  fi
  echo "fetching $name $vers" >&2
  curl -sSfL --max-time 120 -o "$f" \
    "https://static.crates.io/crates/$name/$name-$vers.crate"
  got=$(sha256sum "$f" | cut -d' ' -f1)
  if [ "$got" != "$sum" ]; then
    echo "CHECKSUM MISMATCH for $name $vers: expected $sum, got $got" >&2
    rm -f "$f"
    exit 1
  fi
done <<< "$PINS"

# `files: {}` means cargo checks only the package hash, the one just verified.
rm -rf "$VENDOR_DIR"
mkdir -p "$VENDOR_DIR"
while read -r name vers sum; do
  [ -n "$name" ] || continue
  tar -xzf "$CRATES_DIR/$name-$vers.crate" -C "$VENDOR_DIR"
  printf '{"files":{},"package":"%s"}' "$sum" \
    > "$VENDOR_DIR/$name-$vers/.cargo-checksum.json"
done <<< "$PINS"
echo "vendored into vendor/bench: $(ls "$VENDOR_DIR" | tr '\n' ' ')" >&2
