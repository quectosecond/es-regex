#!/usr/bin/env bash
# Fetches the fuzz crate's dependencies (PLAN.md, C1) into vendor/fuzz/, a
# `cargo vendor`-shaped directory that needs no crates.io index at build time
# (never committed). Run it on the host, not in a container:
#
#   tools/fetch_fuzz_deps.sh
#
# WHAT IS FETCHED (approved by the maintainer, 2026-11-07)
#
#   libfuzzer-sys only, no cargo-fuzz, the tree smalti-json's fuzz/ locks and
#   runs (its fuzz/fetch_deps.sh says how each version was resolved from the
#   sparse index, jobserver held at 0.1.32 to keep getrandom out):
#
#   libfuzzer-sys 0.4.13   build script: compiles the libFuzzer C++ it bundles
#   arbitrary 1.5.0        no deps, no build script (`derive` stays off)
#   cc 1.8.0               libfuzzer-sys's build-dependency; no build script
#   find-msvc-tools 0.1.14 cc's, used only for MSVC targets
#   jobserver 0.1.32       cc's `parallel` feature; no build script
#   libc 0.2.190           jobserver and cc on unix; build script (cfg probing)
#   shlex 2.0.1            cc's; no deps, no build script
#
# The checksums are the sparse index's `cksum` fields, as smalti-json pins
# them; a mismatch deletes the file and stops.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in the container." >&2
  exit 1
fi

CRATES_DIR="$PWD/vendor/fuzz-crates"
VENDOR_DIR="$PWD/vendor/fuzz"
mkdir -p "$CRATES_DIR"

# name version sha256-of-the-.crate
PINS=$(cat <<'EOF'
libfuzzer-sys 0.4.13 a9fd2f41a1cba099f79a0b6b6c35656cf7c03351a7bae8ff0f28f25270f929d2
arbitrary 1.5.0 3bc62ac97cc33321f50863d514c3bc38a453947a8f9e781137e47c7401020aed
cc 1.8.0 6651c9ed80effdc7db0ff72512157f901af5e3549e341e24b1dd4887d836d838
find-msvc-tools 0.1.14 aedcfb3409746eddb02b9e19ebda1c3394f759a152e48ee875a0844d1b955484
jobserver 0.1.32 48d1dbcbbeb6a7fec7e059840aa538bd62aaccf972c7346c4d9d2059312853d0
libc 0.2.190 ce5d3ddc6d3fa000eb1536d85e147bfe31aacaba692ed6a876f95cb7c855be78
shlex 2.0.1 f8fadd59c855ef2080decdef8ff161eb6661b86933c9d82e5ba29dc602a55aba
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
echo "vendored into vendor/fuzz: $(ls "$VENDOR_DIR" | tr '\n' ' ')" >&2
