#!/usr/bin/env bash
# Node.js 22.22.2, the out-of-process ECMAScript oracle of the differential
# tests (PLAN.md, D4). This is one way to install it: Fedora 43's build,
# downloaded on the host and installed offline into a Fedora 43 build
# container, which needs no network of its own. Any Node.js 22.22.2 on PATH
# serves the tests as well.
#
#   tools/fetch_node.sh            # download, on the host, not in a container
#   tools/fetch_node.sh install    # into the container ES_REGEX_CONTAINER
#                                  #   names (tools/runner.sh), offline
#
# WHAT IS FETCHED (approved by the maintainer, 2026-11-07; the pin moved to
# 22.22.2 by the maintainer, 2026-11-30; PLAN.md, "Node.js (D4), the
# oracle's pin")
#
#   Fedora 43 rpms, resolved in a Fedora 43 container from its cached metadata
#   with weak dependencies off: from the updates repository,
#     nodejs-22.22.2-2.fc43.x86_64.rpm, nodejs-libs-22.22.2-2.fc43.x86_64.rpm,
#   and from the release, c-ares-1.34.5-2.fc43.x86_64.rpm. The updates
#   repository drops a build once a newer one replaces it; a re-fetch that
#   finds the file gone fails, and the pin then moves again or the build
#   is taken from Fedora's build system and checked the same way.
#   Licences: Node.js MIT (with V8's BSD-style licence and its bundled
#   components'), c-ares MIT.
#
# Each rpm is checked against the sha256 below (taken at the first fetch,
# after `rpm -K` verified its Fedora 43 signature); a mismatch deletes it and
# stops. `install` checks the signatures again in the container (`rpm -K`)
# and installs with `dnf -C`, which resolves from the cached metadata and
# downloads nothing.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
# shellcheck source=tools/runner.sh
. "$ROOT/tools/runner.sh"
OUT="$ROOT/data/node"

FEDORA=https://dl.fedoraproject.org/pub/fedora/linux
# path-under-$FEDORA sha256 (or "unpinned" before the first fetch)
RPMS=$(cat <<'RPMS_EOF'
updates/43/Everything/x86_64/Packages/n/nodejs-22.22.2-2.fc43.x86_64.rpm 08b049e6e0532ec7fd06e0c95f7984ddba19b25e9711920a196b24cceffbfcb4
updates/43/Everything/x86_64/Packages/n/nodejs-libs-22.22.2-2.fc43.x86_64.rpm 6da028625b1b7a106ca77613a005b5aca11b7ff88961d23d8e442c48d9787c21
releases/43/Everything/x86_64/os/Packages/c/c-ares-1.34.5-2.fc43.x86_64.rpm 0c6d9aa7cbdda1b47b20ace1c17a4adfb345e8a7b8281838d065baa100edce5c
RPMS_EOF
)

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in the container." >&2
  exit 1
fi

if [ "${1:-}" = install ]; then
  if [ -z "${ES_REGEX_CONTAINER:-}" ]; then
    echo "fetch_node.sh: install needs ES_REGEX_CONTAINER, the name of the" \
      "Fedora 43 container to install into; it never installs on this machine" >&2
    exit 1
  fi
  [ -d "$OUT" ] || { echo "fetch_node.sh: no data/node: run tools/fetch_node.sh first" >&2; exit 1; }
  COUT="$(runner_path "$OUT")"
  runner_cmd
  "${RUN[@]}" bash -c "cd '$COUT' && rpm -K ./*.rpm" | tee "$OUT/rpm-K.txt"
  if grep -v -E ': digests signatures OK$' "$OUT/rpm-K.txt" | grep -q .; then
    echo "a signature did not verify; nothing installed" >&2
    exit 1
  fi
  "${RUN[@]}" bash -c "cd '$COUT' && dnf -C -y --setopt=install_weak_deps=False install ./*.rpm"
  "${RUN[@]}" bash -lc 'node --version'
  exit 0
fi

mkdir -p "$OUT"
unpinned=0
while read -r path sum; do
  [ -n "$path" ] || continue
  f="$OUT/$(basename "$path")"
  if [ -f "$f" ] && [ "$sum" != unpinned ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$sum" ]; then
    echo "have $(basename "$path")" >&2
    continue
  fi
  [ -f "$f" ] || { echo "fetching $(basename "$path")" >&2; curl -sSfL --max-time 900 -o "$f" "$FEDORA/$path"; }
  got=$(sha256sum "$f" | cut -d' ' -f1)
  if [ "$sum" = unpinned ]; then
    echo "unpinned: $(basename "$path") $got $(stat -c %s "$f")" >&2
    unpinned=1
  elif [ "$got" != "$sum" ]; then
    echo "CHECKSUM MISMATCH for $(basename "$path"): expected $sum, got $got" >&2
    rm -f "$f"
    exit 1
  fi
done <<< "$RPMS"
if [ "$unpinned" = 1 ]; then
  echo "verify them with rpm -K in the container, then pin their sha256s here" >&2
  exit 3
fi
echo "the rpms in data/node; now: tools/fetch_node.sh install" >&2
