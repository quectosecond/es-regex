#!/usr/bin/env bash
# Fetches the text of ECMA-262, 2026 edition, that the engine implements into
# data/spec/ (never committed): the parser's grammar and early errors and the
# reference matcher are transcribed from it, not from memory. Run it on the
# host, not in a container:
#
#   tools/fetch_spec.sh
#
# WHAT IS FETCHED (the maintainer's approved reading material, PLAN.md D5,
# 2026-11-07)
#
#   ECMAScript 2026 (the 17th edition, June 2026) as tc39.es publishes the
#   edition, multipage: text-processing.html (chapter 22, String and RegExp,
#   with §22.2's grammar, early errors and pattern semantics) and
#   additional-ecmascript-features-for-web-browsers.html (Annex B, whose
#   B.1.2 lists the syntax valid only without the `u` flag).
#   copyright-and-software-license.html (Ecma's copyright notice and
#   licence, whose terms THIRD-PARTY-NOTICES.md reproduces for the steps
#   src/reference.rs transcribes; added 2026-12-04, the maintainer's
#   approval, and pinned that day).
#   Licence: Ecma International's copyright and its alternative copyright
#   licence, as the last page states. The pages are read locally and not
#   redistributed; what the repository copies from them (the steps
#   src/reference.rs quotes, the early-error rules src/parse.rs quotes) is
#   under that licence, whose notice and disclaimers THIRD-PARTY-NOTICES.md
#   reproduces from the pinned copy, with the statement it asks for at the
#   head of src/reference.rs and the end of src/parse.rs.
#
# The pages are generated, so the pins below are of the copies fetched on
# the date given; a mismatch deletes the file and stops (if tc39.es ever
# regenerates the edition's pages, compare the text before moving a pin).
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in a container." >&2
  exit 1
fi

BASE=https://tc39.es/ecma262/2026/multipage
# page sha256 (pinned on the date in PINNED_ON)
PINNED_ON=2026-11-07
PAGES=$(cat <<'PAGES_EOF'
text-processing.html 4029356521e47af8e7baeeebf5e224e1447e9480733e579352b250ed565f05ff
additional-ecmascript-features-for-web-browsers.html 9eba508ad72a80f151fc3e904cba50a7805f01f788683161928ea3ffaead631c
copyright-and-software-license.html cf7102c0e9d8f78a7d3549e989574fe96c7ecce55ff964cb665e44cad9dab854
PAGES_EOF
)

dir=data/spec/es2026
mkdir -p "$dir"
unpinned=0
while read -r page sum; do
  [ -n "$page" ] || continue
  f="$dir/$page"
  if [ -f "$f" ] && [ "$sum" != unpinned ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$sum" ]; then
    echo "have $page" >&2
    continue
  fi
  [ -f "$f" ] || { echo "fetching $page" >&2; curl -sSfL --max-time 300 -o "$f" "$BASE/$page"; }
  got=$(sha256sum "$f" | cut -d' ' -f1)
  if [ "$sum" = unpinned ]; then
    echo "unpinned: $page $got $(stat -c %s "$f")" >&2
    unpinned=1
  elif [ "$got" != "$sum" ]; then
    echo "CHECKSUM MISMATCH for $page: expected $sum, got $got" >&2
    rm -f "$f"
    exit 1
  fi
done <<< "$PAGES"
if [ "$unpinned" = 1 ] || [ "$PINNED_ON" = unpinned ]; then
  echo "check the pages, then pin their sha256s and the date here" >&2
  exit 3
fi
echo "ECMA-262 2026 pages in $dir (pinned on $PINNED_ON)" >&2
