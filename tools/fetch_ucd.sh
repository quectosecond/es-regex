#!/usr/bin/env bash
# Fetches the Unicode Character Database files the engine's tables are
# generated from into data/ucd/17.0.0/ (never committed; the generated
# tables are). Run it on the host, not in a container:
#
#   tools/fetch_ucd.sh
#
# WHAT IS FETCHED (approved by the maintainer, 2026-11-07; PLAN.md, D2)
#
#   Unicode 17.0.0, from https://www.unicode.org/Public/17.0.0/, the files
#   PLAN.md's "Unicode data" names, one by one rather than UCD.zip, so that
#   nothing needs unpacking: the property and value aliases, General_Category,
#   Script, Script_Extensions, the binary properties ECMA-262 names (PropList,
#   DerivedCoreProperties, DerivedNormalizationProps for
#   Changes_When_NFKC_Casefolded, DerivedBinaryProperties for Bidi_Mirrored,
#   emoji-data), CaseFolding, and for the `v` flag later the two emoji
#   sequence files; and the licence text itself.
#   Licence: Unicode License v3 (license.txt, fetched beside the data). Its
#   notice goes with the generated tables (AGENTS.md, "Licence").
#
# Each file is checked against the sha256 below; a mismatch deletes it and
# stops. A file marked "unpinned" (only on a first fetch) prints its hash and
# makes the script stop after the loop, so that the pins are set only after
# the files are checked.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -e /run/.containerenv ]; then
  echo "run this on the host, not in the container." >&2
  exit 1
fi

VERSION=17.0.0
BASE="https://www.unicode.org/Public/$VERSION"

# path-under-BASE local-name sha256
FILES=$(cat <<'FILES_EOF'
ucd/PropertyAliases.txt PropertyAliases.txt 4441f573caf952ffece1d7c892e7715bd7136dfc26f96eb6f268bf1e474715fb
ucd/PropertyValueAliases.txt PropertyValueAliases.txt 64e9a5f76f7a1e8b5a47d6a1f9a26522a251208f5276bdfa1559dac7cf2e827a
ucd/extracted/DerivedGeneralCategory.txt DerivedGeneralCategory.txt d62e5bab70ca74f099343f71224fa051cb1fdd61a1ab45c0488c44cfc0b6102e
ucd/Scripts.txt Scripts.txt 9f5e50d3abaee7d6ce09480f325c706f485ae3240912527e651954d2d6b035bf
ucd/ScriptExtensions.txt ScriptExtensions.txt ec2107e58825a1586acee8e0911ce18260394ac8b87e535ca325f1ccbeb06bc6
ucd/PropList.txt PropList.txt 130dcddcaadaf071008bdfce1e7743e04fdfbc910886f017d9f9ac931d8c64dd
ucd/DerivedCoreProperties.txt DerivedCoreProperties.txt 24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08
ucd/DerivedNormalizationProps.txt DerivedNormalizationProps.txt 71fd6a206a2c0cdd41feb6b7f656aa31091db45e9cedc926985d718397f9e488
ucd/extracted/DerivedBinaryProperties.txt DerivedBinaryProperties.txt 13dd09d35a9377e33eb388a01e6581d4bfec6b2685316078c341982fa444071a
ucd/emoji/emoji-data.txt emoji-data.txt 2cb2bb9455cda83e8481541ecf5b6dfda66a3bb89efa3fa7c5297eccf607b72b
ucd/CaseFolding.txt CaseFolding.txt ff8d8fefbf123574205085d6714c36149eb946d717a0c585c27f0f4ef58c4183
emoji/emoji-sequences.txt emoji-sequences.txt 12cc8267dc33cbd11ed32bcf6fc5dc2ad9c7a77bae1bdfba2f41b1b9b3ead8dd
emoji/emoji-zwj-sequences.txt emoji-zwj-sequences.txt 5b25441daed2322b068c5e70cda522946a4f0274df864445a1965a92e5fc5cad
FILES_EOF
)

dir="data/ucd/$VERSION"
mkdir -p "$dir"
unpinned=0
fetch() { # url local expected
  local f="$dir/$2" got
  if [ -f "$f" ] && [ "$3" != unpinned ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$3" ]; then
    echo "have $2" >&2
    return
  fi
  [ -f "$f" ] || { echo "fetching $2" >&2; curl -sSfL --max-time 120 -o "$f" "$1"; }
  got=$(sha256sum "$f" | cut -d' ' -f1)
  if [ "$3" = unpinned ]; then
    echo "unpinned: $2 $got $(stat -c %s "$f")" >&2
    unpinned=1
  elif [ "$got" != "$3" ]; then
    echo "CHECKSUM MISMATCH for $2: expected $3, got $got" >&2
    rm -f "$f"
    exit 1
  fi
}

while read -r path name sum; do
  [ -n "$path" ] || continue
  fetch "$BASE/$path" "$name" "$sum"
done <<< "$FILES"
# The licence the data is under, as served at the time of the fetch.
LICENSE_SHA256=e7a93b009565cfce55919a381437ac4db883e9da2126fa28b91d12732bc53d96
fetch "https://www.unicode.org/license.txt" "license.txt" "$LICENSE_SHA256"

if [ "$unpinned" = 1 ]; then
  echo "check the files, then pin their sha256s in this script" >&2
  exit 3
fi
echo "$VERSION" > "$dir/VERSION"
echo "Unicode $VERSION data in $dir" >&2
