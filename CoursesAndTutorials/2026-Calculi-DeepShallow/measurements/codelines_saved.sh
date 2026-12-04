#!/usr/bin/env bash
# Code lines removed from the Isabelle sources by each automation commit, counted
# as in paper/table3.sh: non-blank lines outside text/section/comment blocks.
set -euo pipefail
cd "$(dirname "$0")/../.."
eval "$(awk '/^strip_isa \(\) \{/{f=1} f{print} f&&/^\}/{exit}' paper/table3.sh)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
count () { if git show "$1" > "$tmp/f.thy" 2>/dev/null; then
  strip_isa "$tmp/f.thy" | grep -c "[^[:space:]]" || true; else echo 0; fi; }
for c in 9f86b65 c2a40ba 6938694 9576383 6c604a2 2fd1167 a8aa194; do
  tot=0
  for f in $(git show --name-only --format= "$c" -- '*.thy'); do
    tot=$((tot + $(count "$c^:$f") - $(count "$c:$f")))
  done
  echo "$c $tot"
done
