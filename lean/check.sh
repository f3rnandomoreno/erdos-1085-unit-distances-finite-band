#!/bin/bash
# Builds the Lean project and audits the final theorems.
# On a new machine run `lake exe cache get` first, to download the compiled Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
if grep -rnwE 'sorry|admit|native_decide|axiom' Erdos1085 Erdos1085.lean Statement.lean; then
  echo "FORBIDDEN TOKEN FOUND"; exit 1
fi
lake build Erdos1085
mkdir -p out
lake env lean Audit.lean > out/audit.txt
lake env lean Statement.lean >> out/audit.txt
cmp out/audit.txt audit.expected.txt
echo "LEAN CHECK PASSED"
