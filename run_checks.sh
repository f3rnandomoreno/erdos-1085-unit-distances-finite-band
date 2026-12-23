#!/bin/bash
# Runs every supplementary check and compares its output with logs/.
# Requirements: python3 (>= 3.8, standard library only).  Output goes to out/.  The proof uses none of this.
set -u
cd "$(dirname "$0")"
NICE="nice -n 15"; mkdir -p out; fail=0
step() {   # name, command...
  local name=$1 t0=$SECONDS st cm; shift
  if "$@" > "out/$name.log" 2>&1; then st=ok; else st="FAILED (exit status $?)"; fail=1; fi
  if cmp -s "out/$name.log" "logs/$name.log"; then cm="identical to logs/"; else cm="DIFFERS from logs/"; fail=1; fi
  echo "$name: $st, $cm ($((SECONDS-t0)) s)"
}
step construction          $NICE python3 code/construction.py
step construction_controls $NICE python3 code/construction.py --controls
step lemmas                $NICE python3 code/lemmas.py
step lemmas_controls       $NICE python3 code/lemmas.py --controls
step independent_check     $NICE python3 code/independent_check.py
if [ $fail = 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECK FAILED"; exit 1; fi
