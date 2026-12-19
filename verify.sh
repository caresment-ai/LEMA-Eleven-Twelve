#!/usr/bin/env bash
# Run from the repository root, with the pinned Lean and Lake on PATH.
set -euo pipefail
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B -m unittest discover -s tests -p 'test_*.py' -v
(
  cd proofs
  lean --version | grep -F 'version 4.30.0,'
  mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' Compatibility/*.lean | sort -u)
  lake exe cache get "${imports[@]}"
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c5ea00351c28e24afc9f0f84379aa41082b1188f
  lake build Compatibility
  python3 -B audit.py
)
(
  cd papers
  for paper in eleven-twelve
  do
    for pass in 1 2
    do
      pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex"
    done
    test -s "$paper.pdf"
    if grep -Ei 'Overfull \\[hv]box|undefined (references|citations)|multiply defined|Reference .* undefined|Citation .* undefined' "$paper.log"
    then
      exit 1
    fi
  done
)
