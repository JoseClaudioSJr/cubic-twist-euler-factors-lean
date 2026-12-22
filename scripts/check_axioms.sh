#!/usr/bin/env bash
# Fails unless every `#print axioms` in BSDLeanCM/Axioms*.lean reports only (a subset of)
# Lean's three standard axioms: propext, Classical.choice, Quot.sound. Any other axiom
# (sorryAx, a user `axiom`, ...) fails the check, and so does a missing report.
set -euo pipefail

reports() { { grep -oE "depends on axioms: \[[^]]*\]|does not depend on any axioms" <<<"$1" || true; }; }
nonstandard() {
  { grep -oE "\[[^]]*\]" <<<"$1" || true; } | tr -d '[]' | tr ',' '\n' \
    | awk '{ gsub(/ /, "") }
           $0 != "" && $0 != "propext" && $0 != "Classical.choice" && $0 != "Quot.sound" { print }'
}

# Self-test of the parser, so that a tool difference cannot silently pass `sorryAx`.
sample="'a' depends on axioms: [propext, Classical.choice, Quot.sound] 'b' depends on axioms: [propext, Quot.sound] 'c' does not depend on any axioms 'd' depends on axioms: [propext, sorryAx]"
st=$(reports "$sample")
if [ "$(grep -c . <<<"$st")" -ne 4 ] || [ "$(nonstandard "$st")" != "sorryAx" ]; then
  echo "Axiom check self-test FAILED." >&2; exit 1
fi

total=0
for f in BSDLeanCM/Axioms*.lean; do
  out=$(lake env lean "$f" 2>&1)
  echo "== $f"; echo "$out"
  flat=$(tr '\n' ' ' <<<"$out" | tr -s ' ')
  rep=$(reports "$flat")
  n=$(grep -c . <<<"$rep" || true)
  bad=$(nonstandard "$rep")
  want=$(grep -c "^#print axioms" "$f")
  if [ "$n" -ne "$want" ] || [ -n "$bad" ]; then
    echo "Axiom check FAILED in $f ($n reports for $want theorems; non-standard: ${bad:-none})." >&2
    exit 1
  fi
  total=$((total + want))
done
echo "Axiom check passed: all $total theorems use only standard axioms."
