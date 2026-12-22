#!/usr/bin/env bash
# Replays every module of the project in Lean's kernel with `leanchecker` (default mode:
# imported Mathlib declarations are trusted, this project's declarations are rechecked).
set -euo pipefail
mods=$(ls BSDLeanCM/*.lean | sed 's|/|.|; s|\.lean$||')
lake build $mods
for m in $mods; do
  echo "leanchecker $m"
  lake env leanchecker "$m"
done
echo "leanchecker passed on $(wc -w <<<"$mods") modules."
