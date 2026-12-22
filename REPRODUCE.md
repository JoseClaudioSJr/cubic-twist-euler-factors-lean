# Reproducing the checks

## Requirements

* `elan` (Lean toolchain manager). The toolchain is pinned in `lean-toolchain`
  (`leanprover/lean4:v4.34.1`) and is installed automatically.
* Mathlib is pinned in `lake-manifest.json` at `d13f23b723b8a846827a245b89c10fc7d3f11612`.
* About 6 GB of disk for the Mathlib build cache.

## Steps

    git clone https://github.com/JoseClaudioSJr/cubic-twist-euler-factors-lean.git
    cd cubic-twist-euler-factors-lean
    lake exe cache get          # download Mathlib's prebuilt .olean files
    lake build                  # compile this project (about 1 minute on top of the cache)
    bash scripts/check_axioms.sh   # every main theorem: only propext, Classical.choice, Quot.sound
    bash scripts/leanchecker.sh    # replay every module in the kernel

Optional numerical cross-checks (Python 3, no dependencies):

    for f in logs/cm01*/forca_bruta_*.py; do python3 "$f"; done

## What each check means

* `lake build` succeeding means every proof was accepted by Lean's elaborator and kernel.
* `check_axioms.sh` runs every `#print axioms` in `BSDLeanCM/Axioms*.lean` and fails on any
  axiom outside `propext`, `Classical.choice`, `Quot.sound` (in particular on `sorryAx`). It
  includes a self-test of its own parser.
* `leanchecker.sh` replays this project's declarations in the kernel. It trusts the imported
  Mathlib `.olean` files (default mode, not `--fresh`).
* The CI workflow (`.github/workflows/ci.yml`) runs the same four steps on a clean
  `ubuntu-latest` machine on every push. That run is the independent recompilation; the logs
  in `logs/final/` are from the author's machine (macOS, arm64).

## Integrity

`MANIFEST.sha256` lists the SHA-256 of every tracked file. Check with

    shasum -a 256 -c MANIFEST.sha256
