# Local Euler factors of the curves y² = x³ − 432N² in Lean 4

Lean 4 / Mathlib formalization of the **local Euler factors** of the elliptic curves

    E_N : y² = x³ − 432 N²      (N ≠ 0 an integer)

which are the cubic twists of `x³ + y³ = 1` (complex multiplication by the Eisenstein
integers). All statements are about Mathlib's official objects: the point type
`WeierstrassCurve.Affine.Point`, `WeierstrassCurve.localPolynomial`, `localEulerFactor` and
`WeierstrassCurve.LFunction` (a **formal** Dirichlet series / Euler product).

**Scope.** No claim is made about the Birch–Swinnerton-Dyer conjecture, analytic
continuation or the functional equation. The L-function here is the formal Euler product.

* Lean `v4.34.1`; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
* No `sorry`, no `admit`, no custom axioms: every checked theorem depends only on
  `propext`, `Classical.choice`, `Quot.sound` (`scripts/check_axioms.sh`).
* Every module is replayed in the kernel by `leanchecker` (`scripts/leanchecker.sh`).

## Main results

| Module | Result |
|---|---|
| `CM01A` | `p ≡ 2 (mod 3)`, `p ∤ 6N`: `#E_N(𝔽_p) = p + 1`, `a_p = 0` |
| `EulerBridge`, `GlobalEulerBridge`, `GlobalPlace` | the local polynomial of `E_N/ℚ` at the place over such `p` is `1 + pT²` |
| `CM01B`, `CM01BGlobal` | `p ∤ 6N`, cubic character `χ`: `a_p = −2 Re(χ(N)² J(χ,χ))` (Jacobi sum); local polynomial `1 − a_p T + pT²` |
| `CM01B01` | cubic residue detector: `χ(a) = 1 ↔ a` is a cube; 3 or 0 cube roots |
| `CM01C` | `J(χ,χ) = a + bω ∈ ℤ[ω]`, `a ≡ −1`, `b ≡ 0 (mod 3)`, `a² − ab + b² = p`; `a_p = d − 2c` |
| `CM01D` | Hasse bound `a_p² ≤ 4p`; local factor `1` at additive primes (`c₄ = 0`, `12 ∤ v_p(Δ)`) |
| `CM01E` | `p = 2`, `N` odd: good reduction via `y² + y = x³ − (27N²+1)/4`, local polynomial `1 + 2T²` |
| `CM01F` | invariance under change of variables when `c₄ = 0`; `L(E_{m³M}) = L(E_M)`; **local polynomial at every finite place for every `N ≠ 0`** (`localPolynomial_general`) |

`localPolynomial_general`: with `p` the prime of the place and `M = N / p^{3⌊v_p(N)/3⌋}`,
the local polynomial is `1 − a_p(E_M) T + pT²` if `p ∤ 6M`, `1 + 2T²` if `p = 2` and `M` is odd,
and `1` otherwise.

`Axioms*.lean` print the axioms of the main theorems; `Sanity*.lean` are non-vacuity checks
(e.g. `p = 7`, `N = 1`; `L(E_8) = L(E_1)`).

## Documentation

* [`docs/MATHEMATICS.md`](docs/MATHEMATICS.md): every result in ordinary notation, with its Lean name.
* [`docs/PRIOR_WORK.md`](docs/PRIOR_WORK.md): related formalizations and the scope of originality.
* [`paper/paper.pdf`](paper/paper.pdf): draft paper, *Formalizing Local Euler Factors of Cubic Twists
  of Elliptic Curves in Lean 4*.
* [`REPRODUCE.md`](REPRODUCE.md): step-by-step reproduction; `MANIFEST.sha256`: file hashes.
* `logs/final/`: clean build, axiom and leanchecker logs from 22 Dec 2026, and the CI log of the
  independent Linux build.

Status: **frozen** (CM01A–CM01F). No further modules are planned.

## Reproduce

    lake exe cache get
    lake build
    bash scripts/leanchecker.sh
    bash scripts/check_axioms.sh

`logs/` holds the local build, axiom and leanchecker logs, and the numerical cross-checks
(Python brute force: tests, not proofs).

The formalization was written by Claude (Anthropic) and audited by GPT (OpenAI), under the
direction of the repository owner.
