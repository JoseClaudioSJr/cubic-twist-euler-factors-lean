# Prior work and scope of originality

Search done on 22 December 2026 (web search, project pages, pull requests). Statements about
other projects are taken from their own pages; their Lean code was not rebuilt here.

| Work | What it covers | Relation to this repository |
|---|---|---|
| **Tau Ceti** (Lean FRO / Mathlib Initiative, AI-written; source checked at commit `a89e8dee`, 22 Dec 2026) | `MordellPointCount`: `y² = x³ + D` has `q + 1` points when `q ≡ 2 (mod 3)`; `isPrimaryEisenstein_jacobiSum`: cubic `J(χ,χ) ≡ 2 (mod 3)` and generates the prime of `ℤ[ω]`; `frobeniusTrace_eq_neg_sum_quadraticChar`; `localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction` + `hasPotentialGoodReduction_iff_isInteger_j`; `localPolynomial_eq_of_localField` (isogeny invariance, `ValuativeRel` local fields); `exists_map_localPolynomial_eq_mul` (`|α|, |β| ≤ √q`); worked example 19a3 at 3 | **more general versions of CM01A, the normalization in CM01C, the additive-place lemma (CM01D) and the invariance lemma (CM01F §1)**; not found there: `a_p` via `J(χ,χ)` for `p ≡ 1 (mod 3)`, `a_p = d − 2c`, the model at 2, the family classification. Our code does not use Tau Ceti |
| Mathlib (`WeierstrassCurve.localPolynomial`, `LFunction`, Jacobi sums, adic completions) | the definitions; Jacobi-sum API incl. `exists_jacobiSum_eq_neg_one_add` | used unchanged; this work computes the definitions for a family |
| cslib-frontier PR #4071 (K. Seth, merged Nov 2026) | point counting and Hasse's bound for **every** elliptic curve over a finite field (Manin's proof); no `localPolynomial` | strictly more general Hasse bound; ours is a family-specific corollary of the Eisenstein norm |
| `patunz/hecke-cm` (Nov–Dec 2026) | `y² = x³ − d²x` (j = 1728, CM by ℤ[i]): point counts via a quartic Jacobi sum, identification with Mathlib's L-function, **entire continuation and functional equation** | the j = 1728 analogue, analytically stronger; no j = 0 curves |
| `chboishabba/dashi_lean4` PR #69 (Oct–Nov 2026) | `y² = x³ + 1` (j = 0), ℤ[ω] action on points, cubic Jacobi sums; inert factor `1 + pT²` marked done; its description says "KERNEL-PENDING", no build run, split primes and global agreement pending (later commit titles claim more) | the closest overlap (same CM field, one curve); current state not verified by us |
| atlas-lean `Atlas/EllipticCurves/code/PointCounting.lean` | Hasse's theorem for every elliptic curve over `𝔽_q` (`Hasse.hasse_theorem`) | general Hasse; ours is family-specific |
| atlas-lean PR #12843 | multiplicativity of the coefficients of Mathlib's `LFunction` | general structural result; page could not be read (HTTP 500) |
| OpenAI weak-BSD exports, verified by A. Sutherland (MIT, Dec 2026) | statements for all E/ℚ through Mathlib's `LSeries` | general; no explicit local factors of a family |
| Angdinata–Xu (ITP 2023) | group law on Weierstrass curves (in Mathlib) | foundation |
| Bartzia–Strub (Coq, ITP 2014) | group law of elliptic curves in Coq | other system |

## What we can claim

* To our knowledge, the first sorry-free, kernel-checked computation of **all** local
  polynomials of Mathlib's official `LFunction` for an infinite family of j = 0 curves
  (`E_N`, every `N ≠ 0`), including the additive places, the non-minimal model at 2, and the
  reduction of cubic factors (`localPolynomial_general`).
* The formal identity `L(E_{m³M}) = L(E_M)` for this family.
* The family-specific arithmetic not found elsewhere: `a_p(E_N) = −2 Re(χ(N)² J(χ,χ))` for
  `p ≡ 1 (mod 3)` on Mathlib's official point type, `a_p = d − 2c` in Eisenstein coordinates,
  and the good model at 2 for odd `N` (`1 + 2T²`).

## What we do not claim

* New mathematics: every result is classical (Gauss; Ireland–Rosen Ch. 8, 18).
* The first formal Hasse bound (cslib-frontier, atlas-lean and Tau Ceti have general ones).
* The general lemmas as contributions: "`c₄ = 0` and `v(Δ)` not a multiple of 12 ⇒ local
  polynomial 1" and invariance under changes of variables when `c₄ = 0` are special cases of
  Tau Ceti theorems (potentially good bad reduction ⇒ 1; isogeny invariance). Likewise the
  count for `p ≡ 2 (mod 3)` and the primary normalization of the cubic `J(χ,χ)`.
* Anything analytic: `hecke-cm` goes further for j = 1728.
* Priority over `dashi_lean4` for the inert factor of `y² = x³ + 1`; the paper cites it.
