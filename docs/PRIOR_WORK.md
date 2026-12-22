# Prior work and scope of originality

Search done on 22 December 2026 (web search, project pages, pull requests). Statements about
other projects are taken from their own pages; their Lean code was not rebuilt here.

| Work | What it covers | Relation to this repository |
|---|---|---|
| Mathlib (`WeierstrassCurve.localPolynomial`, `LFunction`, Jacobi sums, adic completions) | the definitions; Jacobi-sum API incl. `exists_jacobiSum_eq_neg_one_add` | used unchanged; this work computes the definitions for a family |
| cslib-frontier PR #4071 (K. Seth, merged Nov 2026) | point counting and Hasse's bound for **every** elliptic curve over a finite field (Manin's proof); no `localPolynomial` | strictly more general Hasse bound; ours is a family-specific corollary of the Eisenstein norm |
| `patunz/hecke-cm` (Nov–Dec 2026) | `y² = x³ − d²x` (j = 1728, CM by ℤ[i]): point counts via a quartic Jacobi sum, identification with Mathlib's L-function, **entire continuation and functional equation** | the j = 1728 analogue, analytically stronger; no j = 0 curves |
| `chboishabba/dashi_lean4` PR #69 (Oct–Nov 2026) | `y² = x³ + 1` (j = 0), ℤ[ω] action on points, cubic Jacobi sums; inert factor `1 + pT²` marked done; its description says "KERNEL-PENDING", no build run, split primes and global agreement pending (later commit titles claim more) | the closest overlap (same CM field, one curve); current state not verified by us |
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
* A reusable bridge: unit discriminant ⇒ minimal + good reduction + official local polynomial
  from a point count, also through a change of variables; and the lemma "`c₄ = 0` and
  `v(Δ)` not a multiple of 12 ⇒ local polynomial 1".

## What we do not claim

* New mathematics: every result is classical (Gauss; Ireland–Rosen Ch. 8, 18).
* The first formal Hasse bound (cslib-frontier has the general one).
* Anything analytic: `hecke-cm` goes further for j = 1728.
* Priority over `dashi_lean4` for the inert factor of `y² = x³ + 1`; the paper cites it.
