# Mathematical documentation

This note states, in ordinary mathematical language, what the Lean files prove, and how each
statement maps to a Lean declaration. Everything here is about the **formal** L-function of
Mathlib (`WeierstrassCurve.LFunction`, an `ArithmeticFunction` defined as an Euler product over
the finite places of `ℚ`). Nothing is claimed about analytic continuation, the functional
equation, ranks, or the Birch–Swinnerton-Dyer conjecture.

## 1. The family

For an integer `N ≠ 0` let

    E_N : y² = x³ − 432 N²        (a₁ = a₂ = a₃ = a₄ = 0, a₆ = −432N²).

`E_1` is a Weierstrass model of the Fermat cubic `x³ + y³ = 1`, and `E_N` is a model of
`x³ + y³ = N`: the family is the family of cubic twists of a curve with complex multiplication
by `ℤ[ω]`, `ω = e^{2πi/3}`. Invariants: `c₄ = 0`, `j = 0`, `Δ = −2¹²·3⁹·N⁴`.

Lean: `CM01A.curve` (over `ZMod p`), `EulerBridge.curveZ/curveQ` (over `ℤ_[p]`, `ℚ_[p]`),
`GlobalEulerBridge.curveRat` (over `ℚ`) and `curveKv`, its base change to the completion
`ℚ_v` at a finite place `v`. `pv v` is the rational prime below `v`.

## 2. Point counts over 𝔽_p (p ∤ 6N)

Write `a_p(E_N) = p + 1 − #E_N(𝔽_p)` (Lean: `apE p N`, counted on Mathlib's
`WeierstrassCurve.Affine.Point` type, i.e. the projective count).

**(A) Inert primes** (`CM01A.official_localTrace_eq_zero`). If `p ≡ 2 (mod 3)`, then
`x ↦ x³` is a bijection of `𝔽_p`, so `y² = x³ − c` has exactly `p` affine solutions and
`a_p = 0`.

**(B) Jacobi-sum formula** (`CM01B.ap_formula`, `ap_formula_re`). Let `χ` be a nontrivial cubic
character of `𝔽_p^×` (`χ³ = 1`, `χ ≠ 1`; one exists iff `p ≡ 1 (mod 3)`,
`CM01B.exists_cubicChar`). Then

    a_p(E_N) = −( χ(N)² J(χ,χ) + χ̄(N)² J(χ̄,χ̄) ) = −2 Re( χ(N)² J(χ,χ) ).

Proof outline, as formalized: count solutions of `y² = x³ + D` as
`Σ_w #{x : x³ = w} · #{y : y² = w + D}`; express both counts with characters
(`card_cubeRoots`, `card_sqrts`); the cross term is a Jacobi sum `J(χ, λ)` with `λ` the
quadratic character, and `J(χ, λ) = χ(4) J(χ, χ)` (`jacobiSum_lam`). The cubic residue of
`−432N²` gives the factor `χ(N)²` (`chi_cN`, `lam_negcN`).

*Deviation from the original plan:* the plan proposed counting on the cubic `r³ + s³ = N`;
the formalization counts directly on the Weierstrass model, which is what Mathlib's
`localPolynomial` uses. The auditor accepted this.

**(B′) Cubic residues** (`CM01B01`). For `a ≠ 0`: `χ(a) = 1 ↔ a` is a cube; `x³ = a` has
3 or 0 solutions; concrete characters for `p = 7, 13, 19`.

**(C) Eisenstein integers** (`CM01C.jacobiSum_eisenstein`, `ap_eisenstein`).
`J(χ,χ) = a + bω` with `a, b ∈ ℤ`, `a ≡ −1`, `b ≡ 0 (mod 3)`, `a² − ab + b² = p`
(the normalization comes from Mathlib's `exists_jacobiSum_eq_neg_one_add`; the norm from
`J·J̄ = p`). Writing `χ(N)² J(χ,χ) = c + dω`: `c² − cd + d² = p` and `a_p = d − 2c`.

**(D) Hasse bound** (`CM01D.ap_sq_add_three_sq`, `ap_sq_le`, `abs_ap_le`). For `p ∤ 6N`:
`a_p² + 3m² = 4p` for some integer `m` when `p ≡ 1 (mod 3)`, hence `a_p² ≤ 4p` and
`|a_p| ≤ 2√p` for every `p ∤ 6N`. This is the Hasse bound for this family, obtained from the
norm identity, not from a general proof.

## 3. Local polynomials (Mathlib's official definition)

Mathlib defines, for a curve over a nonarchimedean local field with ring of integers `R`,
`localPolynomial R` from a minimal model: `1 − a T + qT²` for good reduction, `1 − T` / `1 + T`
for split / nonsplit multiplicative reduction, and `1` for additive reduction.
`localEulerFactor` and `LFunction` are built from it.

**Bridge** (`EulerBridge.minimal_good_and_card`, `localPolynomial_curveQ`;
`GlobalEulerBridge.localPolynomial_global`, `localEulerFactor_global`; `GlobalPlace`).
If `Δ` is a unit for an integral model, that model is minimal, has good reduction, and the
official local polynomial is `1 − (q + 1 − #Ẽ(k)) T + qT²`. The point count of the reduction is
transported to `ZMod p` through ring isomorphisms (`card_point_map`). Global version: for
every finite place `v` of `ℚ` the statement is about `curveKv v N`, the curve that literally
occurs in `(curveRat N).LFunction` (checked by `rfl`). `GlobalPlace.pv_eq_iff_mem`:
`pv v = p ↔ (p : 𝓞ℚ) ∈ v.asIdeal`.

**Good primes** (`CM01BGlobal.localPolynomial_good`). For `p ∤ 6N`:
`localPolynomial = 1 − a_p T + pT²`, with `a_p` as in §2; `= 1 + pT²` if `p ≡ 2 (mod 3)`.

**Additive primes** (`CM01D.localPolynomial_eq_one_of_c₄`, `localPolynomial_additive`).
Abstract lemma: if `c₄ = 0` and `v(Δ)` is not a multiple of 12 (precisely, `Δ ≠ r¹²·unit`),
no change of variables makes `Δ` a unit and the reduction cannot be multiplicative, so the
official local polynomial is `1`. Applied to `E_N`: at `p = 3` for every `N`, and at every
`p` with `3 ∤ v_p(N)`.

**p = 2, N odd** (`CM01E.localPolynomial_two_odd`). The model `E_N` is not minimal at 2. The
change of variables `(u, r, s, t) = (2, 0, 0, 4)` gives `y² + y = x³ − (27N² + 1)/4`, with unit
discriminant; the reduction mod 2 has 3 points, so `a_2 = 0` and the local polynomial is
`1 + 2T²`. (`good_and_card_of_smul` generalizes the bridge to a model reached by a change of
variables.)

**Cube-free N** (`CM01E.localPolynomial_cubeFree`). Combining the above: for cube-free
`N ≠ 0` the local polynomial at `v` (prime `p`) is `1 − a_p T + pT²` if `p ∤ 6N`, `1 + 2T²` if
`p = 2` and `N` odd, and `1` otherwise.

## 4. Invariance under cubic factors and the general case

**Change of variables** (`CM01F.localPolynomial_smul_of_c₄`). For `c₄ = 0`, the official
local polynomial is unchanged by any change of variables over the local field. (With
`c₄ = 0` there is no multiplicative reduction, and the good / additive dichotomy is
preserved.)

**Cubic invariance** (`CM01F.localPolynomial_cube`, `localEulerFactor_cube`,
`LFunction_cube`). `(x, y) ↦ (m²x, m³y)` maps `E_{m³M}` to `E_M`. Hence for every `m ≠ 0`:

    L(E_{m³M}) = L(E_M)      (equality of Mathlib's formal L-functions).

**General classification** (`CM01F.localPolynomial_general`). For every `N ≠ 0` and every
finite place `v` with prime `p`, let `M = N / p^{3⌊v_p(N)/3⌋}` (`cubeReduce`). Then the
official local polynomial of `E_N` at `v` is

* `1 − a_p(E_M) T + pT²` if `p ∤ 6M`;
* `1 + 2T²` if `p = 2` and `M` is odd;
* `1` otherwise (additive reduction).

This determines every Euler factor of `L(E_N)` for every nonzero integer `N`.

## 5. What is not claimed

* No analytic statement: Mathlib's `LFunction` here is a formal Dirichlet series.
* No continuation, functional equation, modularity, Hecke character or BSD statement.
* The Hasse bound is proved only for this family.
* `a_p` at good primes is given by a Jacobi sum / Eisenstein integer formula; the choice of
  the primary prime of `ℤ[ω]` (Gauss's normalization) is used only through Mathlib's
  `exists_jacobiSum_eq_neg_one_add`.

## 6. Numerical cross-checks

`logs/cm01*/forca_bruta_*.py` recompute, by brute force in Python, the point counts,
`a_p`, Jacobi sums and local polynomials for many `(p, N)` and compare with the formulas.
They are tests, not proofs.
