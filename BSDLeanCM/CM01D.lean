/-
BSD-LEAN-CM · CM01D — cota de Hasse via Eisenstein e fator local `1` nos primos aditivos

Parte 1 (Hasse). Para `p ∤ 6N`: `a_p(E_N)² ≤ 4p`. Para `p ≡ 1 (mod 3)` sai de CM01C:
`a_p = d − 2c`, `c² − cd + d² = p`, logo `a_p² + 3d² = 4p`. Para `p ≡ 2 (mod 3)`, `a_p = 0` (CM01A).

Parte 2 (má redução). Para o polinômio local oficial do Mathlib (`localPolynomial`, que escolhe um
modelo minimal por `Classical.choose`):
* lema abstrato: se `c₄(W) = 0` e `Δ(W) ∈ R` não é da forma `r¹² · unidade`, então
  `W.localPolynomial R = 1` (redução aditiva);
* para `E_N` no lugar `v` acima de `p`, `N ≠ 0`: isso vale quando `p = 3` (qualquer `N`) ou quando
  `3 ∤ v_p(N)` (`p = 2` ou `p ≥ 5`), porque `v_p(Δ) = v_p(2¹²·3⁹·N⁴)`.

Não altera nenhum módulo anterior. Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01C
import BSDLeanCM.CM01BGlobal

namespace BSDLeanCM.CM01D

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain NumberField
open BSDLeanCM.CM01A BSDLeanCM.EulerBridge BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01B
  BSDLeanCM.CM01C

/-! ## Parte 1: cota de Hasse -/

section Hasse

variable {p : ℕ} [hp : Fact p.Prime]

/-- `p ≡ 1 (mod 3)`: `a_p² + 3d² = 4p` para algum `d ∈ ℤ`. -/
theorem ap_sq_add_three_sq (h3 : p % 3 = 1) {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) :
    ∃ d : ℤ, apE p N ^ 2 + 3 * d ^ 2 = 4 * p := by
  obtain ⟨χ, hχ3, hχ⟩ := exists_cubicChar (p := p) h3
  obtain ⟨c, d, -, hap, hn⟩ := ap_eisenstein hχ3 hχ hN
  exact ⟨d, by rw [hap, ← hn]; ring⟩

/-- `p ≡ 2 (mod 3)`: `a_p = 0`. -/
theorem apE_eq_zero (h3 : p % 3 = 2) {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) : apE p N = 0 :=
  official_localTrace_eq_zero h3 hN

/-- **Cota de Hasse** para `E_N`, `p ∤ 6N`: `a_p² ≤ 4p`. -/
theorem ap_sq_le {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) : apE p N ^ 2 ≤ 4 * p := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have h3p : (3 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).mp h3p).symm
    exact hN ⟨2 * N, by rw [hp3]; push_cast; ring⟩
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
  · obtain ⟨d, hd⟩ := ap_sq_add_three_sq h hN
    nlinarith [sq_nonneg d]
  · rw [apE_eq_zero h hN]
    positivity

/-- Forma real: `|a_p| ≤ 2√p`. -/
theorem abs_ap_le {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) :
    |(apE p N : ℝ)| ≤ 2 * Real.sqrt p := by
  have h := ap_sq_le (p := p) hN
  have h' : ((apE p N : ℝ)) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  exact abs_le_of_sq_le_sq' h' (by positivity) |> fun h => abs_le.mpr h

end Hasse

/-! ## Parte 2: lema abstrato de redução aditiva -/

section Abstract

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- `x ^ 12 ∈ R` implica `x ∈ R` (`R` é integralmente fechado). -/
theorem exists_of_pow_twelve {x : K} {b : R} (hx : x ^ 12 = algebraMap R K b) :
    ∃ r : R, algebraMap R K r = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 12 - Polynomial.C b, monic_X_pow_sub_C b (by norm_num), by
      simp [eval₂_sub, eval₂_X_pow, eval₂_C, hx]⟩

/-- **Lema abstrato.** Se `c₄(W) = 0` e o discriminante `Δ(W) = δ ∈ R` não é da forma
`r ^ 12 · w` com `w` unidade, então o polinômio local oficial é `1`. -/
theorem localPolynomial_eq_one_of_c₄ (W : WeierstrassCurve K) {δ : R}
    (hδ : algebraMap R K δ = W.Δ) (hc4 : W.c₄ = 0)
    (hΔ : ∀ (r : R) (w : Rˣ), r ^ 12 * w ≠ δ) :
    W.localPolynomial R = 1 := by
  classical
  set C : VariableChange K := (W.exists_isMinimal R).choose with hC
  have hmin : W.minimal R = C • W := rfl
  have hc4' : (W.minimal R).c₄ = 0 := by rw [hmin, variableChange_c₄, hc4, mul_zero]
  have hnotmult : ¬ (W.minimal R).HasMultiplicativeReduction R := fun h => by
    have := h.multiplicativeReduction
    rw [hc4', map_zero] at this
    exact zero_ne_one this
  have hnotsplit : ¬ (W.minimal R).HasSplitMultiplicativeReduction R := fun h =>
    hnotmult h.toHasMultiplicativeReduction
  have hnotgood : ¬ (W.minimal R).HasGoodReduction R := by
    intro hg
    obtain ⟨w, hw⟩ := isUnit_integralModel_Δ (R := R) (W.minimal R)
    have hΔm : algebraMap R K (w : R) = (W.minimal R).Δ := by
      rw [hw]; exact integralModel_Δ_eq R (W.minimal R)
    have hΔC : (W.minimal R).Δ = (C.u⁻¹ : K) ^ 12 * W.Δ := by
      rw [hmin, variableChange_Δ]; push_cast; rfl
    have hwK : algebraMap R K (w : R) ≠ 0 := (w.isUnit.map (algebraMap R K)).ne_zero
    have hu : (C.u : K) ≠ 0 := C.u.ne_zero
    have hW0 : W.Δ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hΔC; exact hwK (hΔm.trans hΔC)
    have key : (C.u : K) ^ 12 = algebraMap R K (δ * ↑w⁻¹) := by
      rw [map_mul, hδ, map_units_inv, hΔm, hΔC]
      field_simp
    obtain ⟨r, hr⟩ := exists_of_pow_twelve key
    apply hΔ r w
    apply IsFractionRing.injective R K
    rw [map_mul, map_pow, hr, key, map_mul, mul_assoc, ← map_mul, Units.inv_mul, map_one,
      mul_one]
  unfold localPolynomial
  simp only [hnotgood, hnotsplit, hnotmult, ite_false]

end Abstract

/-! ## Parte 3: `E_N` nos primos `p ∣ 6N` aditivos -/

section Global

/-- Se `r ^ 12 · w = D` em `ℤ_[p]` com `w` unidade e `D ≠ 0` inteiro, então `12 ∣ v_p(D)`. -/
theorem twelve_dvd_padicValInt {p : ℕ} [Fact p.Prime] {r : ℤ_[p]} {w : ℤ_[p]ˣ} {D : ℤ}
    (hD : D ≠ 0) (h : r ^ 12 * w = (D : ℤ_[p])) : 12 ∣ padicValInt p D := by
  have hD' : (D : ℤ_[p]) ≠ 0 := by exact_mod_cast hD
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), zero_mul] at h
    exact hD' h.symm
  have hw0 : (w : ℤ_[p]).valuation = 0 := by
    have h1 := PadicInt.valuation_mul (w.ne_zero) ((w⁻¹).ne_zero)
    rw [Units.mul_inv, PadicInt.valuation_one] at h1
    omega
  have hval := congrArg PadicInt.valuation h
  rw [PadicInt.valuation_mul (pow_ne_zero _ hr) w.ne_zero, PadicInt.valuation_pow, hw0,
    add_zero] at hval
  have hDv : (((D : ℤ_[p]).valuation : ℕ) : ℤ) = (padicValInt p D : ℤ) := by
    rw [← PadicInt.valuation_coe]
    have : (((D : ℤ_[p]) : ℚ_[p])) = (D : ℚ_[p]) := by push_cast; rfl
    rw [this, Padic.valuation_intCast]
  have hDv' : (D : ℤ_[p]).valuation = padicValInt p D := by exact_mod_cast hDv
  exact ⟨r.valuation, by rw [← hDv', ← hval]⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- O discriminante inteiro: `Δ(E_N) = −2¹² · 3⁹ · N⁴`. -/
theorem curveRv_Δ (N : ℤ) :
    (curveRv v N).Δ = ((-(2 ^ 12 * 3 ^ 9 * N ^ 4) : ℤ) : v.adicCompletionIntegers ℚ) := by
  simp only [curveRv, Δ, b₂, b₄, b₆, b₈]
  push_cast
  ring

theorem curveKv_c₄ (N : ℤ) : (curveKv v N).c₄ = 0 := by
  simp only [curveKv, curveRat, baseChange, c₄, b₂, b₄, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, map_zero]
  ring

/-- `v_p(2¹²·3⁹·N⁴) = 12·v_p(2) + 9·v_p(3) + 4·v_p(N)`. -/
theorem padicValInt_Δ {p : ℕ} [hp : Fact p.Prime] {N : ℤ} (hN : N ≠ 0) :
    padicValInt p (-(2 ^ 12 * 3 ^ 9 * N ^ 4)) =
      12 * padicValNat p 2 + 9 * padicValNat p 3 + 4 * padicValInt p N := by
  have hN' : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have e : (-(2 ^ 12 * 3 ^ 9 * N ^ 4) : ℤ).natAbs = 2 ^ 12 * 3 ^ 9 * N.natAbs ^ 4 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  simp only [padicValInt, e]
  rw [padicValNat.mul (by positivity) (pow_ne_zero _ hN'),
    padicValNat.mul (by positivity) (by positivity), padicValNat.pow, padicValNat.pow,
    padicValNat.pow]

theorem padicValNat_prime_le_one {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) :
    padicValNat p q ≤ 1 := by
  by_cases h : p = q
  · subst h; rw [padicValNat.self hp.out.one_lt]
  · rw [padicValNat.eq_zero_of_not_dvd]
    · norm_num
    · intro hd; exact h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)

/-- Condição aritmética: `v_p(Δ) ≢ 0 (mod 12)` se `p = 3`, ou se `3 ∤ v_p(N)`. -/
theorem not_twelve_dvd {p : ℕ} [hp : Fact p.Prime] {N : ℤ} (hN : N ≠ 0)
    (h : p = 3 ∨ ¬ 3 ∣ padicValInt p N) :
    ¬ 12 ∣ padicValInt p (-(2 ^ 12 * 3 ^ 9 * N ^ 4)) := by
  rw [padicValInt_Δ hN]
  have h2 := padicValNat_prime_le_one (p := p) Nat.prime_two
  have h3 := padicValNat_prime_le_one (p := p) Nat.prime_three
  rcases h with rfl | h
  · have h2' : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    have h3' : padicValNat 3 3 = 1 := padicValNat.self (by norm_num)
    rw [h2', h3']
    omega
  · omega

/-- **CM01D, má redução aditiva.** Para `N ≠ 0` e o lugar `v` acima de `p`, se `p = 3` ou
`3 ∤ v_p(N)`, o polinômio local oficial de `E_N` em `v` é `1`. -/
theorem localPolynomial_additive {N : ℤ} (hN : N ≠ 0)
    (h : pv v = 3 ∨ ¬ 3 ∣ padicValInt (pv v) N) :
    (curveKv v N).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  refine localPolynomial_eq_one_of_c₄ (curveKv v N) (δ := (curveRv v N).Δ) ?_ (curveKv_c₄ v N) ?_
  · rw [← integralModel_curveKv, integralModel_Δ_eq]
  · intro r w hrw
    apply not_twelve_dvd hN h
    refine twelve_dvd_padicValInt (r := eR v r) (w := Units.map (eR v).toMonoidHom w)
      (by simpa using hN) ?_
    have := congrArg (eR v) hrw
    rw [map_mul, map_pow, curveRv_Δ, map_intCast] at this
    exact this

/-- Fator de Euler correspondente: a função aritmética `1` (fator trivial no produto de Euler). -/
theorem localEulerFactor_additive {N : ℤ} (hN : N ≠ 0)
    (h : pv v = 3 ∨ ¬ 3 ∣ padicValInt (pv v) N) :
    (curveKv v N).localEulerFactor (v.adicCompletionIntegers ℚ) = 1 := by
  rw [localEulerFactor, localPowerSeries, localPolynomial_additive v hN h]
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  simp [h1]

end Global

end BSDLeanCM.CM01D
