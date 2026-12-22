import BSDLeanCM.CM01D

open BSDLeanCM.CM01A BSDLeanCM.CM01B BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01D
open IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-! Não vacuidade de CM01D. -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Hasse em `p = 7`, `N = 1`: `a₇² ≤ 28`; e `a₇ = −1` (CM01B, por decisão finita). -/
example : apE 7 1 ^ 2 ≤ 28 := ap_sq_le (p := 7) (N := 1) (by decide)

/-- O lugar de `ℚ` acima de `3`. -/
noncomputable def v3 : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨3, Nat.prime_three⟩

theorem pv_v3 : pv v3 = 3 := congrArg Subtype.val (primesEquiv.apply_symm_apply _)

/-- `E_1 : y² = x³ − 432` tem fator local `1` em `3` (redução aditiva). -/
example : (curveKv v3 1).localPolynomial (v3.adicCompletionIntegers ℚ) = 1 :=
  localPolynomial_additive v3 one_ne_zero (Or.inl pv_v3)

/-- O lugar acima de `5`; `E_5` tem fator local `1` em `5` (`v₅(5) = 1`, `3 ∤ 1`). -/
noncomputable def v5' : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨5, by norm_num⟩

theorem pv_v5' : pv v5' = 5 := congrArg Subtype.val (primesEquiv.apply_symm_apply _)

example : (curveKv v5' 5).localPolynomial (v5'.adicCompletionIntegers ℚ) = 1 := by
  refine localPolynomial_additive v5' (by norm_num) (Or.inr ?_)
  rw [pv_v5']
  have : padicValInt 5 5 = 1 := padicValInt.self (by norm_num)
  rw [this]
  decide
