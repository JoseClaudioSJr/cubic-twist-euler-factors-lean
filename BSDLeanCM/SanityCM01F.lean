import BSDLeanCM.CM01F

open BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01E BSDLeanCM.CM01F
open IsDedekindDomain NumberField Rat.HeightOneSpectrum Polynomial

/-! Não vacuidade de CM01F. -/

/-- `L(E_{8·1}) = L(E_1)`: `N = 8 = 2³` tem a mesma função L formal que `N = 1`. -/
example : (curveRat 8).LFunction = (curveRat 1).LFunction := by
  have := LFunction_cube (m := 2) (by norm_num) 1
  norm_num at this
  exact this

/-- O lugar acima de `2`. -/
noncomputable def v2 : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨2, Nat.prime_two⟩

theorem pv_v2 : pv v2 = 2 := congrArg Subtype.val (primesEquiv.apply_symm_apply _)

/-- `N = 8` (fora da classe livre de cubos): em `2`, o polinômio local é `1 + 2T²`, o mesmo de `E_1`. -/
example : (curveKv v2 8).localPolynomial (v2.adicCompletionIntegers ℚ) = 1 + C 2 * X ^ 2 := by
  have h := localPolynomial_cube v2 (m := 2) (by norm_num) 1
  norm_num at h
  rw [h]
  exact localPolynomial_two_odd v2 pv_v2 odd_one
