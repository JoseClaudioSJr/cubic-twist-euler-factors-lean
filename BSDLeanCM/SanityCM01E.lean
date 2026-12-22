import BSDLeanCM.CM01E

open BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01E
open IsDedekindDomain NumberField Rat.HeightOneSpectrum Polynomial

/-! Não vacuidade de CM01E. -/

/-- O lugar de `ℚ` acima de `2`. -/
noncomputable def v2 : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨2, Nat.prime_two⟩

theorem pv_v2 : pv v2 = 2 := congrArg Subtype.val (primesEquiv.apply_symm_apply _)

/-- `E_1 : y² = x³ − 432` (isomorfa a `x³ + y³ = 1`) tem polinômio local `1 + 2T²` em `2`. -/
example : (curveKv v2 1).localPolynomial (v2.adicCompletionIntegers ℚ) = 1 + C 2 * X ^ 2 :=
  localPolynomial_two_odd v2 pv_v2 odd_one

/-- `N = 1` é livre de cubos. -/
theorem cubeFree_one : ∀ p : ℕ, p.Prime → padicValInt p 1 < 3 := fun p _ => by
  rw [padicValInt.one]; norm_num

/-- Classificação em `2` para `N = 1`: cai no ramo `1 + 2T²`. -/
example : (curveKv v2 1).localPolynomial (v2.adicCompletionIntegers ℚ) = 1 + C 2 * X ^ 2 := by
  rw [localPolynomial_cubeFree v2 one_ne_zero cubeFree_one,
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [pv_v2]; decide)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨pv_v2, odd_one⟩)]

/-- O lugar acima de `3`. -/
noncomputable def v3 : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨3, Nat.prime_three⟩

theorem pv_v3 : pv v3 = 3 := congrArg Subtype.val (primesEquiv.apply_symm_apply _)

/-- Classificação em `3` para `N = 1`: cai no ramo `1` (aditiva). -/
example : (curveKv v3 1).localPolynomial (v3.adicCompletionIntegers ℚ) = 1 := by
  rw [localPolynomial_cubeFree v3 one_ne_zero cubeFree_one,
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [pv_v3]; decide)),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [pv_v3]; decide))]
