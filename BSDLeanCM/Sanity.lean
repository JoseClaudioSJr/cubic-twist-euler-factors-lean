import BSDLeanCM.EulerBridge

open BSDLeanCM.CM01A BSDLeanCM.EulerBridge Polynomial

/-! Teste de não vacuidade: p = 5 (≡ 2 mod 3), N = 1 (5 ∤ 6). -/
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

example : Nat.card (curve 5 1).toAffine.Point = 6 :=
  official_card (p := 5) (by norm_num) (N := 1) (by decide)

example : (curveQ 5 1).localPolynomial ℤ_[5] = 1 + C (5 : ℤ) * X ^ 2 := by
  simpa using localPolynomial_curveQ 5 (by norm_num) 1 (by decide)
