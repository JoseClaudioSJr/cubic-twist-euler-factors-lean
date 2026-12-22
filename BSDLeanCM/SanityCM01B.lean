import BSDLeanCM.CM01BGlobal

open BSDLeanCM.CM01A BSDLeanCM.CM01B

/-! Não vacuidade de CM01B: `p = 7` (`≡ 1 mod 3`), `N = 1`. Existe `χ` cúbico não trivial,
e a fórmula se aplica a ele. -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

example : ∃ χ : MulChar (ZMod 7) ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 ∧
    (apE 7 1 : ℝ) = -2 * (χ (1 : ℤ) ^ 2 * jacobiSum χ χ).re := by
  obtain ⟨χ, h3, h1⟩ := exists_cubicChar (p := 7) (by norm_num)
  exact ⟨χ, h3, h1, ap_formula_re h3 h1 (by decide)⟩

/-- Conferência independente da fórmula com um número calculado no Lean: para `p = 7`,
`N = 1`, `#E(𝔽₇)` pelo tipo oficial, via `officialEquiv` e decisão finita. -/
example : Nat.card (AffineSolutions 7 1) = 8 := by
  rw [card_affine_eq]
  decide
