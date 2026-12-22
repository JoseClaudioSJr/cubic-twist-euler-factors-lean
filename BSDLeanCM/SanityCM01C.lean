import BSDLeanCM.CM01C

open BSDLeanCM.CM01A BSDLeanCM.CM01B BSDLeanCM.CM01C

/-! Não vacuidade de CM01C: `p = 7`, `N = 1`. As hipóteses são satisfeitas por um `χ`
construído (não postulado), e a conclusão combinada com `a₇ = −1` (decisão finita em
CM01B) dá coordenadas de Eisenstein concretas. -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

example : ∃ a b : ℤ, 3 ∣ a + 1 ∧ 3 ∣ b ∧ a ^ 2 - a * b + b ^ 2 = 7 := by
  obtain ⟨χ, h3, h1⟩ := exists_cubicChar (p := 7) (by norm_num)
  obtain ⟨a, b, -, ha, hb, hab⟩ := jacobiSum_eisenstein h3 h1
  exact ⟨a, b, ha, hb, by exact_mod_cast hab⟩

example : ∃ c d : ℤ, apE 7 1 = d - 2 * c ∧ c ^ 2 - c * d + d ^ 2 = 7 := by
  obtain ⟨χ, h3, h1⟩ := exists_cubicChar (p := 7) (by norm_num)
  obtain ⟨c, d, -, hap, hn⟩ := ap_eisenstein h3 h1 (N := 1) (by decide)
  exact ⟨c, d, hap, by exact_mod_cast hn⟩
