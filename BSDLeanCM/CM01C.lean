/-
BSD-LEAN-CM · CM01C — a soma de Jacobi nos inteiros de Eisenstein

Seja `ω = exp(2πi/3)` e `χ : MulChar (ZMod p) ℂ` cúbico não trivial. Então

* `J(χ,χ) · conj J(χ,χ) = p`;
* `J(χ,χ) = a + b ω` com `a, b ∈ ℤ`, `a ≡ −1 (mod 3)`, `b ≡ 0 (mod 3)` (normalização primária),
  e `a² − a b + b² = p`;
* para `p ∤ 6N`, `χ(N)² J(χ,χ) = c + d ω` com `c, d ∈ ℤ`, `c² − c d + d² = p` e
  `a_p(E_N) = d − 2c`.

Usa do Mathlib `jacobiSum_mul_jacobiSum_inv`, `jacobiSum_mem_algebraAdjoin_of_pow_eq_one`
(implícito em `exists_jacobiSum_eq_neg_one_add`) e `exists_jacobiSum_eq_neg_one_add`.
Não altera nenhum módulo anterior. Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01B

namespace BSDLeanCM.CM01C

open Complex BSDLeanCM.CM01A BSDLeanCM.CM01B

/-! ## A raiz cúbica primitiva `ω` -/

/-- `ω = exp(2πi/3)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

theorem isPrimitiveRoot_ω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem ω_sq_add : ω ^ 2 + ω + 1 = 0 := by
  have := one_add_add_sq_eq_zero isPrimitiveRoot_ω.pow_eq_one
    (isPrimitiveRoot_ω.ne_one (by norm_num))
  linear_combination this

theorem conj_ω : (starRingEnd ℂ) ω = ω ^ 2 := by
  have hn : ‖ω‖ = 1 := isPrimitiveRoot_ω.norm'_eq_one (by norm_num)
  rw [← Complex.inv_eq_conj hn]
  have h3 : ω ^ 3 = 1 := isPrimitiveRoot_ω.pow_eq_one
  have h0 : ω ≠ 0 := isPrimitiveRoot_ω.ne_zero (by norm_num)
  field_simp
  linear_combination (-1 : ℂ) * h3

theorem re_ω : ω.re = -1 / 2 := by
  have h := Complex.add_conj ω
  rw [conj_ω] at h
  have h2 : ω + ω ^ 2 = -1 := by linear_combination ω_sq_add
  rw [h2] at h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- Os elementos de `ℤ[ω]` têm coordenadas inteiras na base `1, ω`. -/
theorem exists_coords {z : ℂ} (hz : z ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) :
    ∃ a b : ℤ, z = a + b * ω := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c - b * d, a * d + b * c - b * d, by push_cast; linear_combination (↑b * ↑d) * ω_sq_add⟩

/-- Norma de `a + b ω`: `(a + bω) · conj(a + bω) = a² − ab + b²`. -/
theorem norm_coords (a b : ℤ) :
    ((a : ℂ) + b * ω) * (starRingEnd ℂ) ((a : ℂ) + b * ω) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  rw [map_add, map_mul, map_intCast, map_intCast, conj_ω]
  push_cast
  linear_combination (↑a * ↑b + ↑b ^ 2 * (ω - 1)) * ω_sq_add

/-! ## A soma de Jacobi -/

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
variable (hχ3 : χ ^ 3 = 1) (hχ : χ ≠ 1)
include hχ3 hχ

omit hχ3 hχ in
theorem jacobiSum_star : jacobiSum χ⁻¹ χ⁻¹ = (starRingEnd ℂ) (jacobiSum χ χ) := by
  rw [← MulChar.star_eq_inv, jacobiSum, jacobiSum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MulChar.star_apply, MulChar.star_apply, map_mul]
  rfl

/-- `J(χ,χ) · conj J(χ,χ) = p`. -/
theorem jacobiSum_mul_conj : jacobiSum χ χ * (starRingEnd ℂ) (jacobiSum χ χ) = p := by
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.out.ne_zero.symm
  have hχχ : χ * χ ≠ 1 := by rw [← sq]; exact chi_sq_ne_one hχ3 hχ
  have h := jacobiSum_mul_jacobiSum_inv hchar hχ hχ hχχ
  rw [jacobiSum_star, ZMod.card] at h
  exact h

/-- **CM01C.** `J(χ,χ) = a + bω` com `a, b ∈ ℤ`, `a ≡ −1`, `b ≡ 0 (mod 3)` e
`a² − ab + b² = p`. -/
theorem jacobiSum_eisenstein :
    ∃ a b : ℤ, jacobiSum χ χ = a + b * ω ∧ 3 ∣ a + 1 ∧ 3 ∣ b ∧ a ^ 2 - a * b + b ^ 2 = p := by
  have hord : orderOf χ = 3 := orderOf_eq_prime hχ3 hχ
  have hdiv : 3 ∣ Fintype.card (ZMod p) - 1 := hord ▸ MulChar.orderOf_dvd_card_sub_one _ χ
  obtain ⟨z, hz, hJ⟩ := exists_jacobiSum_eq_neg_one_add (by norm_num : 2 < 3) hχ3 hχ3 hdiv
    isPrimitiveRoot_ω
  obtain ⟨c, d, rfl⟩ := exists_coords hz
  have hJ' : jacobiSum χ χ = ((3 * d - 1 : ℤ) : ℂ) + ((3 * d - 3 * c : ℤ) : ℂ) * ω := by
    rw [hJ]
    push_cast
    linear_combination (↑d * ω + ↑c - 3 * ↑d) * ω_sq_add
  refine ⟨3 * d - 1, 3 * d - 3 * c, hJ', ⟨d, by ring⟩, ⟨d - c, by ring⟩, ?_⟩
  have hn := jacobiSum_mul_conj hχ3 hχ
  rw [hJ', norm_coords] at hn
  exact_mod_cast hn

/-- **CM01C, `a_p` em inteiros.** Para `p ∤ 6N`: `χ(N)² J(χ,χ) = c + dω` com `c, d ∈ ℤ`,
`c² − cd + d² = p` e `a_p(E_N) = d − 2c`. -/
theorem ap_eisenstein {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) :
    ∃ c d : ℤ, χ N ^ 2 * jacobiSum χ χ = c + d * ω ∧ apE p N = d - 2 * c ∧
      c ^ 2 - c * d + d ^ 2 = p := by
  obtain ⟨a, b, hJ, -, -, hab⟩ := jacobiSum_eisenstein hχ3 hχ
  obtain ⟨-, -, hN0, -⟩ := units_of_hN (p := p) hN
  obtain ⟨i, hi, hωi⟩ := isPrimitiveRoot_ω.eq_pow_of_pow_eq_one (chi_pow_three_apply hχ3 hN0)
  have hω3 : ω ^ 3 = 1 := isPrimitiveRoot_ω.pow_eq_one
  -- coordenadas de `χ(N)² J`
  obtain ⟨c, d, hcd, hnorm⟩ : ∃ c d : ℤ, χ N ^ 2 * jacobiSum χ χ = c + d * ω ∧
      c ^ 2 - c * d + d ^ 2 = p := by
    rw [← hωi, hJ, ← pow_mul]
    interval_cases i
    · exact ⟨a, b, by simp, hab⟩
    · refine ⟨b - a, -a, ?_, by rw [← hab]; ring⟩
      push_cast
      linear_combination (↑b * (ω - 1) + ↑a) * ω_sq_add
    · refine ⟨-b, a - b, ?_, by rw [← hab]; ring⟩
      push_cast
      linear_combination (↑a * ω * (ω - 1) + ↑b * ω ^ 2 * (ω - 1) + ↑b) * ω_sq_add
  refine ⟨c, d, hcd, ?_, hnorm⟩
  have h := ap_formula_re hχ3 hχ hN
  rw [hcd] at h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, re_ω,
    zero_mul, sub_zero] at h
  have : ((apE p N : ℤ) : ℝ) = ((d - 2 * c : ℤ) : ℝ) := by rw [h]; push_cast; ring
  exact_mod_cast this

end BSDLeanCM.CM01C
