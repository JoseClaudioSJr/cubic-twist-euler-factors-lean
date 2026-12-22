/-
BSD-LEAN-CM · CM01A

Para um primo `p ≡ 2 (mod 3)` e a curva `E_N : y² = x³ − 432 N²` sobre `ZMod p`:

* `x ↦ x³` é bijetiva em `ZMod p` (inversa `x ↦ x ^ k`, `k = (2p − 1)/3`);
* há exatamente `p` soluções afins;
* com o ponto no infinito há `p + 1` pontos, no tipo oficial do Mathlib
  `WeierstrassCurve.Affine.Point`, quando `p ∤ 6N`;
* o traço local `a_p = p + 1 − #E_N(𝔽_p)` é zero.

A contagem afim não depende de `p ∤ 6N`; essa hipótese só é usada para a
não singularidade (`Δ = −2¹²·3⁹·N⁴ ≠ 0`), que é o que o Mathlib exige para
identificar `Point` com `Option (soluções afins)`.

Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib

namespace BSDLeanCM.CM01A

open WeierstrassCurve

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## 1. A raiz cúbica em `ZMod p` para `p ≡ 2 (mod 3)` -/

/-- O expoente `k = (2p − 1)/3`. -/
def cubeInvExp (p : ℕ) : ℕ := (2 * p - 1) / 3

/-- `3k = 2(p − 1) + 1` quando `p ≡ 2 (mod 3)`. -/
theorem cubeInvExp_spec {p : ℕ} (h3 : p % 3 = 2) :
    3 * cubeInvExp p = 2 * (p - 1) + 1 := by
  unfold cubeInvExp
  omega

/-- A inversa da aplicação cubo: `x ↦ x ^ k`. -/
def cubeInv (p : ℕ) (x : ZMod p) : ZMod p := x ^ cubeInvExp p

/-- Fermat na forma `x ^ (2(p−1)+1) = x`, válida também para `x = 0`. -/
theorem pow_two_mul_pred_succ (x : ZMod p) : x ^ (2 * (p - 1) + 1) = x := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have h : 2 * (p - 1) + 1 = p + (p - 1) := by omega
  rw [h, pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel hp1, ZMod.pow_card]

/-- `x ^ (3k) = x` para todo `x : ZMod p`. -/
theorem pow_three_mul_cubeInvExp (h3 : p % 3 = 2) (x : ZMod p) :
    x ^ (3 * cubeInvExp p) = x := by
  rw [cubeInvExp_spec h3, pow_two_mul_pred_succ]

theorem cubeInv_right (h3 : p % 3 = 2) (x : ZMod p) : cubeInv p x ^ 3 = x := by
  rw [cubeInv, ← pow_mul, mul_comm, pow_three_mul_cubeInvExp h3]

theorem cubeInv_left (h3 : p % 3 = 2) (x : ZMod p) : cubeInv p (x ^ 3) = x := by
  rw [cubeInv, ← pow_mul, pow_three_mul_cubeInvExp h3]

/-- A aplicação cubo é bijetiva em `ZMod p` quando `p ≡ 2 (mod 3)`. -/
theorem cube_bijective (h3 : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨cubeInv p, cubeInv_left h3, cubeInv_right h3⟩

/-! ## 2. Soluções afins de `y² = x³ − 432 N²` -/

/-- A constante `432 N²` em `ZMod p`. -/
def cN (p : ℕ) (N : ℤ) : ZMod p := 432 * (N : ZMod p) ^ 2

/-- O modelo explícito das soluções afins de `y² = x³ − 432 N²`. -/
def AffineSolutions (p : ℕ) (N : ℤ) : Type :=
  {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - cN p N}

/-- Equivalência entre as soluções afins e `ZMod p`: `(x, y) ↦ y`,
com inversa `y ↦ ((y² + 432N²)^k, y)`. -/
def affineEquiv (h3 : p % 3 = 2) (N : ℤ) : AffineSolutions p N ≃ ZMod p where
  toFun s := s.1.2
  invFun y := ⟨(cubeInv p (y ^ 2 + cN p N), y), by
    simp only [cubeInv_right h3, add_sub_cancel_right]⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    simp only at h
    apply Subtype.ext
    simp only [h, sub_add_cancel, cubeInv_left h3]
  right_inv _ := rfl

instance (N : ℤ) : Finite (AffineSolutions p N) :=
  Subtype.finite

/-- Existem exatamente `p` soluções afins (sem precisar de `p ∤ 6N`). -/
theorem affine_card (h3 : p % 3 = 2) (N : ℤ) : Nat.card (AffineSolutions p N) = p := by
  rw [Nat.card_congr (affineEquiv h3 N), Nat.card_eq_fintype_card, ZMod.card]

/-- O modelo de contagem: `none` é o ponto no infinito. -/
abbrev CountModel (p : ℕ) (N : ℤ) : Type := Option (AffineSolutions p N)

theorem countModel_card (h3 : p % 3 = 2) (N : ℤ) : Nat.card (CountModel p N) = p + 1 := by
  rw [Finite.card_option, affine_card h3]

/-- O traço local do modelo. -/
noncomputable def localTrace (p : ℕ) (N : ℤ) : ℤ := (p : ℤ) + 1 - Nat.card (CountModel p N)

theorem localTrace_eq_zero (h3 : p % 3 = 2) (N : ℤ) : localTrace p N = 0 := by
  rw [localTrace, countModel_card h3]
  push_cast
  ring

/-! ## 3. A curva de Weierstrass oficial do Mathlib -/

/-- `E_N : y² = x³ − 432 N²` como `WeierstrassCurve (ZMod p)`. -/
def curve (p : ℕ) (N : ℤ) : WeierstrassCurve (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -cN p N }

/-- Discriminante: `Δ = −2¹²·3⁹·N⁴`. -/
theorem curve_Δ (N : ℤ) : (curve p N).Δ = -(2 ^ 12 * 3 ^ 9 * (N : ZMod p) ^ 4) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve, cN]
  ring

/-- Não singularidade quando `p ∤ 6N`. -/
theorem curve_Δ_ne_zero {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) : (curve p N).Δ ≠ 0 := by
  have h6 : (6 : ZMod p) * (N : ZMod p) ≠ 0 := by
    intro h
    apply hN
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  have h6' : (6 : ZMod p) = 2 * 3 := by norm_num
  rw [h6'] at h6
  have h2 : (2 : ZMod p) ≠ 0 := fun h => h6 (by rw [h]; ring)
  have h3 : (3 : ZMod p) ≠ 0 := fun h => h6 (by rw [h]; ring)
  have hN' : (N : ZMod p) ≠ 0 := fun h => h6 (by rw [h]; ring)
  rw [curve_Δ, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ hN')

theorem curve_isElliptic {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) : (curve p N).IsElliptic :=
  (curve p N).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr (curve_Δ_ne_zero hN))

/-- A equação oficial de Mathlib coincide com `y² = x³ − 432 N²`. -/
theorem curve_equation_iff (N : ℤ) (x y : ZMod p) :
    (curve p N).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - cN p N := by
  rw [Affine.equation_iff]
  simp only [curve, zero_mul, add_zero, sub_eq_add_neg]

/-- Equivalência entre o tipo oficial de pontos `(curve p N).toAffine.Point`
e o modelo `Option AffineSolutions` (com `none` = ponto no infinito). -/
noncomputable def officialEquiv {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) :
    (curve p N).toAffine.Point ≃ CountModel p N :=
  haveI := curve_isElliptic hN
  (Affine.pointEquiv (curve p N).toAffine).trans
    (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy => curve_equation_iff N xy.1 xy.2))

/-- `#E_N(𝔽_p) = p + 1` no tipo oficial do Mathlib. -/
theorem official_card (h3 : p % 3 = 2) {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) :
    Nat.card (curve p N).toAffine.Point = p + 1 := by
  rw [Nat.card_congr (officialEquiv hN), countModel_card h3]

/-- `a_p = p + 1 − #E_N(𝔽_p) = 0` no tipo oficial do Mathlib. -/
theorem official_localTrace_eq_zero (h3 : p % 3 = 2) {N : ℤ} (hN : ¬ (p : ℤ) ∣ 6 * N) :
    (p : ℤ) + 1 - Nat.card (curve p N).toAffine.Point = 0 := by
  rw [official_card h3 hN]
  push_cast
  ring

end BSDLeanCM.CM01A
