/-
BSD-LEAN-CM · CM01B-01 — detector cúbico: itens complementares

`CM01B.lean` já prova a construção de `χ` (`exists_cubicChar`) e a identidade
`#{x : x³ = a} = 1 + χ(a) + χ(a)²` em `ℂ`, inclusive `a = 0` (`card_cubeRoots`).
Este arquivo acrescenta, sem alterar nenhum módulo anterior:

* item 3: para `a ≠ 0`, `χ(a) = 1 ↔ a` é um cubo (núcleo = imagem do cubo);
* item 4: para `a ≠ 0`, exatamente 3 raízes cúbicas se `a` é cubo, nenhuma caso contrário;
* item 6: `#{x : x³ = 0} = 1` (em `ℕ`);
* item 7: exemplos concretos para `p = 7, 13, 19`.

Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01B

namespace BSDLeanCM.CM01B

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) ℂ}

/-- Item 6: `0` tem exatamente uma raiz cúbica. -/
theorem card_cubeRoots_zero : (cubeRoots (0 : ZMod p)).card = 1 := by
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp [cubeRoots, pow_eq_zero_iff]

variable (hχ3 : χ ^ 3 = 1) (hχ : χ ≠ 1)
include hχ3 hχ

/-- A contagem em `ℕ`: `3` se `χ(a) = 1`, `0` caso contrário (`a ≠ 0`). -/
theorem card_cubeRoots_of_ne_zero {a : ZMod p} (ha : a ≠ 0) :
    (cubeRoots a).card = if χ a = 1 then 3 else 0 := by
  have h := card_cubeRoots hχ3 hχ a
  split_ifs with h1
  · rw [h1] at h
    norm_num at h
    exact_mod_cast h
  · rw [one_add_add_sq_eq_zero (chi_pow_three_apply hχ3 ha) h1] at h
    exact_mod_cast h

/-- Item 3: núcleo de `χ` em `(ZMod p)ˣ` = imagem do cubo. -/
theorem chi_eq_one_iff_isCube {a : ZMod p} (ha : a ≠ 0) : χ a = 1 ↔ ∃ x, x ^ 3 = a := by
  constructor
  · intro h1
    have hc := card_cubeRoots_of_ne_zero hχ3 hχ ha
    simp only [h1, ↓reduceIte] at hc
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (cubeRoots a).card)
    exact ⟨x, by simpa [cubeRoots] using hx⟩
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by rintro rfl; exact ha (by simp)
    exact chi_cube hχ3 hx

/-- Item 4: para `a ≠ 0`, `a` cubo ⇒ exatamente 3 raízes; não cubo ⇒ nenhuma. -/
theorem card_cubeRoots_trichotomy {a : ZMod p} (ha : a ≠ 0) :
    ((∃ x, x ^ 3 = a) → (cubeRoots a).card = 3) ∧
      ((¬ ∃ x, x ^ 3 = a) → (cubeRoots a).card = 0) := by
  rw [card_cubeRoots_of_ne_zero hχ3 hχ ha, ← chi_eq_one_iff_isCube hχ3 hχ ha]
  exact ⟨fun h => by simp [h], fun h => by simp [h]⟩

end BSDLeanCM.CM01B

/-! ## Item 7: exemplos concretos -/

namespace BSDLeanCM.CM01B.Examples

open BSDLeanCM.CM01B Finset

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-! Contagens calculadas por decisão finita (sem caráter). -/
example : (cubeRoots (1 : ZMod 7)).card = 3 := by decide
example : (cubeRoots (6 : ZMod 7)).card = 3 := by decide
example : (cubeRoots (2 : ZMod 7)).card = 0 := by decide
example : (cubeRoots (0 : ZMod 7)).card = 1 := by decide
example : (cubeRoots (5 : ZMod 13)).card = 3 := by decide
example : (cubeRoots (2 : ZMod 13)).card = 0 := by decide
example : (cubeRoots (7 : ZMod 19)).card = 3 := by decide
example : (cubeRoots (2 : ZMod 19)).card = 0 := by decide

/-- Para `p ∈ {7, 13, 19}` existe `χ` cúbico não trivial, e ele detecta os cubos:
`χ(cubo) = 1`, `χ(não cubo) ≠ 1`, e `#{x³ = a} = 1 + χ(a) + χ(a)²`. -/
theorem examples_7 : ∃ χ : MulChar (ZMod 7) ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 ∧
    χ 6 = 1 ∧ χ 2 ≠ 1 ∧ ((cubeRoots (2 : ZMod 7)).card : ℂ) = 1 + χ 2 + χ 2 ^ 2 := by
  obtain ⟨χ, h3, h1⟩ := exists_cubicChar (p := 7) (by norm_num)
  refine ⟨χ, h3, h1, (chi_eq_one_iff_isCube h3 h1 (by decide)).mpr ⟨3, by decide⟩, ?_,
    card_cubeRoots h3 h1 2⟩
  rw [Ne, chi_eq_one_iff_isCube h3 h1 (by decide)]
  rintro ⟨x, hx⟩
  revert x
  decide

theorem examples_13 : ∃ χ : MulChar (ZMod 13) ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 ∧
    χ 5 = 1 ∧ χ 2 ≠ 1 ∧ ((cubeRoots (2 : ZMod 13)).card : ℂ) = 1 + χ 2 + χ 2 ^ 2 := by
  obtain ⟨χ, h3, h1⟩ := exists_cubicChar (p := 13) (by norm_num)
  refine ⟨χ, h3, h1, (chi_eq_one_iff_isCube h3 h1 (by decide)).mpr ⟨7, by decide⟩, ?_,
    card_cubeRoots h3 h1 2⟩
  rw [Ne, chi_eq_one_iff_isCube h3 h1 (by decide)]
  rintro ⟨x, hx⟩
  revert x
  decide

theorem examples_19 : ∃ χ : MulChar (ZMod 19) ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 ∧
    χ 7 = 1 ∧ χ 2 ≠ 1 ∧ ((cubeRoots (2 : ZMod 19)).card : ℂ) = 1 + χ 2 + χ 2 ^ 2 := by
  obtain ⟨χ, h3, h1⟩ := exists_cubicChar (p := 19) (by norm_num)
  refine ⟨χ, h3, h1, (chi_eq_one_iff_isCube h3 h1 (by decide)).mpr ⟨4, by decide⟩, ?_,
    card_cubeRoots h3 h1 2⟩
  rw [Ne, chi_eq_one_iff_isCube h3 h1 (by decide)]
  rintro ⟨x, hx⟩
  revert x
  decide

end BSDLeanCM.CM01B.Examples
