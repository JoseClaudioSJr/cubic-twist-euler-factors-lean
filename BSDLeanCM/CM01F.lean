/-
BSD-LEAN-CM · CM01F — O-D2: remoção de fatores cúbicos

1. Invariância (caso `c₄ = 0`): se `c₄(W) = 0`, então `(C • W).localPolynomial R = W.localPolynomial R`
   para toda troca de variáveis `C`. Não há caso multiplicativo; o caso bom usa
   `CM01E.good_and_card_of_smul` nos dois sentidos.
2. `E_{m³M} ≅ E_M` sobre `ℚ_v` por `u = m` (`X = m²X′`, `Y = m³Y′`), para `m ≠ 0`. Logo os polinômios
   locais e os fatores de Euler coincidem em todo lugar, e `L(E_{m³M}) = L(E_M)` como série de
   Dirichlet formal.
3. Classificação em todo lugar `v` para todo `N ≠ 0`: com `p = pv v` e `M = N / p^{3⌊v_p(N)/3⌋}`,
   o polinômio local é o da classificação de CM01E aplicada a `M` (que tem `v_p(M) < 3`).

Não altera nenhum módulo anterior. Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01E

namespace BSDLeanCM.CM01F

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain NumberField
open BSDLeanCM.CM01A BSDLeanCM.EulerBridge BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01B
  BSDLeanCM.CM01BGlobal BSDLeanCM.CM01D BSDLeanCM.CM01E

/-! ## 1. Invariância do polinômio local quando `c₄ = 0` -/

section Generic

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem not_mult_of_c₄ (W : WeierstrassCurve K) [IsMinimal R W] (hc4 : W.c₄ = 0) :
    ¬ W.HasMultiplicativeReduction R := fun h => by
  have := h.multiplicativeReduction
  rw [hc4, map_zero] at this
  exact zero_ne_one this

/-- **Invariância.** Se `c₄(W) = 0`, o polinômio local oficial não muda por troca de variáveis. -/
theorem localPolynomial_smul_of_c₄ (W : WeierstrassCurve K) (hc4 : W.c₄ = 0)
    (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  classical
  set C₀ : VariableChange K := (W.exists_isMinimal R).choose with hC₀
  set C₁ : VariableChange K := ((C • W).exists_isMinimal R).choose with hC₁
  have h1 : W.minimal R = C₀ • W := rfl
  have h2 : (C • W).minimal R = C₁ • (C • W) := rfl
  have h21 : (C • W).minimal R = (C₁ * C * C₀⁻¹) • W.minimal R := by
    rw [h2, h1, mul_smul, inv_smul_smul, mul_smul]
  have h12 : W.minimal R = (C₁ * C * C₀⁻¹)⁻¹ • (C • W).minimal R := by
    rw [h21, inv_smul_smul]
  have hc1 : (W.minimal R).c₄ = 0 := by rw [h1, variableChange_c₄, hc4, mul_zero]
  have hc2 : ((C • W).minimal R).c₄ = 0 := by
    rw [h2, variableChange_c₄, variableChange_c₄, hc4, mul_zero, mul_zero]
  have hm1 := not_mult_of_c₄ (R := R) _ hc1
  have hm2 := not_mult_of_c₄ (R := R) _ hc2
  have hs1 : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hm1 h.toHasMultiplicativeReduction
  have hs2 : ¬ ((C • W).minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hm2 h.toHasMultiplicativeReduction
  by_cases hg : (W.minimal R).HasGoodReduction R
  · obtain ⟨hg2, hcard⟩ := good_and_card_of_smul (R := R) (hgood := hg) (W.minimal R)
      ((C • W).minimal R) (C₁ * C * C₀⁻¹) h21
    unfold localPolynomial
    rw [ite_eq_left_of_eq_true _ _ (eq_true hg2), ite_eq_left_of_eq_true _ _ (eq_true hg), hcard]
  · have hg2 : ¬ ((C • W).minimal R).HasGoodReduction R := fun h =>
      hg (good_and_card_of_smul (R := R) (hgood := h) ((C • W).minimal R) (W.minimal R)
        _ h12).1
    unfold localPolynomial
    simp only [hg, hg2, hm1, hm2, hs1, hs2, ite_false]

end Generic

/-! ## 2. `E_{m³M} ≅ E_M` -/

variable (v : HeightOneSpectrum (𝓞 ℚ))

local notation "Rv" => v.adicCompletionIntegers ℚ
local notation "Kv" => v.adicCompletion ℚ

theorem intCast_ne_zero_Kv {m : ℤ} (hm : m ≠ 0) : (m : Kv) ≠ 0 := by
  intro h
  have : algebraMap ℚ Kv (m : ℚ) = algebraMap ℚ Kv 0 := by rw [map_intCast, map_zero, h]
  exact hm (by exact_mod_cast (algebraMap ℚ Kv).injective this)

/-- A troca `X = m²X′`, `Y = m³Y′`. -/
noncomputable def Cm {m : ℤ} (hm : m ≠ 0) : VariableChange Kv :=
  ⟨Units.mk0 (m : Kv) (intCast_ne_zero_Kv v hm), 0, 0, 0⟩

theorem Cm_smul {m : ℤ} (hm : m ≠ 0) (M : ℤ) : Cm v hm • curveKv v (m ^ 3 * M) = curveKv v M := by
  have h := intCast_ne_zero_Kv v hm
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Cm, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, curveKv, curveRat, baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_intCast,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  · ring
  · ring
  · ring
  · ring
  · push_cast
    field_simp
    ring

/-- **O-D2.** Em todo lugar, `E_{m³M}` e `E_M` têm o mesmo polinômio local oficial. -/
theorem localPolynomial_cube {m : ℤ} (hm : m ≠ 0) (M : ℤ) :
    (curveKv v (m ^ 3 * M)).localPolynomial Rv = (curveKv v M).localPolynomial Rv := by
  rw [← localPolynomial_smul_of_c₄ (curveKv v (m ^ 3 * M)) (curveKv_c₄ v _) (Cm v hm),
    Cm_smul]

theorem localEulerFactor_cube {m : ℤ} (hm : m ≠ 0) (M : ℤ) :
    (curveKv v (m ^ 3 * M)).localEulerFactor Rv = (curveKv v M).localEulerFactor Rv := by
  rw [localEulerFactor, localPowerSeries, localPolynomial_cube v hm, ← localPowerSeries,
    ← localEulerFactor]

/-- **Consequência global.** `L(E_{m³M}) = L(E_M)` como série de Dirichlet formal do Mathlib. -/
theorem LFunction_cube {m : ℤ} (hm : m ≠ 0) (M : ℤ) :
    (curveRat (m ^ 3 * M)).LFunction = (curveRat M).LFunction := by
  unfold LFunction
  congr 1
  funext w
  exact localEulerFactor_cube w hm M

/-! ## 3. Classificação em todo lugar, para todo `N ≠ 0` -/

/-- Classificação local: basta `v_p(N) < 3` no primo `p` de `v` (versão local de
`CM01E.localPolynomial_cubeFree`). -/
theorem localPolynomial_of_val_lt {N : ℤ} (hN0 : N ≠ 0) (hlt : padicValInt (pv v) N < 3) :
    (curveKv v N).localPolynomial Rv =
      if ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N then
        1 - Polynomial.C (apE (pv v) N) * X + Polynomial.C ((pv v : ℕ) : ℤ) * X ^ 2
      else if pv v = 2 ∧ Odd N then 1 + Polynomial.C 2 * X ^ 2
      else 1 := by
  by_cases hgood : ((pv v : ℕ) : ℤ) ∣ 6 * N
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hgood))]
    by_cases h2 : pv v = 2 ∧ Odd N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact localPolynomial_two_odd v h2.1 h2.2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      refine localPolynomial_additive v hN0 ?_
      by_cases h3 : pv v = 3
      · exact Or.inl h3
      · right
        have hp := (fact_pv v).out
        have hdvd : ((pv v : ℕ) : ℤ) ∣ N := by
          by_cases hp2 : pv v = 2
          · have hev : ¬ Odd N := fun h => h2 ⟨hp2, h⟩
            rw [Int.not_odd_iff_even] at hev
            rw [hp2]; exact even_iff_two_dvd.mp hev
          · have hcop : IsCoprime ((pv v : ℕ) : ℤ) 6 := by
              rw [Int.isCoprime_iff_gcd_eq_one]
              have : Nat.Coprime (pv v) 6 := by
                rw [show (6 : ℕ) = 2 * 3 by rfl]
                refine Nat.Coprime.mul_right ?_ ?_
                · exact (Nat.coprime_primes hp Nat.prime_two).mpr hp2
                · exact (Nat.coprime_primes hp Nat.prime_three).mpr h3
              exact_mod_cast this
            exact hcop.dvd_of_dvd_mul_left hgood
        have hpos : padicValInt (pv v) N ≠ 0 := by
          rw [Ne, padicValInt.eq_zero_iff]
          push Not
          exact ⟨hp.one_lt.ne', hN0, hdvd⟩
        omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
    exact localPolynomial_good v N hgood

/-- A parte de `N` sem a maior potência cúbica de `p` que divide `N`. -/
noncomputable def cubeReduce (p : ℕ) (N : ℤ) : ℤ := N / (p : ℤ) ^ (3 * (padicValInt p N / 3))

theorem cubeReduce_spec {p : ℕ} [hp : Fact p.Prime] {N : ℤ} (hN0 : N ≠ 0) :
    N = ((p : ℤ) ^ (padicValInt p N / 3)) ^ 3 * cubeReduce p N ∧ cubeReduce p N ≠ 0 ∧
      padicValInt p (cubeReduce p N) < 3 := by
  set k := padicValInt p N / 3 with hk
  have hdvd : (p : ℤ) ^ (3 * k) ∣ N :=
    (pow_dvd_pow _ (by omega)).trans (padicValInt_dvd N)
  have hp0 : ((p : ℤ) ^ (3 * k)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hN : N = (p : ℤ) ^ (3 * k) * cubeReduce p N := by
    rw [cubeReduce, ← hk, Int.mul_ediv_cancel' hdvd]
  have hM0 : cubeReduce p N ≠ 0 := by
    intro h; rw [h, mul_zero] at hN; exact hN0 hN
  refine ⟨by rw [← pow_mul, mul_comm k 3]; exact hN, hM0, ?_⟩
  have hv := congrArg (padicValInt p) hN
  rw [padicValInt.mul hp0 hM0] at hv
  have hpk : padicValInt p ((p : ℤ) ^ (3 * k)) = 3 * k := by
    rw [show ((p : ℤ) ^ (3 * k)) = (((p ^ (3 * k) : ℕ)) : ℤ) by push_cast; rfl, padicValInt.of_nat,
      padicValNat.prime_pow]
  omega

/-- **Classificação para todo `N ≠ 0`.** Com `p = pv v` e `M = cubeReduce p N` (`N = p^{3k}M`,
`v_p(M) < 3`), o polinômio local oficial de `E_N` em `v` é:
* `1 − a_p(E_M) T + pT²` se `p ∤ 6M`;
* `1 + 2T²` se `p = 2` e `M` ímpar;
* `1` caso contrário. -/
theorem localPolynomial_general {N : ℤ} (hN0 : N ≠ 0) :
    (curveKv v N).localPolynomial Rv =
      let M := cubeReduce (pv v) N
      if ¬ ((pv v : ℕ) : ℤ) ∣ 6 * M then
        1 - Polynomial.C (apE (pv v) M) * X + Polynomial.C ((pv v : ℕ) : ℤ) * X ^ 2
      else if pv v = 2 ∧ Odd M then 1 + Polynomial.C 2 * X ^ 2
      else 1 := by
  obtain ⟨hN, hM0, hlt⟩ := cubeReduce_spec (p := pv v) hN0
  have hm : ((pv v : ℕ) : ℤ) ^ (padicValInt (pv v) N / 3) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (fact_pv v).out.ne_zero)
  conv_lhs => rw [hN]
  rw [localPolynomial_cube v hm]
  exact localPolynomial_of_val_lt v hM0 hlt

end BSDLeanCM.CM01F
