/-
BSD-LEAN-CM · CM01E — fechamento mínimo dos fatores locais (O-D1: o primo 2 com `N` ímpar)

Para `N` ímpar, `E_N : Y² = X³ − 432N²` é isomorfa, pela troca `X = 4x`, `Y = 8y + 4`
(`u = 2, r = 0, s = 0, t = 4` na convenção do Mathlib), ao modelo integral

    y² + y = x³ − e,   e = (27N² + 1)/4 ∈ ℤ,

de discriminante `−3⁹N⁴`, unidade em `ℤ₂`. A redução `y² + y = x³ + 1` sobre `𝔽₂` tem 3 pontos,
logo `a₂ = 0` e o polinômio local oficial em `2` é `1 + 2T²`.

Inclui uma generalização (cópia adaptada, sem alterar o congelado) de
`EulerBridge.minimal_good_and_card`: vale para qualquer modelo minimal `W' = C • W`, não só para
`W.minimal R`.

Não altera nenhum módulo anterior. Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01D
import BSDLeanCM.CM01BGlobal

namespace BSDLeanCM.CM01E

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain NumberField
open BSDLeanCM.CM01A BSDLeanCM.EulerBridge BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01B
  BSDLeanCM.CM01BGlobal BSDLeanCM.CM01D

/-! ## 1. Generalização de `minimal_good_and_card` -/

section Generic

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- Se `W` tem boa redução e `W' = C • W` é minimal, então `W'` tem boa redução e as
fibras especiais têm o mesmo número de pontos. -/
theorem good_and_card_of_smul (W W' : WeierstrassCurve K) [hgood : HasGoodReduction R W]
    [hmin : IsMinimal R W'] (C : VariableChange K) (hW' : W' = C • W) :
    ∃ hg : HasGoodReduction R W',
      haveI := hg
      haveI : (W'.reduction R).IsElliptic :=
        (hasGoodReduction_iff_isElliptic_reduction _).mp hg
      Nat.card (W'.reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
  have hvalW : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1 :=
    hgood.goodReduction
  -- (1) boa redução de `W'`
  have hval' : valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ = 1 := by
    have hmax := (IsMinimal.val_Δ_maximal (R := R) (W := W'))
    have hj : C⁻¹ • W' = W := by rw [hW', inv_smul_smul]
    have hPj : IsIntegral R (C⁻¹ • W') := by rw [hj]; infer_instance
    have hle : valuation_Δ_aux R ((1 : VariableChange K) • W') ≤
        valuation_Δ_aux R (C⁻¹ • W') := by
      have : valuation_Δ_aux R (C⁻¹ • W') = ⟨1, le_rfl⟩ :=
        Subtype.ext (by simp only [hj, valuation_Δ_aux_eq_of_isIntegral, hvalW])
      rw [this]
      exact Subtype.coe_le_coe.mp (valuation_Δ_aux R _).2
    have hge := hmax.2 hPj hle
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ := by
      have := (Subtype.coe_le_coe.mpr hge)
      simp only [hj, valuation_Δ_aux_eq_of_isIntegral, hvalW, one_smul] at this
      exact this
    exact le_antisymm (by
      rw [← integralModel_Δ_eq R W']
      exact valuation_le_one _ _) h1
  have hg : HasGoodReduction R W' := ⟨hval'⟩
  refine ⟨hg, ?_⟩
  -- (2) `u` é unidade de `R`
  have hδ := isUnit_integralModel_Δ (R := R) W
  have hδ' := isUnit_integralModel_Δ (R := R) W'
  obtain ⟨v, hv⟩ : ∃ v : Rˣ, algebraMap R K v = C.u := by
    refine exists_unit_of_pow_twelve (a := hδ.unit * hδ'.unit⁻¹) ?_
    have hΔ : W'.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * W.Δ := by
      rw [hW', variableChange_Δ]
    have hne : W'.Δ ≠ 0 := by
      rw [← integralModel_Δ_eq R W']
      exact (hδ'.map (algebraMap R K)).ne_zero
    rw [Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec,
      integralModel_Δ_eq, integralModel_Δ_eq, hΔ, Units.val_inv_eq_inv_val]
    have hu : (C.u : K) ≠ 0 := C.u.ne_zero
    have hWΔ : W.Δ ≠ 0 := by
      rw [← integralModel_Δ_eq R W]
      exact (hδ.map (algebraMap R K)).ne_zero
    field_simp
  -- (3) a mudança de variáveis desce a `R`
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (R := R) (W := W)
    (W' := W') (CK := C) hW'.symm hv
  -- (4) modelos integrais
  have hint : integralModel R W' = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    dsimp only
    have e1 := baseChange_integralModel_eq R W'
    have e2 := baseChange_integralModel_eq R W
    simp only [baseChange] at e1 e2
    rw [e1, ← map_variableChange, e2, hW']
    rw [← hCR]
    rfl
  -- (5) reduções
  have hred : W'.reduction R = (CR.map (residue R)) • (W.reduction R) := by
    simp only [reduction, hint, map_variableChange]
  have : (W.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction _).mp hgood
  simp only [hred]
  exact card_point_variableChange (W.reduction R) (CR.map (residue R))

end Generic

/-! ## 2. O modelo `y² + y = x³ + c` -/

/-- `y² + y = x³ + c`. -/
def oddW (A : Type*) [CommRing A] (c : A) : WeierstrassCurve A :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := c }

theorem oddW_Δ {A : Type*} [CommRing A] (c : A) : (oddW A c).Δ = -27 * (1 + 4 * c) ^ 2 := by
  simp only [oddW, Δ, b₂, b₄, b₆, b₈]
  ring

theorem oddW_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (c : A) :
    (oddW A c).map f = oddW B (f c) := by
  ext <;> simp [oddW]

/-- Sobre `𝔽₂`, `y² + y = x³ + c` é não singular (`Δ = 1`). -/
theorem oddW_Δ_two (c : ZMod 2) : (oddW (ZMod 2) c).Δ = 1 := by
  rw [oddW_Δ]; revert c; decide

theorem oddW_isElliptic_two (c : ZMod 2) : (oddW (ZMod 2) c).IsElliptic :=
  (oddW (ZMod 2) c).isElliptic_iff.mpr (by rw [oddW_Δ_two]; exact isUnit_one)

/-- `y² + y = x³ + 1` sobre `𝔽₂` tem 3 pontos: `(1,0)`, `(1,1)` e o infinito. -/
theorem card_oddW_two_one : Nat.card (oddW (ZMod 2) 1).toAffine.Point = 3 := by
  have := oddW_isElliptic_two 1
  have e : {xy : ZMod 2 × ZMod 2 // (oddW (ZMod 2) 1).toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + 1} :=
    Equiv.subtypeEquivRight fun xy => by
      rw [Affine.equation_iff]
      simp [oddW]
  rw [Nat.card_congr ((Affine.pointEquiv (oddW (ZMod 2) 1).toAffine).trans
    (Equiv.optionCongr e)), Nat.card_eq_fintype_card, Fintype.card_option]
  decide

/-! ## 3. `e = (27N² + 1)/4` -/

/-- `e(N) = (27N² + 1)/4` (divisão inteira; exata para `N` ímpar). -/
def eOdd (N : ℤ) : ℤ := (27 * N ^ 2 + 1) / 4

theorem eOdd_spec {N : ℤ} (hN : Odd N) :
    ∃ k : ℤ, N = 2 * k + 1 ∧ eOdd N = 27 * k ^ 2 + 27 * k + 7 := by
  obtain ⟨k, rfl⟩ := hN
  refine ⟨k, rfl, ?_⟩
  have : 27 * (2 * k + 1) ^ 2 + 1 = 4 * (27 * k ^ 2 + 27 * k + 7) := by ring
  rw [eOdd, this, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem four_mul_eOdd {N : ℤ} (hN : Odd N) : 4 * eOdd N = 27 * N ^ 2 + 1 := by
  obtain ⟨k, rfl, he⟩ := eOdd_spec hN
  rw [he]; ring

/-- `e` é ímpar, logo `−e ≡ 1 (mod 2)`. -/
theorem neg_eOdd_zmod_two {N : ℤ} (hN : Odd N) : ((-eOdd N : ℤ) : ZMod 2) = 1 := by
  obtain ⟨k, -, he⟩ := eOdd_spec hN
  rw [he]
  push_cast
  generalize (k : ZMod 2) = t
  revert t
  decide

/-! ## 4. `E_N` no lugar acima de `2`, `N` ímpar -/

variable (v : HeightOneSpectrum (𝓞 ℚ))

local notation "Rv" => v.adicCompletionIntegers ℚ
local notation "Kv" => v.adicCompletion ℚ

/-- O modelo integral `y² + y = x³ − e` sobre `v.adicCompletionIntegers ℚ`. -/
noncomputable def oddR (N : ℤ) : WeierstrassCurve Rv := oddW Rv ((-eOdd N : ℤ) : Rv)

/-- O mesmo modelo sobre `v.adicCompletion ℚ`. -/
noncomputable abbrev oddK (N : ℤ) : WeierstrassCurve Kv := (oddR v N).baseChange Kv

instance (N : ℤ) : IsIntegral Rv (oddK v N) := ⟨⟨oddR v N, rfl⟩⟩

theorem two_ne_zero_Kv : (2 : Kv) ≠ 0 := by
  intro h
  have : algebraMap ℚ Kv 2 = algebraMap ℚ Kv 0 := by rw [map_ofNat, map_zero, h]
  exact absurd ((algebraMap ℚ Kv).injective this) (by norm_num)

/-- A troca de variáveis `X = 4x`, `Y = 8y + 4`. -/
noncomputable def C2 : VariableChange Kv :=
  ⟨Units.mk0 2 (two_ne_zero_Kv v), 0, 0, 4⟩

/-- `C2 • E_N = (y² + y = x³ − e)` para `N` ímpar. -/
theorem C2_smul {N : ℤ} (hN : Odd N) : C2 v • curveKv v N = oddK v N := by
  have h2 := two_ne_zero_Kv v
  have h4 : (4 : Kv) * ((eOdd N : ℤ) : Kv) = 27 * (N : Kv) ^ 2 + 1 := by
    have := congrArg (fun z : ℤ => (z : Kv)) (four_mul_eOdd hN)
    push_cast at this
    exact this
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [C2, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, curveKv, curveRat, oddK, oddR, oddW, baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_one, map_intCast,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  · ring
  · ring
  · field_simp; norm_num
  · ring
  · push_cast
    field_simp
    linear_combination (16 : Kv) * h4

theorem integralModel_oddK (N : ℤ) : integralModel Rv (oddK v N) = oddR v N := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective Rv Kv)
  have := baseChange_integralModel_eq Rv (oddK v N)
  simp only [baseChange] at this
  exact this

/-- Redução de `oddR` ao corpo `ZMod (pv v)`. -/
theorem oddR_map_residue (N : ℤ) :
    (oddR v N).map (((residueEquiv v : _ ≃+* ZMod (pv v)) : ResidueField Rv →+* _).comp
      (residue Rv)) = oddW (ZMod (pv v)) ((-eOdd N : ℤ) : ZMod (pv v)) := by
  rw [oddR, oddW_map, map_intCast]

/-- Em `ZMod q` com `q = 2`, o modelo é não singular e tem 3 pontos. -/
theorem oddW_zmod_facts {q : ℕ} (hq : q = 2) {N : ℤ} (hN : Odd N) :
    (oddW (ZMod q) ((-eOdd N : ℤ) : ZMod q)).Δ ≠ 0 ∧
      Nat.card (oddW (ZMod q) ((-eOdd N : ℤ) : ZMod q)).toAffine.Point = 3 := by
  subst hq
  rw [neg_eOdd_zmod_two hN, oddW_Δ_two]
  exact ⟨one_ne_zero, card_oddW_two_one⟩

theorem oddR_Δ_notMem (hv : pv v = 2) {N : ℤ} (hN : Odd N) :
    (oddR v N).Δ ∉ maximalIdeal Rv := by
  intro hmem
  have h0 : residue Rv (oddR v N).Δ = 0 := (residue_eq_zero_iff _).mpr hmem
  apply (oddW_zmod_facts hv hN).1
  rw [← oddR_map_residue, map_Δ, RingHom.comp_apply, h0, map_zero]

theorem oddK_valuation_Δ (hv : pv v = 2) {N : ℤ} (hN : Odd N) :
    HeightOneSpectrum.valuation Kv (IsDiscreteValuationRing.maximalIdeal Rv) (oddK v N).Δ = 1 := by
  rw [← integralModel_Δ_eq Rv (oddK v N), integralModel_oddK]
  exact valuation_algebraMap_eq_one (oddR_Δ_notMem v hv hN)

theorem oddK_hasGoodReduction (hv : pv v = 2) {N : ℤ} (hN : Odd N) :
    HasGoodReduction Rv (oddK v N) :=
  haveI := isMinimal_of_valuation_Δ_eq_one (R := Rv) (oddK v N) (oddK_valuation_Δ v hv hN)
  ⟨oddK_valuation_Δ v hv hN⟩

theorem card_reduction_oddK (hv : pv v = 2) {N : ℤ} (hN : Odd N) :
    haveI := oddK_hasGoodReduction v hv hN
    haveI : ((oddK v N).reduction Rv).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction _).mp (oddK_hasGoodReduction v hv hN)
    Nat.card ((oddK v N).reduction Rv).toAffine.Point = 3 := by
  have := oddK_hasGoodReduction v hv hN
  have : ((oddK v N).reduction Rv).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction _).mp (oddK_hasGoodReduction v hv hN)
  rw [← card_point_map (residueEquiv v)]
  have hred : ((oddK v N).reduction Rv).map
      ((residueEquiv v : _ ≃+* ZMod (pv v)) : ResidueField Rv →+* ZMod (pv v)) =
      oddW (ZMod (pv v)) ((-eOdd N : ℤ) : ZMod (pv v)) := by
    rw [reduction, integralModel_oddK, WeierstrassCurve.map_map, oddR_map_residue]
  rw [hred]
  exact (oddW_zmod_facts hv hN).2

/-- **O-D1 fechada.** No lugar acima de `2`, para `N` ímpar, o polinômio local oficial de `E_N`
é `1 + 2T²` (boa redução, `a₂ = 0`). -/
theorem localPolynomial_two_odd (hv : pv v = 2) {N : ℤ} (hN : Odd N) :
    (curveKv v N).localPolynomial Rv = 1 + Polynomial.C 2 * X ^ 2 := by
  classical
  have := oddK_hasGoodReduction v hv hN
  set C₀ : VariableChange Kv := ((curveKv v N).exists_isMinimal Rv).choose with hC₀
  have hmin : (curveKv v N).minimal Rv = (C₀ * (C2 v)⁻¹) • oddK v N := by
    rw [← C2_smul v hN, mul_smul, inv_smul_smul]
    rfl
  obtain ⟨hg, hcard⟩ := good_and_card_of_smul (R := Rv) (oddK v N) ((curveKv v N).minimal Rv)
    (C₀ * (C2 v)⁻¹) hmin
  have hc := card_reduction_oddK v hv hN
  unfold localPolynomial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), card_residueField_v, hcard, hc, hv]
  simp only [Nat.cast_ofNat]
  norm_num

theorem localEulerFactor_two_odd (hv : pv v = 2) {N : ℤ} (hN : Odd N) :
    (curveKv v N).localEulerFactor Rv =
      ArithmeticFunction.ofPowerSeries 2
        (PowerSeries.invOfUnit (1 + Polynomial.C 2 * X ^ 2 : ℤ[X]) 1) := by
  rw [localEulerFactor, localPowerSeries, localPolynomial_two_odd v hv hN, card_residueField_v, hv]

/-! ## 5. Classificação para `N` livre de cubos -/

/-- **Fechamento mínimo.** Para `N ≠ 0` livre de cubos (`v_p(N) < 3` para todo primo `p`), o
polinômio local oficial de `E_N` em todo lugar finito `v` de `ℚ` é:
* `1 − a_p T + pT²` se `p ∤ 6N` (boa redução; `a_p = p + 1 − #E_N(𝔽_p)`);
* `1 + 2T²` se `p = 2` e `N` ímpar (boa redução, `a₂ = 0`);
* `1` nos demais casos (`p = 3`, ou `p ∣ N`: redução aditiva). -/
theorem localPolynomial_cubeFree {N : ℤ} (hN0 : N ≠ 0)
    (hcf : ∀ p : ℕ, p.Prime → padicValInt p N < 3) :
    (curveKv v N).localPolynomial Rv =
      if ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N then
        1 - Polynomial.C (apE (pv v) N) * X + Polynomial.C ((pv v : ℕ) : ℤ) * X ^ 2
      else if pv v = 2 ∧ Odd N then 1 + Polynomial.C 2 * X ^ 2
      else 1 := by
  by_cases hgood : ((pv v : ℕ) : ℤ) ∣ 6 * N
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ((not_not.mpr hgood)))]
    by_cases h2 : pv v = 2 ∧ Odd N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (h2))]
      exact localPolynomial_two_odd v h2.1 h2.2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (h2))]
      refine localPolynomial_additive v hN0 ?_
      by_cases h3 : pv v = 3
      · exact Or.inl h3
      · right
        have hp := (fact_pv v).out
        -- `p ∣ N`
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
        have hlt := hcf (pv v) hp
        omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hgood))]
    exact localPolynomial_good v N hgood

end BSDLeanCM.CM01E
