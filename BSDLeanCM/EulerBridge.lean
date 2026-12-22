/-
BSD-LEAN-CM · EulerBridge (para CM01A)

Liga a contagem de CM01A ao polinômio local oficial do Mathlib,
`WeierstrassCurve.localPolynomial`, para `E_N : y² = x³ − 432 N²` sobre `ℚ_[p]`
com anel de valorização `ℤ_[p]`:

  `(curveQ p N).localPolynomial ℤ_[p] = 1 + p T²`  para `p ≡ 2 (mod 3)`, `p ∤ 6N`.

O `localPolynomial` usa o modelo minimal `W.minimal R`, que o Mathlib escolhe
com `Classical.choose`. Por isso provamos, em geral (seção 2), que se `W` já é
minimal com boa redução, o modelo escolhido também tem boa redução e a mesma
contagem de pontos na fibra especial.

Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01A

namespace BSDLeanCM.EulerBridge

open WeierstrassCurve Polynomial IsLocalRing
open BSDLeanCM.CM01A

/-! ## 1. Invariância da contagem de pontos -/

section Generic

variable {F F' : Type*} [Field F] [Field F']

/-- A contagem de pontos é preservada por isomorfismo de corpos. -/
theorem card_point_map (e : F ≃+* F') (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card (W.map (e : F →+* F')).toAffine.Point = Nat.card W.toAffine.Point := by
  rw [Nat.card_congr (Affine.pointEquiv (W.map (e : F →+* F')).toAffine),
    Nat.card_congr (Affine.pointEquiv W.toAffine)]
  symm
  apply Nat.card_congr
  refine Equiv.optionCongr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) ?_)
  intro xy
  exact (Affine.map_equation W.toAffine e.injective xy.1 xy.2).symm

/-- Transformação da equação por uma mudança de variáveis
`x = u²x' + r`, `y = u³y' + u²s x' + t`. -/
theorem equation_variableChange (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ↔
      (C • W).toAffine.Equation x y := by
  have hU : (C.u : F) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : Fˣ) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  rw [Affine.equation_iff', Affine.equation_iff']
  have key :
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ^ 2
        + W.a₁ * (C.u ^ 2 * x + C.r) * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        + W.a₃ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        - ((C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * x + C.r) ^ 2
          + W.a₄ * (C.u ^ 2 * x + C.r) + W.a₆)
      = (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y
          - (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, hinv]
    field_simp
    ring
  rw [key]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hU),
    fun h => by rw [h, mul_zero]⟩

/-- A contagem de pontos é preservada por mudança de variáveis. -/
theorem card_point_variableChange (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  rw [Nat.card_congr (Affine.pointEquiv (C • W).toAffine),
    Nat.card_congr (Affine.pointEquiv W.toAffine)]
  have hU : (C.u : F) ≠ 0 := C.u.ne_zero
  let f : F × F ≃ F × F :=
    { toFun := fun xy => (C.u ^ 2 * xy.1 + C.r, C.u ^ 3 * xy.2 + C.u ^ 2 * C.s * xy.1 + C.t)
      invFun := fun xy => ((xy.1 - C.r) / C.u ^ 2,
        (xy.2 - C.s * (xy.1 - C.r) - C.t) / C.u ^ 3)
      left_inv := by
        rintro ⟨x, y⟩
        simp only [Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      right_inv := by
        rintro ⟨x, y⟩
        simp only [Prod.mk.injEq]
        constructor <;> field_simp <;> ring }
  apply Nat.card_congr
  refine Equiv.optionCongr (Equiv.subtypeEquiv f ?_)
  intro xy
  exact (equation_variableChange W C xy.1 xy.2).symm

end Generic

/-! ## 2. O modelo minimal escolhido pelo Mathlib -/

section Minimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- Um elemento de `R` fora do ideal maximal tem valuação `1` em `K`. -/
theorem valuation_algebraMap_eq_one {r : R} (hr : r ∉ IsLocalRing.maximalIdeal R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 := by
  refine le_antisymm (valuation_le_one _ r) ?_
  refine not_lt.mp fun h => hr ?_
  exact (valuation_lt_one_iff_mem _ r).mp h

/-- Se o discriminante de `W` (integral) tem valuação `1`, `W` é minimal. -/
theorem isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsMinimal R W := by
  refine ⟨⟨by simpa using hW, fun j _ _ => ?_⟩⟩
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • W) = ⟨1, le_rfl⟩ := by
    apply Subtype.ext
    simp only [one_smul, valuation_Δ_aux_eq_of_isIntegral, hΔ]
  show valuation_Δ_aux R (j • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [h1]
  exact Subtype.coe_le_coe.mp (valuation_Δ_aux R (j • W)).2

/-- `Δ` de um modelo minimal com boa redução vem de uma unidade de `R`. -/
theorem isUnit_integralModel_Δ (W : WeierstrassCurve K) [HasGoodReduction R W] :
    IsUnit (integralModel R W).Δ := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have h := (HasGoodReduction.goodReduction (R := R) (W := W))
  rw [← integralModel_Δ_eq R W] at h
  have := (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) _).mpr hmem
  rw [h] at this
  exact lt_irrefl _ this

/-- Um elemento de `K` com `x ^ 12 = algebraMap a`, `a` unidade, vem de uma unidade de `R`. -/
theorem exists_unit_of_pow_twelve {x : K} {a : Rˣ} (hx : x ^ 12 = algebraMap R K a) :
    ∃ v : Rˣ, algebraMap R K v = x := by
  have hint : ∀ (z : K) (b : R), z ^ 12 = algebraMap R K b → ∃ r : R, algebraMap R K r = z := by
    intro z b hz
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 12 - Polynomial.C b, monic_X_pow_sub_C b (by norm_num), ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C, hz]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hx
    exact (a.isUnit.map (algebraMap R K)).ne_zero hx.symm
  obtain ⟨r, hr⟩ := hint x a hx
  obtain ⟨r', hr'⟩ := hint x⁻¹ (a⁻¹ : Rˣ) (by
    rw [inv_pow, hx, map_units_inv])
  have inj := IsFractionRing.injective R K
  have h1 : r * r' = 1 := inj (by rw [map_mul, hr, hr', mul_inv_cancel₀ hx0, map_one])
  exact ⟨⟨r, r', h1, by rw [mul_comm]; exact h1⟩, hr⟩

/-- Se `W` é minimal com boa redução, o modelo minimal escolhido `W.minimal R`
também tem boa redução, e as fibras especiais têm o mesmo número de pontos. -/
theorem minimal_good_and_card (W : WeierstrassCurve K) [hgood : HasGoodReduction R W] :
    ∃ hg : HasGoodReduction R (W.minimal R),
      haveI := hg
      haveI : ((W.minimal R).reduction R).IsElliptic :=
        (hasGoodReduction_iff_isElliptic_reduction _).mp hg
      Nat.card ((W.minimal R).reduction R).toAffine.Point =
        Nat.card (W.reduction R).toAffine.Point := by
  -- notações
  set C₀ : VariableChange K := (W.exists_isMinimal R).choose with hC₀
  have hW' : W.minimal R = C₀ • W := rfl
  have : IsMinimal R (W.minimal R) := inferInstance
  have hvalW : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1 :=
    hgood.goodReduction
  -- (1) boa redução do modelo escolhido
  have hval' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ = 1 := by
    have hmax := (IsMinimal.val_Δ_maximal (R := R) (W := W.minimal R))
    have hj : C₀⁻¹ • W.minimal R = W := by rw [hW', inv_smul_smul]
    have hPj : IsIntegral R (C₀⁻¹ • W.minimal R) := by rw [hj]; infer_instance
    have hle : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) ≤
        valuation_Δ_aux R (C₀⁻¹ • W.minimal R) := by
      have : valuation_Δ_aux R (C₀⁻¹ • W.minimal R) = ⟨1, le_rfl⟩ :=
        Subtype.ext (by simp only [hj, valuation_Δ_aux_eq_of_isIntegral, hvalW])
      rw [this]
      exact Subtype.coe_le_coe.mp (valuation_Δ_aux R _).2
    have hge := hmax.2 hPj hle
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ := by
      have := (Subtype.coe_le_coe.mpr hge)
      simp only [hj, valuation_Δ_aux_eq_of_isIntegral, hvalW, one_smul] at this
      exact this
    exact le_antisymm (by
      rw [← integralModel_Δ_eq R (W.minimal R)]
      exact valuation_le_one _ _) h1
  have hg : HasGoodReduction R (W.minimal R) := ⟨hval'⟩
  refine ⟨hg, ?_⟩
  -- (2) `u` é unidade de `R`
  have hδ := isUnit_integralModel_Δ (R := R) W
  have hδ' := isUnit_integralModel_Δ (R := R) (W.minimal R)
  obtain ⟨v, hv⟩ : ∃ v : Rˣ, algebraMap R K v = C₀.u := by
    refine exists_unit_of_pow_twelve (a := hδ.unit * hδ'.unit⁻¹) ?_
    have hΔ : (W.minimal R).Δ = ((C₀.u⁻¹ : Kˣ) : K) ^ 12 * W.Δ := by
      rw [hW', variableChange_Δ]
    have hne : (W.minimal R).Δ ≠ 0 := by
      rw [← integralModel_Δ_eq R (W.minimal R)]
      exact (hδ'.map (algebraMap R K)).ne_zero
    rw [Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec,
      integralModel_Δ_eq, integralModel_Δ_eq, hΔ, Units.val_inv_eq_inv_val]
    have hu : (C₀.u : K) ≠ 0 := C₀.u.ne_zero
    have hWΔ : W.Δ ≠ 0 := by
      rw [← integralModel_Δ_eq R W]
      exact (hδ.map (algebraMap R K)).ne_zero
    field_simp
  -- (3) a mudança de variáveis desce a `R`
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (R := R) (W := W)
    (W' := W.minimal R) (CK := C₀) hW'.symm hv
  -- (4) modelos integrais
  have hint : integralModel R (W.minimal R) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    dsimp only
    have e1 := baseChange_integralModel_eq R (W.minimal R)
    have e2 := baseChange_integralModel_eq R W
    simp only [baseChange] at e1 e2
    rw [e1, ← map_variableChange, e2, hW']
    rw [← hCR]
    rfl
  -- (5) reduções
  have hred : (W.minimal R).reduction R = (CR.map (residue R)) • (W.reduction R) := by
    simp only [reduction, hint, map_variableChange]
  have : (W.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction _).mp hgood
  simp only [hred]
  exact card_point_variableChange (W.reduction R) (CR.map (residue R))

end Minimal

/-! ## 3. A curva `E_N` sobre `ℚ_[p]` e o polinômio local oficial -/

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- `E_N` sobre `ℤ_[p]`. -/
noncomputable def curveZ (N : ℤ) : WeierstrassCurve ℤ_[p] :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -(432 * (N : ℤ_[p]) ^ 2) }

/-- `E_N` sobre `ℚ_[p]`. -/
noncomputable def curveQ (N : ℤ) : WeierstrassCurve ℚ_[p] :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -(432 * (N : ℚ_[p]) ^ 2) }

theorem curveQ_eq_baseChange (N : ℤ) : curveQ p N = (curveZ p N).baseChange ℚ_[p] := by
  ext <;> simp [curveQ, curveZ, baseChange]
  left
  norm_cast

instance (N : ℤ) : IsIntegral ℤ_[p] (curveQ p N) :=
  ⟨⟨curveZ p N, curveQ_eq_baseChange p N⟩⟩

theorem integralModel_curveQ (N : ℤ) : integralModel ℤ_[p] (curveQ p N) = curveZ p N := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
  dsimp only
  have := baseChange_integralModel_eq ℤ_[p] (curveQ p N)
  simp only [baseChange] at this
  rw [this, curveQ_eq_baseChange]
  rfl

/-- O mapa `ℤ_[p] → ZMod p` através do corpo residual. -/
noncomputable def resZ : ℤ_[p] →+* ZMod p :=
  (PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p).toRingHom.comp (residue ℤ_[p])

theorem curveZ_map_resZ (N : ℤ) : (curveZ p N).map (resZ p) = curve p N := by
  ext <;> simp [curveZ, curve, cN, map_neg, map_mul, map_pow, map_intCast, map_ofNat]

theorem curveZ_Δ_notMem (N : ℤ) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    (curveZ p N).Δ ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
  intro hmem
  have h0 : residue ℤ_[p] (curveZ p N).Δ = 0 := (residue_eq_zero_iff _).mpr hmem
  apply curve_Δ_ne_zero (p := p) hN
  rw [← curveZ_map_resZ, map_Δ]
  simp [resZ, h0]

theorem curveQ_valuation_Δ (N : ℤ) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (curveQ p N).Δ = 1 := by
  rw [← integralModel_Δ_eq ℤ_[p] (curveQ p N), integralModel_curveQ]
  exact valuation_algebraMap_eq_one (curveZ_Δ_notMem p N hN)

theorem curveQ_hasGoodReduction (N : ℤ) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    HasGoodReduction ℤ_[p] (curveQ p N) :=
  haveI := isMinimal_of_valuation_Δ_eq_one (R := ℤ_[p]) (curveQ p N) (curveQ_valuation_Δ p N hN)
  ⟨curveQ_valuation_Δ p N hN⟩

theorem card_residueField : Nat.card (ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr (PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Na redução do próprio `curveQ`, há `p + 1` pontos. -/
theorem card_reduction_curveQ (h3 : p % 3 = 2) (N : ℤ) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    haveI := curveQ_hasGoodReduction p N hN
    haveI : ((curveQ p N).reduction ℤ_[p]).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction _).mp (curveQ_hasGoodReduction p N hN)
    Nat.card ((curveQ p N).reduction ℤ_[p]).toAffine.Point = p + 1 := by
  have := curveQ_hasGoodReduction p N hN
  have hE : ((curveQ p N).reduction ℤ_[p]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction _).mp (curveQ_hasGoodReduction p N hN)
  have hmap : ((curveQ p N).reduction ℤ_[p]).map
      ((PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p) : ResidueField ℤ_[p] →+* ZMod p)
      = curve p N := by
    rw [reduction, integralModel_curveQ, WeierstrassCurve.map_map, ← curveZ_map_resZ]
    rfl
  rw [← card_point_map PadicInt.residueField, hmap]
  exact official_card h3 hN

/-- **EulerBridge.** O polinômio local oficial do Mathlib para `E_N` em `p`
é `1 + p T²` quando `p ≡ 2 (mod 3)` e `p ∤ 6N`. -/
theorem localPolynomial_curveQ (h3 : p % 3 = 2) (N : ℤ) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    (curveQ p N).localPolynomial ℤ_[p] = 1 + Polynomial.C (p : ℤ) * X ^ 2 := by
  have := curveQ_hasGoodReduction p N hN
  obtain ⟨hg, hcard⟩ := minimal_good_and_card (R := ℤ_[p]) (curveQ p N)
  have hc := card_reduction_curveQ p h3 N hN
  unfold localPolynomial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), card_residueField, hcard, hc]
  push_cast
  simp

end Padic

end BSDLeanCM.EulerBridge
