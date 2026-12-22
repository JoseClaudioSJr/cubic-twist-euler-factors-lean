/-
BSD-LEAN-CM · CM01A′ — GlobalEulerBridge

Para `E_N : y² = x³ − 432 N²` definida sobre `ℚ` e para cada lugar finito
`v : HeightOneSpectrum (𝓞 ℚ)`, com `p = primesEquiv v`, o polinômio local que entra na
definição oficial de `WeierstrassCurve.LFunction`,

  `((curveRat N).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)`,

é `1 + p T²` quando `p ≡ 2 (mod 3)` e `p ∤ 6N`. Também o fator de Euler local
(`localEulerFactor`, o termo exato do produto em `LFunction`).

Rota B: o modelo integral é construído direto sobre `v.adicCompletionIntegers ℚ`; o
isomorfismo do Mathlib `adicCompletionIntegers.padicIntEquiv v` é usado só como isomorfismo
de anéis, para (i) decidir se `Δ` é unidade e (ii) identificar o corpo residual com `ZMod p`.
Reaproveita `minimal_good_and_card`, `card_point_map`, `isMinimal_of_valuation_Δ_eq_one`,
`valuation_algebraMap_eq_one`, `curveZ_Δ_notMem` e `official_card`, sem alterá-los.

Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01A
import BSDLeanCM.EulerBridge

namespace BSDLeanCM.GlobalEulerBridge

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain NumberField
open BSDLeanCM.CM01A BSDLeanCM.EulerBridge Rat.HeightOneSpectrum

/-- `E_N : y² = x³ − 432 N²` sobre `ℚ`. -/
noncomputable def curveRat (N : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := ((-(432 * N ^ 2) : ℤ) : ℚ) }

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- O primo racional abaixo de `v`. -/
noncomputable abbrev pv : ℕ := (primesEquiv v : ℕ)

instance fact_pv : Fact (pv v).Prime := ⟨(primesEquiv v).2⟩

/-- `E_N` sobre `v.adicCompletionIntegers ℚ`. -/
noncomputable def curveRv (N : ℤ) : WeierstrassCurve (v.adicCompletionIntegers ℚ) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := ((-(432 * N ^ 2) : ℤ) : v.adicCompletionIntegers ℚ) }

/-- A curva local que aparece em `LFunction`. -/
noncomputable abbrev curveKv (N : ℤ) : WeierstrassCurve (v.adicCompletion ℚ) :=
  (curveRat N).baseChange (v.adicCompletion ℚ)

theorem curveKv_eq_baseChange (N : ℤ) :
    curveKv v N = (curveRv v N).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp only [curveKv, curveRat, curveRv, baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_intCast]

instance (N : ℤ) : IsIntegral (v.adicCompletionIntegers ℚ) (curveKv v N) :=
  ⟨⟨curveRv v N, curveKv_eq_baseChange v N⟩⟩

theorem integralModel_curveKv (N : ℤ) :
    integralModel (v.adicCompletionIntegers ℚ) (curveKv v N) = curveRv v N := by
  apply WeierstrassCurve.map_injective
    (IsFractionRing.injective (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))
  dsimp only
  have h1 := baseChange_integralModel_eq (v.adicCompletionIntegers ℚ) (curveKv v N)
  have h2 := curveKv_eq_baseChange v N
  simp only [curveKv, baseChange] at h1 h2 ⊢
  rw [h1, h2]

/-- O isomorfismo de anéis do Mathlib `v.adicCompletionIntegers ℚ ≃+* ℤ_[p]`. -/
noncomputable def eR : v.adicCompletionIntegers ℚ ≃+* ℤ_[pv v] :=
  (adicCompletionIntegers.padicIntEquiv v).toRingEquiv

theorem curveRv_map_eR (N : ℤ) :
    (curveRv v N).map (eR v : v.adicCompletionIntegers ℚ →+* ℤ_[pv v]) = curveZ (pv v) N := by
  ext <;> simp only [curveRv, curveZ,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_intCast]
  push_cast
  ring

theorem curveRv_Δ_notMem (N : ℤ) (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    (curveRv v N).Δ ∉ maximalIdeal (v.adicCompletionIntegers ℚ) := by
  intro h
  apply curveZ_Δ_notMem (pv v) N hN
  rw [← curveRv_map_eR, map_Δ]
  rw [mem_maximalIdeal, mem_nonunits_iff] at h ⊢
  intro hu
  exact h ((isUnit_map_iff (eR v) _).mp hu)

theorem curveKv_valuation_Δ (N : ℤ) (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) (curveKv v N).Δ = 1 := by
  rw [← integralModel_Δ_eq (v.adicCompletionIntegers ℚ) (curveKv v N), integralModel_curveKv]
  exact valuation_algebraMap_eq_one (curveRv_Δ_notMem v N hN)

theorem curveKv_hasGoodReduction (N : ℤ) (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    HasGoodReduction (v.adicCompletionIntegers ℚ) (curveKv v N) :=
  haveI := isMinimal_of_valuation_Δ_eq_one (R := v.adicCompletionIntegers ℚ) (curveKv v N)
    (curveKv_valuation_Δ v N hN)
  ⟨curveKv_valuation_Δ v N hN⟩

/-- O corpo residual de `v.adicCompletionIntegers ℚ` é `ZMod p`. -/
noncomputable def residueEquiv : ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (pv v) :=
  (ResidueField.mapEquiv (eR v)).trans PadicInt.residueField

theorem card_residueField_v : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = pv v := by
  rw [Nat.card_congr (residueEquiv v).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem reduction_curveKv_map (N : ℤ) :
    haveI := (inferInstance : IsIntegral (v.adicCompletionIntegers ℚ) (curveKv v N))
    ∀ [IsMinimal (v.adicCompletionIntegers ℚ) (curveKv v N)],
      ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).map
        ((residueEquiv v : _ ≃+* ZMod (pv v)) : ResidueField (v.adicCompletionIntegers ℚ) →+* _)
        = curve (pv v) N := by
  intro _
  rw [reduction, integralModel_curveKv, WeierstrassCurve.map_map]
  ext <;> simp only [curveRv, curve, cN,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_intCast]
  push_cast
  ring

/-- A redução de `curveKv` tem `p + 1` pontos. -/
theorem card_reduction_curveKv (N : ℤ) (h3 : pv v % 3 = 2)
    (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    haveI := curveKv_hasGoodReduction v N hN
    haveI : ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction _).mp (curveKv_hasGoodReduction v N hN)
    Nat.card ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point
      = pv v + 1 := by
  have := curveKv_hasGoodReduction v N hN
  have : ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction _).mp (curveKv_hasGoodReduction v N hN)
  rw [← card_point_map (residueEquiv v), reduction_curveKv_map]
  exact official_card h3 hN

/-- **CM01A′ (GlobalEulerBridge).** O polinômio local oficial de `E_N/ℚ` no lugar `v`,
exatamente o que entra em `WeierstrassCurve.LFunction`, é `1 + p T²`. -/
theorem localPolynomial_global (N : ℤ) (h3 : pv v % 3 = 2)
    (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1 + Polynomial.C ((pv v : ℕ) : ℤ) * X ^ 2 := by
  have := curveKv_hasGoodReduction v N hN
  obtain ⟨hg, hcard⟩ :=
    minimal_good_and_card (R := v.adicCompletionIntegers ℚ) (curveKv v N)
  have hc := card_reduction_curveKv v N h3 hN
  change (curveKv v N).localPolynomial (v.adicCompletionIntegers ℚ) = _
  unfold localPolynomial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), card_residueField_v, hcard, hc]
  push_cast
  simp

/-- O fator de Euler local de `E_N/ℚ` em `v`, o termo exato do produto que define
`(curveRat N).LFunction`. -/
theorem localEulerFactor_global (N : ℤ) (h3 : pv v % 3 = 2)
    (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) =
      ArithmeticFunction.ofPowerSeries (pv v)
        (PowerSeries.invOfUnit (1 + Polynomial.C ((pv v : ℕ) : ℤ) * X ^ 2 : ℤ[X]) 1) := by
  rw [localEulerFactor, localPowerSeries, localPolynomial_global v N h3 hN,
    card_residueField_v]

/-- Mesma afirmação, para um primo `p` dado e qualquer lugar `v` acima de `p`. -/
theorem localPolynomial_global_of_eq {p : ℕ} (hv : pv v = p) (N : ℤ) (h3 : p % 3 = 2)
    (hN : ¬ (p : ℤ) ∣ 6 * N) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1 + Polynomial.C (p : ℤ) * X ^ 2 := by
  subst hv
  exact localPolynomial_global v N h3 hN

end BSDLeanCM.GlobalEulerBridge
