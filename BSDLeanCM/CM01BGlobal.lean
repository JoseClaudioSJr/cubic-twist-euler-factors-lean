/-
BSD-LEAN-CM · CM01B — B6: o polinômio local oficial em todo primo de boa redução

Para `E_N/ℚ`, todo lugar `v` acima de `p` com `p ∤ 6N` (sem condição sobre `p mod 3`):

  `localPolynomial = 1 − a_p T + p T²`, com `a_p = apE p N = p + 1 − #E_N(𝔽_p)`.

Combinado com `CM01B.ap_formula`, para `p ≡ 1 (mod 3)` dá o polinômio local oficial em
termos de `J(χ,χ)`. Reutiliza a infraestrutura congelada (`GlobalEulerBridge`,
`GlobalPlace`, `EulerBridge`) sem alterá-la.

Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.CM01B
import BSDLeanCM.GlobalPlace

namespace BSDLeanCM.CM01BGlobal

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain NumberField
open BSDLeanCM.CM01A BSDLeanCM.EulerBridge BSDLeanCM.GlobalEulerBridge BSDLeanCM.CM01B

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- A redução de `curveKv` tem `#E_N(𝔽_p)` pontos, para todo `p ∤ 6N`. -/
theorem card_reduction_curveKv_eq (N : ℤ) (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    haveI := curveKv_hasGoodReduction v N hN
    haveI : ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction _).mp (curveKv_hasGoodReduction v N hN)
    Nat.card ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point
      = Nat.card (curve (pv v) N).toAffine.Point := by
  have := curveKv_hasGoodReduction v N hN
  have : ((curveKv v N).reduction (v.adicCompletionIntegers ℚ)).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction _).mp (curveKv_hasGoodReduction v N hN)
  rw [← card_point_map (residueEquiv v), reduction_curveKv_map]

/-- **B6.** Polinômio local oficial de `E_N/ℚ` em `v`: `1 − a_p T + p T²`, para todo `p ∤ 6N`. -/
theorem localPolynomial_good (N : ℤ) (hN : ¬ ((pv v : ℕ) : ℤ) ∣ 6 * N) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C (apE (pv v) N) * X + Polynomial.C ((pv v : ℕ) : ℤ) * X ^ 2 := by
  have := curveKv_hasGoodReduction v N hN
  obtain ⟨hg, hcard⟩ :=
    minimal_good_and_card (R := v.adicCompletionIntegers ℚ) (curveKv v N)
  have hc := card_reduction_curveKv_eq v N hN
  change (curveKv v N).localPolynomial (v.adicCompletionIntegers ℚ) = _
  unfold localPolynomial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg), card_residueField_v, hcard, hc]
  rfl

/-- **B6, forma com caracteres.** Para `v` acima de `p`, `p ∤ 6N` e `χ` cúbico não trivial
sobre `ZMod p`, o coeficiente de `T` no polinômio local oficial é `−a_p`, com
`a_p = −2 Re(χ(N)² J(χ,χ))`. -/
theorem localPolynomial_split {p : ℕ} [hp : Fact p.Prime]
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) (N : ℤ) (hN : ¬ (p : ℤ) ∣ 6 * N)
    {χ : MulChar (ZMod p) ℂ} (hχ3 : χ ^ 3 = 1) (hχ : χ ≠ 1) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C (apE p N) * X + Polynomial.C (p : ℤ) * X ^ 2 ∧
    (apE p N : ℝ) = -2 * (χ N ^ 2 * jacobiSum χ χ).re := by
  obtain rfl := (pv_eq_iff_mem v hp.out).mpr hv
  exact ⟨localPolynomial_good v N hN, ap_formula_re hχ3 hχ hN⟩

end BSDLeanCM.CM01BGlobal
