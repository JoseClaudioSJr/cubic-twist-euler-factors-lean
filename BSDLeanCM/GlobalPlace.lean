/-
BSD-LEAN-CM · CM01A′ — complemento: o lugar `v` acima de `p`

`pv v = p ↔ (p : 𝓞 ℚ) ∈ v.asIdeal`, para `p` primo, a partir de
`Rat.HeightOneSpectrum.natGenerator_dvd_iff` do Mathlib. Com isso, o resultado de
`GlobalEulerBridge` fica enunciado com a hipótese natural "`v` está acima de `p`".

Arquivo novo: não altera `GlobalEulerBridge.lean` (em auditoria) nem os congelados.
Sem `sorry`, sem `admit`, sem axiomas próprios.
-/
import Mathlib
import BSDLeanCM.GlobalEulerBridge

namespace BSDLeanCM.GlobalEulerBridge

open Polynomial IsDedekindDomain NumberField Rat.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- `pv v ∣ n ↔ (n : 𝓞 ℚ) ∈ v.asIdeal`. -/
theorem pv_dvd_iff (n : ℕ) : pv v ∣ n ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := by
  change natGenerator v ∣ n ↔ _
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n]
  exact Ideal.apply_mem_of_equiv_iff

/-- Para `p` primo, `v` está acima de `p` exatamente quando `pv v = p`. -/
theorem pv_eq_iff_mem {p : ℕ} (hp : p.Prime) : pv v = p ↔ (p : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← pv_dvd_iff]
  exact (Nat.prime_dvd_prime_iff_eq (primesEquiv v).2 hp).symm

/-- `localPolynomial_global` com a hipótese "`v` está acima de `p`". -/
theorem localPolynomial_global_of_mem {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) (N : ℤ) (h3 : p % 3 = 2) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1 + Polynomial.C (p : ℤ) * X ^ 2 :=
  localPolynomial_global_of_eq v ((pv_eq_iff_mem v hp).mpr hv) N h3 hN

/-- O mesmo para o fator de Euler local. -/
theorem localEulerFactor_global_of_mem {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) (N : ℤ) (h3 : p % 3 = 2) (hN : ¬ (p : ℤ) ∣ 6 * N) :
    ((curveRat N).baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) =
      ArithmeticFunction.ofPowerSeries p
        (PowerSeries.invOfUnit (1 + Polynomial.C (p : ℤ) * X ^ 2 : ℤ[X]) 1) := by
  obtain rfl := (pv_eq_iff_mem v hp).mpr hv
  exact localEulerFactor_global v N h3 hN

end BSDLeanCM.GlobalEulerBridge
