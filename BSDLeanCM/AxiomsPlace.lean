import BSDLeanCM.GlobalPlace
import BSDLeanCM.SanityGlobal

open BSDLeanCM.GlobalEulerBridge Polynomial IsDedekindDomain NumberField

#print axioms pv_dvd_iff
#print axioms pv_eq_iff_mem
#print axioms localPolynomial_global_of_mem
#print axioms localEulerFactor_global_of_mem

/-! Não vacuidade: `5 ∈ v5.asIdeal`, e o enunciado com a hipótese de pertinência. -/
theorem five_mem_v5 : ((5 : ℕ) : 𝓞 ℚ) ∈ v5.asIdeal := (pv_eq_iff_mem v5 Nat.prime_five).mp pv_v5

example :
    ((curveRat 1).baseChange (v5.adicCompletion ℚ)).localPolynomial (v5.adicCompletionIntegers ℚ)
      = 1 + C (5 : ℤ) * X ^ 2 := by
  simpa using localPolynomial_global_of_mem v5 Nat.prime_five five_mem_v5 1 (by norm_num) (by decide)

#print axioms five_mem_v5
