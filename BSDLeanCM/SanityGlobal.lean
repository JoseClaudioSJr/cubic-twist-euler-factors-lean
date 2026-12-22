import BSDLeanCM.GlobalEulerBridge

open BSDLeanCM.GlobalEulerBridge Polynomial IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-! Teste de não vacuidade: o lugar `v` de `ℚ` acima de `5`, `N = 1`. -/

def five : Nat.Primes := ⟨5, Nat.prime_five⟩

noncomputable def v5 : HeightOneSpectrum (𝓞 ℚ) := (primesEquiv (R := 𝓞 ℚ)).symm five

theorem pv_v5 : pv v5 = 5 :=
  congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply five)

example :
    ((curveRat 1).baseChange (v5.adicCompletion ℚ)).localPolynomial (v5.adicCompletionIntegers ℚ)
      = 1 + C (5 : ℤ) * X ^ 2 := by
  simpa using localPolynomial_global_of_eq v5 pv_v5 1 (by norm_num) (by decide)

/-! Conferência de que o termo usado em `localEulerFactor_global` é, por definição, o fator do
produto de Euler em `WeierstrassCurve.LFunction` (mesmas instâncias, prova por `rfl`). -/

example (N : ℤ) :
    (curveRat N).LFunction = ArithmeticFunction.eulerProduct fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ((curveRat N).baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) := rfl
