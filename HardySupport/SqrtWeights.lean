import HardySupport.EulerProducts

/-! Square-root weighting of squarefree coefficients; an exact finite identity. -/

noncomputable section
namespace HardySupport

/-- Division of each prime weight by sqrt(p) divides the coefficient by sqrt(n).
This is an exact identity, with the zero and nonsquarefree cases included. -/
theorem sfCoeff_div_sqrt (a : Nat -> Real) (n : Nat) :
    sfCoeff (fun p => a p / Real.sqrt (p : Real)) n =
      sfCoeff a n / Real.sqrt (n : Real) := by
  classical
  by_cases hn : Squarefree n
  · rw [sfCoeff_of_squarefree _ hn, sfCoeff_of_squarefree _ hn,
      Finset.prod_div_distrib]
    have hprod : n.primeFactors.prod (fun p => (p : Real)) = (n : Real) := by
      simpa only [Nat.cast_prod] using congrArg (fun k : ℕ => (k : ℝ))
        (Nat.prod_primeFactors_of_squarefree hn)
    have hsqrt : n.primeFactors.prod (fun p => Real.sqrt (p : Real)) =
        Real.sqrt (n : Real) := by
      have hs : (n.primeFactors.prod (fun p => Real.sqrt (p : Real))) ^ 2 = (n : ℝ) := by
        rw [← Finset.prod_pow]
        simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hprod
      have hp := Finset.prod_nonneg (fun p (_ : p ∈ n.primeFactors) => Real.sqrt_nonneg (p : ℝ))
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
    rw [hsqrt]
  · simp [sfCoeff_of_not_squarefree _ hn]

end HardySupport
