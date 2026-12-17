import HardyNearZeros.ProgressionBounds
import HardyNearZeros.TwistedZerosXiFactor

/-! The paper's Prime Number Result (lines 416--436), conditional only on
the explicitly registered GRH character-psi estimate C09. The conclusion
is exactly PrimeProgressionObligation, with the statement's +it sign. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.PrimeProgression
open ProgressionCharacters ProgressionBounds TwistCalculus TwistMainTerm TwistPartialSummation

def residueCoeff (a q n : ℕ) : ℂ :=
  if Nat.ModEq q n a then (ArithmeticFunction.vonMangoldt n : ℂ) else 0

theorem residueCoeff_zero (a q : ℕ) : residueCoeff a q 0 = 0 := by
  simp [residueCoeff]

theorem residue_prefix (a q : ℕ) (u : ℝ) :
    prefixSum (residueCoeff a q) u = psi u a q := by
  classical
  rw [prefixSum, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
    residueCoeff_zero, zero_add, ← Finset.Icc_add_one_left_eq_Ioc]
  simp [psi, progressionSum, positiveIntegersUpTo, Finset.sum_filter, residueCoeff]

theorem residue_twisted_sum (a q : ℕ) (x t : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, phase t n * residueCoeff a q n) =
      twistedProgressionSum x t a q := by
  classical
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
    residueCoeff_zero, mul_zero, zero_add, ← Finset.Icc_add_one_left_eq_Ioc]
  unfold twistedProgressionSum positiveIntegersUpTo
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : Nat.ModEq q n a <;> simp [residueCoeff, phase, h, mul_comm]

/-- Prime Number Result 1, with one absolute constant chosen before x,t,a,q.
The only nonstandard axiom in its proof is sorryAx from classical input C09.
No proposition of the paper is used as an assumption. -/
theorem primes_in_progressions : PrimeProgressionObligation := by
  intro hGRH
  obtain ⟨K, hK, h⟩ := grh_uniform_prefix hGRH
  refine ⟨3 * K, by positivity, ?_⟩
  intro x t a q hx hq ha hqx
  letI : NeZero q := ⟨by omega⟩
  have hE : 0 ≤ K * (Real.log x) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
  have hb : ‖(1 : ℂ) / (q.totient : ℂ)‖ ≤ K * (Real.log x) ^ 2 := by
    have hh := h q a x ha hx hqx 1 ⟨le_rfl, by linarith⟩
    simpa [psi_eq_zero_below_two a q le_rfl (by norm_num : (1 : ℝ) < 2)] using hh
  have hpref : ∀ u ∈ Set.Icc 1 x,
      ‖prefixSum (residueCoeff a q) u - ((1 : ℂ) / (q.totient : ℂ)) * (u : ℂ)‖ ≤
        (K * (Real.log x) ^ 2) * Real.sqrt u := by
    intro u hu
    simpa only [residue_prefix, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one]
      using h q a x ha hx hqx u hu
  have he := twist_error_le (residueCoeff a q) (residueCoeff_zero a q)
    ((1 : ℂ) / (q.totient : ℂ)) (K * (Real.log x) ^ 2) hE hb t (by linarith : 1 ≤ x) hpref
  rw [residue_twisted_sum] at he
  have hm (z p s : ℂ) : z / (p * s) = (1 / p) * z / s := by
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  rw [hm]
  calc
    _ ≤ 3 * (K * (Real.log x) ^ 2) * (1 + |t|) * Real.sqrt x := he
    _ = _ := by ring

end HardyNearZeros.PrimeProgression
