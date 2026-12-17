import HardyNearZeros.ConditionalPaper

/-! The actual zero-count diagonal needed by Proposition 3, conditional only
on the registered Riemann--von Mangoldt input C04. -/
noncomputable section
namespace HardyNearZeros.ZeroCountAsymptotic

def windowLinearConstant : ℝ :=
  (2 * Real.log 2 - Real.log (2 * Real.pi) - 1) / (2 * Real.pi)

theorem main_difference {T : ℝ} (hT : 0 < T) :
    ClassicalInputs.zeroCountingMain (2 * T) - ClassicalInputs.zeroCountingMain T =
      T / (2 * Real.pi) * Real.log T + windowLinearConstant * T := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : Real.log ((2 * T) / (2 * Real.pi)) =
      Real.log 2 + Real.log T - Real.log (2 * Real.pi) := by
    rw [Real.log_div (by positivity) hp, Real.log_mul (by norm_num) hT.ne']
  have h2 : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT.ne' hp
  unfold ClassicalInputs.zeroCountingMain windowLinearConstant
  rw [h1, h2]
  ring

theorem window_error_le_linear (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → ∀ Z : ZeroSample T, Z.IsComplete →
      |(Z.size : ℝ) - T / (2 * Real.pi) * Real.log T| ≤ K * T := by
  obtain ⟨C, hC, hcount⟩ := PaperDeductions.critical_window_zero_count hRH
  refine ⟨6 * C + |windowLinearConstant|, by positivity, ?_⟩
  intro T hT Z hZ
  have ht : 0 < T := by linarith
  have hh := hcount T hT Z hZ
  have he : (Z.size : ℝ) - T / (2 * Real.pi) * Real.log T =
      ((Z.size : ℝ) - (ClassicalInputs.zeroCountingMain (2 * T) - ClassicalInputs.zeroCountingMain T)) +
        windowLinearConstant * T := by rw [main_difference ht]; ring
  have hlogs : Real.log (2 * T) + Real.log (2 * (2 * T)) ≤ 6 * T := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * T)
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (2 * T))
    linarith
  rw [he]
  have hb := (abs_add_le _ _).trans (add_le_add hh (le_refl |windowLinearConstant * T|))
  rw [abs_mul, abs_of_pos ht] at hb
  have hm := mul_le_mul_of_nonneg_left hlogs hC.le
  nlinarith

/-- Uniform relative zero-count error, before multiplying by resonator
coefficients. The threshold is chosen before T and the complete sample. -/
theorem window_relative_error (hRH : RiemannHypothesis) : ∀ ε : ℝ, 0 < ε →
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ Z : ZeroSample T, Z.IsComplete →
      |(Z.size : ℝ) - T / (2 * Real.pi) * Real.log T| ≤
        ε * (T / (2 * Real.pi) * Real.log T) := by
  obtain ⟨K, hK, hbound⟩ := window_error_le_linear hRH
  intro ε hε
  refine ⟨max 2 (Real.exp (2 * Real.pi * K / ε)), le_max_left _ _, ?_⟩
  intro T hT Z hZ
  have ht : 2 ≤ T := (le_max_left _ _).trans hT
  have hpos : 0 < T := by linarith
  have hexp : Real.exp (2 * Real.pi * K / ε) ≤ T := (le_max_right _ _).trans hT
  have hlog : 2 * Real.pi * K / ε ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hmul := (div_le_iff₀ hε).1 hlog
  have hcoef : K ≤ ε * Real.log T / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).2
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hcoef hpos.le
  exact (hbound T ht Z hZ).trans (by convert hh using 1 <;> ring)

def truncatedMass (N : ℝ) : ℝ := ∑ n ∈ positiveIntegersUpTo N, (resonatorCoeff N n) ^ 2

/-- The diagonal's relative estimate is uniform in every real cutoff N.
The separate Rankin comparison with eulerMass N remains a paper obligation. -/
theorem diagonal_relative_error (hRH : RiemannHypothesis) : ∀ ε : ℝ, 0 < ε →
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → ∀ Z : ZeroSample T, Z.IsComplete →
      |(Z.size : ℝ) * truncatedMass N -
        (T / (2 * Real.pi) * Real.log T) * truncatedMass N| ≤
          ε * ((T / (2 * Real.pi) * Real.log T) * truncatedMass N) := by
  intro ε hε
  obtain ⟨T0, hT0, hbound⟩ := window_relative_error hRH ε hε
  refine ⟨T0, hT0, ?_⟩
  intro T N hT Z hZ
  have hm : 0 ≤ truncatedMass N := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← sub_mul, abs_mul, abs_of_nonneg hm]
  have hh := mul_le_mul_of_nonneg_right (hbound T hT Z hZ) hm
  convert hh using 1 <;> ring

end HardyNearZeros.ZeroCountAsymptotic
