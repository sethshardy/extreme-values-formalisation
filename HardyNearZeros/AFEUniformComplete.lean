import HardyNearZeros.MovingCutoffs
import HardyNearZeros.AFECompletionErrors

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.AFETruncatedPoisson -/
section



/-! A uniform truncated Poisson formula with an explicit absolute constant.
The positive-frequency block still consists of actual oscillatory tails;
replacing it by the gamma-factor Dirichlet sum is a separate remaining step. -/
noncomputable section
namespace HardyNearZeros.AFETruncatedPoisson
open Complex AFEFrequencyExtraction

theorem logarithm_lower {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) : 1 ≤ Real.log t := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNY : 1 ≤ (N : ℝ) * Y := one_le_mul_of_one_le_of_one_le hN1 hY
  have ht4 : 4 ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hNY (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [Real.pi_gt_three]
  have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.le.trans ht4)

theorem endpoint_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖(N : ℂ) ^ (1 - criticalPoint t) / (criticalPoint t - 1) -
      (N : ℂ) ^ (-criticalPoint t) / 2‖ ≤ 2 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have htN : (N : ℝ) ≤ t := (AFEBoundedHeight.cutoffs_le hN1 hY hprod).1
  have hden : (N : ℝ) ≤ ‖criticalPoint t - 1‖ := by
    have hh := Complex.abs_im_le_norm (criticalPoint t - 1)
    have ht0 : 0 ≤ t := le_trans hN0.le htN
    have hi : t ≤ ‖criticalPoint t - 1‖ := by
      simpa [criticalPoint, abs_of_nonneg ht0] using hh
    exact htN.trans hi
  have hpow : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    calc
      _ = (N : ℝ) ^ (1 + (-1 / 2 : ℝ)) := by norm_num
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_add hN0 _ _
      _ = _ := by rw [Real.rpow_one]
  have hfirst : ‖(N : ℂ) ^ (1 - criticalPoint t) / (criticalPoint t - 1)‖ ≤
      (N : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    rw [show (1 - criticalPoint t).re = 1 / 2 by norm_num [criticalPoint]]
    have hn := Real.rpow_nonneg hN0.le (-1 / 2 : ℝ)
    rw [hpow]
    exact (div_le_iff₀ (hN0.trans_le hden)).mpr (by nlinarith)
  have hsecond : ‖(N : ℂ) ^ (-criticalPoint t) / 2‖ =
      (N : ℝ) ^ (-1 / 2 : ℝ) / 2 := by
    rw [norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    norm_num [criticalPoint]
  have hh := (norm_sub_le _ _).trans (add_le_add hfirst hsecond.le)
  nlinarith [Real.rpow_nonneg hN0.le (-1 / 2 : ℝ)]

theorem approximation {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖riemannZeta (criticalPoint t) - firstDirichletPiece N t - positiveBlock t N Y‖ ≤
      28 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t := by
  rw [AFEZetaPoisson.zeta_identity t hN]
  have he : firstDirichletPiece N t + (N : ℂ) ^ (1 - criticalPoint t) /
      (criticalPoint t - 1) - (N : ℂ) ^ (-criticalPoint t) / 2 + pairedSeries t N -
        firstDirichletPiece N t - positiveBlock t N Y =
      ((N : ℂ) ^ (1 - criticalPoint t) / (criticalPoint t - 1) -
        (N : ℂ) ^ (-criticalPoint t) / 2) + (pairedSeries t N - positiveBlock t N Y) := by ring
  rw [he]
  have hh := (norm_add_le _ _).trans
    (add_le_add (endpoint_bound hN hY hprod) (extraction_error hN hY hprod))
  have hl := mul_le_mul_of_nonneg_left (logarithm_lower hN hY hprod)
    (by positivity : 0 ≤ 2 * (N : ℝ) ^ (-1 / 2 : ℝ))
  nlinarith

end HardyNearZeros.AFETruncatedPoisson
end
end

/-! ## HardyNearZeros.AFEUniformComplete -/
section




/-! Complete C08 from the actual Poisson formula and the proved frequency
estimates, followed by restoration of arbitrary real cutoffs. -/
noncomputable section
namespace HardyNearZeros.AFEUniformComplete
open Complex AFEFunctionalIdentities AFEFrequencyExtraction

theorem integer_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖AFEFunctionalIdentities.residual t N Y‖ ≤ 1702 * AFEFunctionalIdentities.budget t N Y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht0 : 0 < t := by rw [← hprod]; positivity
  have hlog := AFETruncatedPoisson.logarithm_lower hN hY hprod
  have hA : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t :=
    mul_nonneg (Real.rpow_nonneg hN0.le _) (by linarith)
  have he : AFEFunctionalIdentities.residual t N Y =
      (riemannZeta (criticalPoint t) - firstDirichletPiece N t - positiveBlock t N Y) +
        (positiveBlock t N Y - chiStandard (criticalPoint t) * secondDirichletPiece Y t) := by
    unfold AFEFunctionalIdentities.residual
    ring
  rw [he]
  have hh := (norm_add_le _ _).trans (add_le_add
    (AFETruncatedPoisson.approximation hN hY hprod)
    (AFECompletionErrors.positive_error hN hY hprod))
  unfold AFEFunctionalIdentities.budget
  rw [abs_of_pos ht0]
  nlinarith

theorem uniform_afe : ApproximateFunctionalEquationObligation chiStandard := by
  apply AFECutoffReduction.of_eventual_integer_bound
  refine ⟨1702, by norm_num, 4, le_rfl, ?_⟩
  intro t N Y _ht hN hY _hbalance hprod
  exact integer_bound hN hY hprod

end HardyNearZeros.AFEUniformComplete
end
end
