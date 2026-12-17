import HardySupport.GammaRadialGeometry
import HardyNearZeros.ZetaWindowFullStrip

/-! Admission-free bounded-strip Gamma control and the full C05 theorem.
The global closed-sector theorem C02 is not used or changed. -/
noncomputable section
namespace HardyNearZeros.GammaVerticalConsequences

theorem exists_gamma_bound : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ,
    1 / 2 ≤ s.re → s.re ≤ 3 → 4 ≤ |s.im| →
      ‖logDeriv Complex.Gamma s‖ ≤ K * Real.log |s.im| := by
  refine ⟨18, by norm_num, ?_⟩
  intro s hlo hhi him
  have hn : 4 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  have he := HardySupport.GammaVertical.digamma_stirling (show 0 < s.re by linarith)
    (show 1 / 2 ≤ |s.im| by linarith)
  have he' : ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ ≤ 3 / s.im ^ 2 := by
    convert he using 1
    congr 1
    dsimp [HardySupport.GammaSeries.digamma]
    ring
  have herr : 3 / s.im ^ 2 ≤ 3 := div_le_self (by norm_num)
    (by nlinarith [sq_abs s.im])
  have hi : ‖(1 : ℂ) / (2 * s)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul]
    norm_num only [Complex.norm_ofNat]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hspl : logDeriv Complex.Gamma s =
      (logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)) + Complex.log s -
        1 / (2 * s) := by ring
  have hh : ‖logDeriv Complex.Gamma s‖ ≤
      ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ + ‖Complex.log s‖ +
        ‖(1 : ℂ) / (2 * s)‖ := by
    calc
      _ = _ := congrArg norm hspl
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hl := GammaRightStripBound.norm_log_bound hlo hhi him
  have hlog := GammaRightStripBound.log_height_ge_half him
  nlinarith [hh, he', herr, hi, hl, hlog, Real.pi_lt_four]

theorem exists_correction_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 → 4 ≤ |s.im| →
      ‖ZetaReflectionBound.correction s‖ ≤ K * Real.log |s.im| := by
  obtain ⟨G, hG, hgb⟩ := exists_gamma_bound
  refine ⟨G + 2 * ‖Complex.log (2 * Real.pi)‖ + 3 * Real.pi, by positivity, ?_⟩
  intro s hlo hhi him
  have hi : 1 ≤ |((Real.pi : ℂ) * s / 2).im| := by
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_gt_three]
  have ht := HardySupport.ComplexTangentBound.norm_le_three hi
  have hp : ‖(Real.pi / 2 : ℂ)‖ = Real.pi / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have htan : ‖(Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤ 3 * Real.pi / 2 := by
    rw [norm_mul, hp]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.pi / 2 by positivity)]
  have hg := hgb s hlo hhi him
  have hh : ‖ZetaReflectionBound.correction s‖ ≤ ‖Complex.log (2 * Real.pi)‖ +
      ‖logDeriv Complex.Gamma s‖ + ‖(Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ :=
    (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  have hscale := mul_le_mul_of_nonneg_left (GammaRightStripBound.log_height_ge_half him)
    (show 0 ≤ 2 * ‖Complex.log (2 * Real.pi)‖ + 3 * Real.pi by positivity)
  nlinarith [hh, hg, htan, hscale]

theorem exists_local_bound : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, |σ| ≤ 2 → 4 ≤ t →
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    riemannZeta s ≠ 0 →
    ‖logDeriv riemannZeta s - ∑ z ∈ ZetaLocalZeroCount.zeros t,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log t :=
  ZetaWindowFromCorrection.exists_bound exists_correction_bound

end HardyNearZeros.GammaVerticalConsequences
