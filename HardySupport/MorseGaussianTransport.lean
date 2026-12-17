import HardySupport.MorseCompactAmplitude
import HardySupport.FresnelIntegral

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.MorseResidualIntegral -/
section


/-! Uniform O(1/K) bound for the actual normalised amplitude residual on a
fixed relative neighbourhood of the logarithmic stationary point. -/
noncomputable section
namespace HardySupport.MorseResidualIntegral
open Set MeasureTheory OscillatoryIntegral LogarithmicMorse MorseAmplitudeFamily MorseAmplitudeResidual

def phase (K u : ℝ) : ℝ := -(K / 2) * coordinate u ^ 2

theorem phase_hasDerivAt (K : ℝ) {u : ℝ} (hu : AnalyticAt ℝ coordinate u) :
    HasDerivAt (phase K) (-K * coordinate u * deriv coordinate u) u := by
  convert (hu.differentiableAt.hasDerivAt.pow 2).const_mul (-(K / 2)) using 1 <;>
    simp [phase] <;> ring

theorem uniform_integral_remainder (m : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ K : ℝ, 0 < K →
    ∀ a ∈ Icc (1 - δ) (1 + δ), ∀ b ∈ Icc (1 - δ) (1 + δ), a ≤ b →
      ‖∫ u in a..b, ((family m (σ, ell) u - deriv coordinate u : ℝ) : ℂ) * wave (phase K) u‖ ≤ C / K := by
  obtain ⟨δr, C, hδr, hδr2, hC, hr⟩ := uniform_residual_bounds m
  obtain ⟨δq, hδq, hδq2, hq⟩ := local_coordinate
  let δ := min δr δq
  have hδ : 0 < δ := lt_min hδr hδq
  have hδ2 : δ ≤ 1 / 2 := (min_le_left _ _).trans hδr2
  refine ⟨δ, 3 * C, hδ, hδ2, by positivity, ?_⟩
  intro σ hσ ell hell K hK a ha b hb hab
  let p : ℝ × ℝ := (σ, ell)
  have hmem : ∀ u ∈ Icc a b, u ∈ Icc (1 - δ) (1 + δ) := fun u hu =>
    ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hmR : ∀ u ∈ Icc a b, u ∈ Icc (1 - δr) (1 + δr) := by
    intro u hu
    have hh := hmem u hu
    constructor <;> linarith [hh.1, hh.2, min_le_left δr δq]
  have hmQ : ∀ u ∈ Icc a b, u ∈ Icc (1 - δq) (1 + δq) := by
    intro u hu
    have hh := hmem u hu
    constructor <;> linarith [hh.1, hh.2, min_le_right δr δq]
  have hcoord : ∀ u ∈ Icc a b, AnalyticAt ℝ coordinate u := fun u hu => (hq u (hmQ u hu)).2.1
  have hres : ∀ u ∈ Icc a b, AnalyticAt ℝ (residual m p) u :=
    fun u hu => (hr σ hσ ell hell u (hmR u hu)).1
  let H := fun u => -(residual m p u) / K
  let H' := fun u => -(deriv (residual m p) u) / K
  let F' := fun u => -K * coordinate u * deriv coordinate u
  have hH : ∀ u ∈ Icc a b, HasDerivAt H (H' u) u :=
    fun u hu => (hres u hu).differentiableAt.hasDerivAt.neg.div_const K
  have hF' : ContinuousOn F' (Icc a b) := by
    intro u hu
    exact ((continuousAt_const.mul (hcoord u hu).continuousAt).mul
      (hcoord u hu).deriv.continuousAt).continuousWithinAt
  have hcH' : ContinuousOn H' (Icc a b) := by
    intro u hu
    exact ((hres u hu).deriv.continuousAt.neg.div_const K).continuousWithinAt
  have hHbound : ∀ u ∈ Icc a b, |H u| ≤ C / K := by
    intro u hu
    dsimp [H]
    rw [abs_div, abs_neg, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using
      (hr σ hσ ell hell u (hmR u hu)).2.1) hK.le
  have hH'bound : ∀ u ∈ Icc a b, |H' u| ≤ C / K := by
    intro u hu
    dsimp [H']
    rw [abs_div, abs_neg, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using
      (hr σ hσ ell hell u (hmR u hu)).2.2.1) hK.le
  have hbound := norm_integral_le_boundary_variation hab (phase K) F' H H'
    (fun u hu => phase_hasDerivAt K (hcoord u hu)) hH hF' hcH'
  have hEq : (∫ u in a..b, ((H u * F' u : ℝ) : ℂ) * wave (phase K) u) =
      ∫ u in a..b, ((family m p u - deriv coordinate u : ℝ) : ℂ) * wave (phase K) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    have he : H u * F' u = family m p u - deriv coordinate u := by
      change H u * F' u = family m (σ, ell) u - deriv coordinate u
      rw [(hr σ hσ ell hell u (hmR u hu')).2.2.2]
      dsimp [H, F']
      field_simp <;> ring
    simp only [he]
  rw [hEq] at hbound
  have hvar : (∫ u in a..b, |H' u|) ≤ (C / K) * (b - a) := by
    calc
      _ ≤ ∫ _u in a..b, C / K := by
        apply intervalIntegral.integral_mono_on hab
        · exact (show ContinuousOn (fun u => |H' u|) (uIcc a b) by
            simpa only [uIcc_of_le hab] using hcH'.abs).intervalIntegrable
        · exact intervalIntegrable_const
        · intro u hu
          exact hH'bound u hu
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlen : b - a ≤ 1 := by linarith [ha.1, hb.2]
  have hh := mul_le_mul_of_nonneg_left hlen (div_nonneg hC.le hK.le)
  have hba := hHbound a ⟨le_rfl, hab⟩
  have hbb := hHbound b ⟨hab, le_rfl⟩
  change ‖∫ u in a..b, ((family m p u - deriv coordinate u : ℝ) : ℂ) * wave (phase K) u‖ ≤ _
  calc
    _ ≤ 3 * (C / K) := by linarith
    _ = _ := by ring

end HardySupport.MorseResidualIntegral
end
end

/-! ## HardySupport.MorseGaussianTransport -/
section



/-! Exact nonlinear transport to the Gaussian integral and its true endpoint
tails. The endpoints are the Morse images, not linear approximations. -/
noncomputable section
namespace HardySupport.MorseGaussianTransport
open Set MeasureTheory intervalIntegral LogarithmicMorse OscillatoryIntegral

theorem wave_identity {K : ℝ} (hK : 0 < K) (u : ℝ) :
    wave (MorseResidualIntegral.phase K) u = FresnelIntegral.wave (Real.sqrt K * coordinate u) := by
  have hs : ((Real.sqrt K : ℝ) : ℂ) ^ 2 = (K : ℂ) := by exact_mod_cast Real.sq_sqrt hK.le
  unfold wave MorseResidualIntegral.phase FresnelIntegral.wave ComplexGaussianTail.gaussian
    FresnelNormalization.coefficient
  push_cast
  rw [mul_pow, hs]
  congr 1
  ring

theorem gaussian_transport {K a b : ℝ} (hK : 0 < K)
    (hq : ∀ u ∈ uIcc a b, AnalyticAt ℝ coordinate u) :
    (∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u) =
      ((1 / Real.sqrt K : ℝ) : ℂ) *
        ∫ v in (Real.sqrt K * coordinate a)..(Real.sqrt K * coordinate b), FresnelIntegral.wave v := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hh := integral_comp_smul_deriv
    (fun u hu => (hq u hu).differentiableAt.hasDerivAt.const_mul (Real.sqrt K))
    (show ContinuousOn (fun u => Real.sqrt K * deriv coordinate u) (uIcc a b) from
      fun u hu => (continuousAt_const.mul (hq u hu).deriv.continuousAt).continuousWithinAt)
    (show Continuous FresnelIntegral.wave from
      ComplexGaussianTail.continuous_gaussian FresnelNormalization.coefficient)
  have hi : (∫ v in (Real.sqrt K * coordinate a)..(Real.sqrt K * coordinate b), FresnelIntegral.wave v) =
      (Real.sqrt K : ℂ) * ∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u := by
    rw [← hh, ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro u hu
    simp only [Function.comp_apply]
    rw [wave_identity hK]
    simp [Complex.real_smul, mul_assoc]
  rw [hi]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']

theorem coordinate_neg {a : ℝ} (ha : a < 1) : coordinate a < 0 := by
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (Real.exp_pos _)

theorem coordinate_pos {b : ℝ} (hb : 1 < b) : 0 < coordinate b := by
  exact mul_pos (sub_pos.mpr hb) (Real.exp_pos _)

theorem gaussian_tail_error {K a b : ℝ} (hK : 0 < K) (ha : a < 1) (hb : 1 < b)
    (hq : ∀ u ∈ uIcc a b, AnalyticAt ℝ coordinate u) :
    ‖(∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u) -
        ((1 / Real.sqrt K : ℝ) : ℂ) * FresnelNormalization.main‖ ≤
      2 / (K * (-coordinate a)) + 2 / (K * coordinate b) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hca := coordinate_neg ha
  have hcb := coordinate_pos hb
  have hf := FresnelIntegral.two_sided_error (mul_neg_of_pos_of_neg hs hca) (mul_pos hs hcb)
  rw [gaussian_transport hK hq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hs)]
  have hh := mul_le_mul_of_nonneg_left hf (le_of_lt (one_div_pos.mpr hs))
  have he : (1 / Real.sqrt K) *
      (2 / (-(Real.sqrt K * coordinate a)) + 2 / (Real.sqrt K * coordinate b)) =
      2 / (K * (-coordinate a)) + 2 / (K * coordinate b) := by
    rw [show -(Real.sqrt K * coordinate a) = Real.sqrt K * (-coordinate a) by ring]
    calc
      _ = 2 / ((Real.sqrt K) ^ 2 * (-coordinate a)) + 2 / ((Real.sqrt K) ^ 2 * coordinate b) := by ring
      _ = _ := by rw [Real.sq_sqrt hK.le]
  exact hh.trans_eq he

end HardySupport.MorseGaussianTransport
end
end
