import HardySupport.MorseGaussianTransport
import HardySupport.MorseCompactAmplitude

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.LogarithmicStationaryCore -/
section


/-! A uniform local stationary asymptotic for the actual logarithmic phase
and power/log amplitude, with the nonlinear endpoint tails kept explicitly. -/
noncomputable section
namespace HardySupport.LogarithmicStationaryCore
open Set MeasureTheory intervalIntegral OscillatoryIntegral LogarithmicMorse MorseAmplitudeFamily

theorem actual_phase_identity {K u : ℝ} (hK : 0 < K)
    (hu : coordinate u ^ 2 = 2 * entropy u) :
    logPhase K (K * u) = K + MorseResidualIntegral.phase K u := by
  unfold logPhase MorseResidualIntegral.phase
  rw [mul_div_cancel_left₀ u hK.ne', hu]
  unfold entropy
  ring

theorem actual_wave_identity {K u : ℝ} (hK : 0 < K)
    (hu : coordinate u ^ 2 = 2 * entropy u) :
    wave (logPhase K) (K * u) = Complex.exp (Complex.I * (K : ℂ)) *
      wave (MorseResidualIntegral.phase K) u := by
  unfold wave
  rw [actual_phase_identity hK hu, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem uniform_local_asymptotic (m : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ K : ℝ, 0 < K →
    ∀ a ∈ Icc (1 - δ) (1 + δ), ∀ b ∈ Icc (1 - δ) (1 + δ), a < 1 → 1 < b →
      ‖(∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (logPhase K) (K * u)) -
        Complex.exp (Complex.I * (K : ℂ)) * ((1 / Real.sqrt K : ℝ) : ℂ) * FresnelNormalization.main‖ ≤
      C / K + 2 / (K * (-coordinate a)) + 2 / (K * coordinate b) := by
  obtain ⟨δr, C, hδr, hδr2, hC, hr⟩ := MorseResidualIntegral.uniform_integral_remainder m
  obtain ⟨δq, hδq, hδq2, hq⟩ := local_coordinate
  let δ := min δr δq
  refine ⟨δ, C, lt_min hδr hδq, (min_le_left _ _).trans hδr2, hC, ?_⟩
  intro σ hσ ell hell K hK a ha b hb ha1 hb1
  have hab : a ≤ b := (ha1.trans hb1).le
  have hmR : ∀ u ∈ Icc (1 - δ) (1 + δ), u ∈ Icc (1 - δr) (1 + δr) := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2, min_le_left δr δq]
  have hmQ : ∀ u ∈ Icc a b, u ∈ Icc (1 - δq) (1 + δq) := by
    intro u hu
    constructor <;> linarith [ha.1, hb.2, hu.1, hu.2, min_le_right δr δq]
  have hc : ∀ u ∈ uIcc a b, AnalyticAt ℝ coordinate u := by
    intro u hu
    exact (hq u (hmQ u (by simpa only [uIcc_of_le hab] using hu))).2.1
  have hcont : ContinuousOn (wave (MorseResidualIntegral.phase K)) (uIcc a b) := by
    apply continuousOn_wave
    intro u hu
    exact (MorseResidualIntegral.phase_hasDerivAt K (hc u hu)).continuousAt.continuousWithinAt
  have hfamily : ContinuousOn (fun u => (family m (σ, ell) u : ℂ)) (uIcc a b) := by
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    exact (Complex.continuous_ofReal.continuousAt.comp
      (family_analyticAt m (σ, ell) (hq u (hmQ u hu')).1).continuousAt).continuousWithinAt
  have hderiv : ContinuousOn (fun u => ((deriv coordinate u : ℝ) : ℂ)) (uIcc a b) :=
    fun u hu => (Complex.continuous_ofReal.continuousAt.comp (hc u hu).deriv.continuousAt).continuousWithinAt
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (hfamily.mul hcont).intervalIntegrable (hderiv.mul hcont).intervalIntegrable
  have hres := hr σ hσ ell hell K hK a (hmR a ha) b (hmR b hb) hab
  have hEq : (∫ u in a..b, ((family m (σ, ell) u - deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u) =
      (∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (MorseResidualIntegral.phase K) u) -
      (∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u) := by
    rw [← hsub]
    apply integral_congr
    intro u hu
    simp only [Complex.ofReal_sub, sub_mul]
  rw [hEq] at hres
  have htail := MorseGaussianTransport.gaussian_tail_error hK ha1 hb1 hc
  have hsum := (norm_sub_le_norm_sub_add_norm_sub
    (∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (MorseResidualIntegral.phase K) u)
    (∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u)
    (((1 / Real.sqrt K : ℝ) : ℂ) * FresnelNormalization.main)).trans (add_le_add hres htail)
  have hactual : (∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (logPhase K) (K * u)) =
      Complex.exp (Complex.I * (K : ℂ)) *
        ∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (MorseResidualIntegral.phase K) u := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    simp only [Function.comp_apply]
    rw [actual_wave_identity hK (hq u (hmQ u hu')).2.2.2]
    ring
  rw [hactual, mul_assoc, ← mul_sub, norm_mul]
  have hn : ‖Complex.exp (Complex.I * (K : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hn, one_mul]
  exact hsum.trans_eq (by ring)

end HardySupport.LogarithmicStationaryCore
end
end

/-! ## HardySupport.MorseCompactIntegral -/
section



/-! Uniform actual stationary asymptotics on any fixed compact positive
interval containing the critical point, with no clipping condition. -/
noncomputable section
namespace HardySupport.MorseCompactIntegral
open Set MeasureTheory intervalIntegral OscillatoryIntegral LogarithmicMorse
open MorseAmplitudeFamily MorseAmplitudeResidual MorseResidualIntegral

theorem uniform_integral_remainder_on (m : ℕ) {l h : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (h1h : 1 ≤ h) : ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ K : ℝ, 0 < K →
    ∀ a ∈ Icc l h, ∀ b ∈ Icc l h, a ≤ b →
      ‖∫ u in a..b, ((family m (σ, ell) u - deriv coordinate u : ℝ) : ℂ) * wave (phase K) u‖ ≤ C / K := by
  obtain ⟨C, hC, hr⟩ := MorseCompactAmplitude.uniform_residual_bounds_on m hl hl1 h1h
  have hlen : 0 ≤ h - l := by linarith
  refine ⟨(2 + h - l) * C, mul_pos (by linarith) hC, ?_⟩
  intro σ hσ ell hell K hK a ha b hb hab
  let p : ℝ × ℝ := (σ, ell)
  have hmem : ∀ u ∈ Icc a b, u ∈ Icc l h := fun u hu =>
    ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hcoord : ∀ u ∈ Icc a b, AnalyticAt ℝ coordinate u :=
    fun u hu => LogarithmicMorseGlobal.coordinate_analyticAt (hl.trans_le (hmem u hu).1)
  have hres : ∀ u ∈ Icc a b, AnalyticAt ℝ (MorseAmplitudeResidual.residual m p) u :=
    fun u hu => (hr σ hσ ell hell u (hmem u hu)).1
  let H := fun u => -(MorseAmplitudeResidual.residual m p u) / K
  let H' := fun u => -(deriv (MorseAmplitudeResidual.residual m p) u) / K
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
      (hr σ hσ ell hell u (hmem u hu)).2.1) hK.le
  have hH'bound : ∀ u ∈ Icc a b, |H' u| ≤ C / K := by
    intro u hu
    dsimp [H']
    rw [abs_div, abs_neg, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using
      (hr σ hσ ell hell u (hmem u hu)).2.2.1) hK.le
  have hbound := norm_integral_le_boundary_variation hab (phase K) F' H H'
    (fun u hu => phase_hasDerivAt K (hcoord u hu)) hH hF' hcH'
  have hEq : (∫ u in a..b, ((H u * F' u : ℝ) : ℂ) * wave (phase K) u) =
      ∫ u in a..b, ((family m p u - deriv coordinate u : ℝ) : ℂ) * wave (phase K) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    have he : H u * F' u = family m p u - deriv coordinate u := by
      change H u * F' u = family m (σ, ell) u - deriv coordinate u
      rw [(hr σ hσ ell hell u (hmem u hu')).2.2.2]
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
        · exact intervalIntegral.intervalIntegrable_const
        · intro u hu
          exact hH'bound u hu
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlen : b - a ≤ h - l := by linarith [ha.1, hb.2]
  have hh := mul_le_mul_of_nonneg_left hlen (div_nonneg hC.le hK.le)
  have hba := hHbound a ⟨le_rfl, hab⟩
  have hbb := hHbound b ⟨hab, le_rfl⟩
  change ‖∫ u in a..b, ((family m p u - deriv coordinate u : ℝ) : ℂ) * wave (phase K) u‖ ≤ _
  calc
    _ ≤ (2 + h - l) * (C / K) := by nlinarith
    _ = _ := by ring

theorem uniform_asymptotic_on (m : ℕ) {l h : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (h1h : 1 ≤ h) : ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ K : ℝ, 0 < K →
    ∀ a ∈ Icc l h, ∀ b ∈ Icc l h, a < 1 → 1 < b →
      ‖(∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (logPhase K) (K * u)) -
        Complex.exp (Complex.I * (K : ℂ)) * ((1 / Real.sqrt K : ℝ) : ℂ) * FresnelNormalization.main‖ ≤
      C / K + 2 / (K * (-coordinate a)) + 2 / (K * coordinate b) := by
  obtain ⟨C, hC, hr⟩ := uniform_integral_remainder_on m hl hl1 h1h
  refine ⟨C, hC, ?_⟩
  intro σ hσ ell hell K hK a ha b hb ha1 hb1
  have hab : a ≤ b := (ha1.trans hb1).le
  have hmem : ∀ u ∈ Icc a b, u ∈ Icc l h := fun u hu =>
    ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hc : ∀ u ∈ uIcc a b, AnalyticAt ℝ coordinate u := by
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    exact LogarithmicMorseGlobal.coordinate_analyticAt (hl.trans_le (hmem u hu').1)
  have hcont : ContinuousOn (wave (MorseResidualIntegral.phase K)) (uIcc a b) := by
    apply continuousOn_wave
    intro u hu
    exact (MorseResidualIntegral.phase_hasDerivAt K (hc u hu)).continuousAt.continuousWithinAt
  have hfamily : ContinuousOn (fun u => (family m (σ, ell) u : ℂ)) (uIcc a b) := by
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    exact (Complex.continuous_ofReal.continuousAt.comp
      (family_analyticAt m (σ, ell) (hl.trans_le (hmem u hu').1)).continuousAt).continuousWithinAt
  have hderiv : ContinuousOn (fun u => ((deriv coordinate u : ℝ) : ℂ)) (uIcc a b) :=
    fun u hu => (Complex.continuous_ofReal.continuousAt.comp (hc u hu).deriv.continuousAt).continuousWithinAt
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (hfamily.mul hcont).intervalIntegrable (hderiv.mul hcont).intervalIntegrable
  have hres := hr σ hσ ell hell K hK a ha b hb hab
  have hEq : (∫ u in a..b, ((family m (σ, ell) u - deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u) =
      (∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (MorseResidualIntegral.phase K) u) -
      (∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u) := by
    rw [← hsub]
    apply integral_congr
    intro u hu
    simp only [Complex.ofReal_sub, sub_mul]
  rw [hEq] at hres
  have htail := MorseGaussianTransport.gaussian_tail_error hK ha1 hb1 hc
  have hsum := (norm_sub_le_norm_sub_add_norm_sub
    (∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (MorseResidualIntegral.phase K) u)
    (∫ u in a..b, ((deriv coordinate u : ℝ) : ℂ) * wave (MorseResidualIntegral.phase K) u)
    (((1 / Real.sqrt K : ℝ) : ℂ) * FresnelNormalization.main)).trans (add_le_add hres htail)
  have hactual : (∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (logPhase K) (K * u)) =
      Complex.exp (Complex.I * (K : ℂ)) *
        ∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (MorseResidualIntegral.phase K) u := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro u hu
    have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
    simp only [Function.comp_apply]
    rw [LogarithmicStationaryCore.actual_wave_identity hK (LogarithmicMorseGlobal.quadratic_identity (hl.trans_le (hmem u hu').1))]
    ring
  rw [hactual, mul_assoc, ← mul_sub, norm_mul]
  have hn : ‖Complex.exp (Complex.I * (K : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hn, one_mul]
  exact hsum.trans_eq (by ring)

theorem tail_comparison {K c d J : ℝ} (hK : 0 < K) (hc : 0 < c) (hd : 0 < d) (hJ : c ≤ J) :
    2 / (K * (d * J)) ≤ (2 / c) / (K * d) := by
  calc
    _ ≤ 2 / (K * (d * c)) := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hd.le) hK.le)
    _ = _ := by ring

theorem uniform_linear_endpoint_asymptotic (m : ℕ) {l h : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (h1h : 1 ≤ h) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ K : ℝ, 0 < K →
    ∀ a ∈ Icc l h, ∀ b ∈ Icc l h, a < 1 → 1 < b →
      ‖(∫ u in a..b, (family m (σ, ell) u : ℂ) * wave (logPhase K) (K * u)) -
        Complex.exp (Complex.I * (K : ℂ)) * ((1 / Real.sqrt K : ℝ) : ℂ) * FresnelNormalization.main‖ ≤
      C / K + D / (K * (1 - a)) + D / (K * (b - 1)) := by
  obtain ⟨C, hC, hest⟩ := uniform_asymptotic_on m hl hl1 h1h
  obtain ⟨c, hc, hroot⟩ := LogarithmicMorseGlobal.compact_root_lower_bound hl (hl1.trans h1h)
  refine ⟨C, 2 / c, hC, by positivity, ?_⟩
  intro σ hσ ell hell K hK a ha b hb ha1 hb1
  have hA := tail_comparison hK hc (sub_pos.mpr ha1) (hroot a ha)
  have hB := tail_comparison hK hc (sub_pos.mpr hb1) (hroot b hb)
  have heA : -coordinate a = (1 - a) * rootFactor a := by unfold coordinate; ring
  have heB : coordinate b = (b - 1) * rootFactor b := rfl
  have hh := hest σ hσ ell hell K hK a ha b hb ha1 hb1
  rw [heA, heB] at hh
  linarith

end HardySupport.MorseCompactIntegral
end
end
