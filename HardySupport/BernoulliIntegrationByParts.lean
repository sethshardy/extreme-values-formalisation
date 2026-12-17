import HardySupport.BernoulliFourierIntegral

/-! Integration by parts for the continuous periodic B2 kernel.
One-sided derivatives justify integer points without discarding them. -/
noncomputable section
namespace HardySupport.BernoulliIntegrationByParts
open PeriodicBernoulli MeasureTheory Set Filter Topology intervalIntegral

theorem intervalIntegrable_first (a b : ℝ) :
    IntervalIntegrable (fun u => (first u : ℂ)) volume a b := by
  rw [intervalIntegrable_iff']
  apply Measure.integrableOn_of_bounded (by simp) (by unfold first; fun_prop) (M := 1 / 2)
  filter_upwards [] with u
  simpa only [Complex.norm_real, Real.norm_eq_abs] using first_bound u

theorem finite_interval {a b : ℝ} (hab : a ≤ b) (g g' : ℝ → ℂ)
    (hg : ContinuousOn g (Icc a b))
    (hD : ∀ u ∈ Ioo a b, HasDerivWithinAt g (g' u) (Ioi u) u)
    (hg' : IntervalIntegrable g' volume a b) :
    (∫ u in a..b, (first u : ℂ) * g u) =
      ((second b : ℂ) * g b - (second a : ℂ) * g a) / 2 -
        (∫ u in a..b, (second u : ℂ) * g' u) / 2 := by
  have hc : Continuous (fun u => (second u : ℂ)) := Complex.continuous_ofReal.comp continuous_second
  have hfirst : IntervalIntegrable (fun u => (2 : ℂ) * (first u : ℂ)) volume a b :=
    (intervalIntegrable_first a b).const_mul 2
  have hsecD (u : ℝ) : HasDerivWithinAt (fun u => (second u : ℂ))
      ((2 : ℂ) * (first u : ℂ)) (Ioi u) u := by
    have hh := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt u (second_right_derivative u)
    simpa using hh
  have hh := integral_deriv_mul_eq_sub_of_hasDeriv_right hc.continuousOn
    (by simpa only [uIcc_of_le hab] using hg)
    (fun u _ => hsecD u)
    (by simpa only [min_eq_left hab, max_eq_right hab] using hD) hfirst hg'
  have hi1 : IntervalIntegrable (fun u => (2 : ℂ) * (first u : ℂ) * g u) volume a b :=
    hfirst.mul_continuousOn (by simpa only [uIcc_of_le hab] using hg)
  have hi2 : IntervalIntegrable (fun u => (second u : ℂ) * g' u) volume a b :=
    hg'.continuousOn_mul hc.continuousOn
  rw [integral_add hi1 hi2] at hh
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at hh
  linear_combination (1 / 2 : ℂ) * hh

theorem integrable_first_mul {a : ℝ} {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi a)) :
    IntegrableOn (fun u => (first u : ℂ) * g u) (Ioi a) :=
  hg.bdd_mul (by unfold first; fun_prop) ⟨1 / 2, fun u => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using first_bound u⟩

theorem integrable_second_mul {a : ℝ} {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi a)) :
    IntegrableOn (fun u => (second u : ℂ) * g u) (Ioi a) :=
  hg.bdd_mul ((Complex.continuous_ofReal.comp continuous_second).aestronglyMeasurable)
    ⟨1 / 6, fun u => by simpa only [Complex.norm_real, Real.norm_eq_abs] using second_bound u⟩

theorem half_line {a : ℝ} (g g' : ℝ → ℂ) (hc : ContinuousOn g (Ici a))
    (hD : ∀ u ∈ Ioi a, HasDerivWithinAt g (g' u) (Ioi u) u)
    (hg : IntegrableOn g (Ioi a)) (hg' : IntegrableOn g' (Ioi a))
    (hzero : Tendsto g atTop (𝓝 0)) :
    (∫ u in Ioi a, (first u : ℂ) * g u) = -(second a : ℂ) * g a / 2 -
      (∫ u in Ioi a, (second u : ℂ) * g' u) / 2 := by
  have hlim : Tendsto (fun R => (second R : ℂ) * g R) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun R => norm_nonneg _) (fun R => ?_)
      (show Tendsto (fun R => (1 / 6 : ℝ) * ‖g R‖) atTop (𝓝 0) by
        simpa only [norm_zero, mul_zero] using hzero.norm.const_mul (1 / 6 : ℝ))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (second_bound R) (norm_nonneg _)
  have hl := intervalIntegral_tendsto_integral_Ioi a (integrable_first_mul hg) tendsto_id
  have hr := intervalIntegral_tendsto_integral_Ioi a (integrable_second_mul hg') tendsto_id
  have he : (fun R : ℝ => ∫ u in a..R, (first u : ℂ) * g u) =ᶠ[atTop]
      (fun R => ((second R : ℂ) * g R - (second a : ℂ) * g a) / 2 -
        (∫ u in a..R, (second u : ℂ) * g' u) / 2) := by
    filter_upwards [eventually_ge_atTop a] with R hR
    exact finite_interval hR g g'
      (hc.mono (fun u hu => hu.1)) (fun u hu => hD u hu.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hg'.mono_set Ioc_subset_Ioi_self))
  have hright := ((hlim.sub_const ((second a : ℂ) * g a)).div_const 2).sub (hr.div_const 2)
  have hh := tendsto_nhds_unique hl (hright.congr' he.symm)
  simpa only [zero_sub, neg_mul] using hh

end HardySupport.BernoulliIntegrationByParts
