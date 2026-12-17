import HardyNearZeros.PntZetaContinuation

/-! Mellin transforms of bounded measurable partial sums. All improper
integrals below are proved integrable on the stated positive half-plane. -/
noncomputable section
namespace HardySupport.BoundedMellin
open Set MeasureTheory Filter Topology Complex

def integral (A : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1))

theorem integrable {A : ℝ → ℂ} {B : ℝ} (hA : Measurable A)
    (hb : ∀ t, ‖A t‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  exact (integrableOn_Ioi_cpow_of_lt (by simpa using hs)
    (by norm_num : (0 : ℝ) < 1)).bdd_mul hA.aestronglyMeasurable ⟨B, hb⟩

theorem norm_integral_le {A : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t, ‖A t‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    ‖integral A s‖ ≤ B / s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1)
    (by norm_num : (0 : ℝ) < 1)).const_mul B
  have hh := norm_integral_le_of_norm_le (f := fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1))) hi (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by have ht1 : 1 < t := ht; linarith : 0 < t)]
    simp only [neg_re, add_re, one_re]
    rw [show -(s.re + 1) = -s.re - 1 by ring]
    exact mul_le_mul_of_nonneg_right (hb t)
      (Real.rpow_nonneg (by have ht1 : 1 < t := ht; linarith) (-s.re - 1)))
  unfold integral
  apply hh.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1)
    (by norm_num : (0 : ℝ) < 1)]
  simp only [Real.one_rpow]
  ring

theorem integrable_log {A : ℝ → ℂ} {B : ℝ} (hA : Measurable A)
    (hb : ∀ t, ‖A t‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1)) * (-Real.log t)) (Ioi 1) := by
  have hi := HardyNearZeros.PntZetaSummation.integrable_log_over_pow
    (by linarith : -s.re < 0) (by norm_num : 0 < (1 : ℕ))
  simp only [Nat.cast_one] at hi
  have hm : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)) * (-Real.log t))
      (volume.restrict (Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.continuousOn.cpow_const (fun t ht =>
        Complex.ofReal_mem_slitPlane.mpr (by have ht1 : 1 < t := ht; linarith : 0 < t))
    · exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (by intro t ht; exact (show t ≠ 0 by have ht1 : 1 < t := ht; linarith)))).neg
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1)) * (-Real.log t)) (Ioi 1) := by
    apply (integrable_norm_iff hm).mp
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by have ht1 : 1 < t := ht; linarith : 0 < t)]
    simp only [neg_re, add_re, one_re, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos (by have ht1 : 1 < t := ht; linarith) _),
      show -(s.re + 1) = -s.re - 1 by ring]
  simpa only [mul_assoc] using hint.bdd_mul hA.aestronglyMeasurable ⟨B, hb⟩

theorem hasDerivAt_integral {A : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hA : Measurable A) (hb : ∀ t, ‖A t‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (integral A)
      (∫ t in Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1)) * (-Real.log t)) s := by
  let F : ℂ → ℝ → ℂ := fun z t => A t * (t : ℂ) ^ (-(z + 1))
  let F' : ℂ → ℝ → ℂ := fun z t => A t * (t : ℂ) ^ (-(z + 1)) * (-Real.log t)
  let bound : ℝ → ℝ := fun t => B * (‖t ^ (-s.re / 2 - 1)‖ * ‖Real.log t‖)
  let μ : Measure ℝ := volume.restrict (Ioi 1)
  have he : 0 < s.re / 2 := by positivity
  have hmeas : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have hh : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hh] with z hz
    exact (integrable hA hb hz).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s (s.re / 2), ‖F' z t‖ ≤ bound t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    intro z hz
    have ht0 : 0 < t := by have ht1 : 1 < t := ht; linarith
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    simp only [Complex.sub_re] at hr
    have hp : t ^ (-z.re - 1) ≤ t ^ (-s.re / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [neg_re, add_re, one_re, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    rw [show -(z.re + 1) = -z.re - 1 by ring]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul (hb t) hp (by positivity) hB) (abs_nonneg (Real.log t))
  have hdiff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s (s.re / 2),
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    intro z _
    have ht0 : 0 < t := by have ht1 : 1 < t := ht; linarith
    have hd := ((hasDerivAt_id z).add_const 1).neg.const_cpow
      (c := (t : ℂ)) (Or.inl (by exact_mod_cast ht0.ne'))
    have hh := hd.const_mul (A t)
    convert hh using 1 <;>
      simp [F, F', Complex.ofReal_log ht0.le, mul_assoc]
  have hi := (HardyNearZeros.PntZetaSummation.integrable_log_over_pow
    (by linarith : -s.re / 2 < 0) (by norm_num : 0 < (1 : ℕ))).const_mul B
  simp only [Nat.cast_one] at hi
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (ε := s.re / 2) (bound := bound) he hmeas (integrable hA hb hs)
    (integrable_log hA hb hs).aestronglyMeasurable hbound hi hdiff).2

theorem analyticOnNhd_integral {A : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hA : Measurable A) (hb : ∀ t, ‖A t‖ ≤ B) :
    AnalyticOnNhd ℂ (integral A) {s : ℂ | 0 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  exact (hasDerivAt_integral hB hA hb hs).differentiableAt.differentiableWithinAt

end HardySupport.BoundedMellin
