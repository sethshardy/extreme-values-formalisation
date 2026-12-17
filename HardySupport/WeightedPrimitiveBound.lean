import Mathlib

/-! Transfer a uniform bound on partial integrals to a differentiable amplitude. -/
noncomputable section
namespace HardySupport.WeightedPrimitiveBound
open Set MeasureTheory intervalIntegral

theorem weighted_integral_bound {a b M N H : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ 20 * a) (hM : 0 ≤ M) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (f : ℝ → ℂ) (G G' : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (G' x) x)
    (hcG' : ContinuousOn G' (Icc a b))
    (hamp : ∀ x ∈ Icc a b, |G x| ≤ M)
    (hamp' : ∀ x ∈ Icc a b, |G' x| ≤ N / a)
    (hprimitive : ∀ x ∈ Icc a b, ‖∫ t in a..x, f t‖ ≤ H) :
    ‖∫ x in a..b, (G x : ℂ) * f x‖ ≤ H * (M + 20 * N) := by
  let c : ℝ → ℝ := fun x => max a (min b x)
  have hc : ∀ x, c x ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hceq : ∀ x ∈ Icc a b, c x = x := by
    intro x hx
    simp only [c, min_eq_right hx.2, max_eq_right hx.1]
  let g : ℝ → ℂ := fun x => f (c x)
  have hg : Continuous g := hf.comp_continuous (by unfold c; fun_prop) hc
  let J : ℝ → ℂ := fun x => ∫ t in a..x, g t
  have hdJ : ∀ x : ℝ, HasDerivAt J (g x) x := fun x =>
    integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have heJ : ∀ x ∈ Icc a b, J x = ∫ t in a..x, f t := by
    intro x hx
    apply integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := by
      have hi : t ∈ Icc a x := by simpa [uIcc_of_le hx.1] using ht
      exact ⟨hi.1, hi.2.trans hx.2⟩
    simp only [g, hceq t ht']
  have hJ : ∀ x ∈ Icc a b, ‖J x‖ ≤ H := by
    intro x hx
    rw [heJ x hx]
    exact hprimitive x hx
  have hcJ : Continuous J := continuous_iff_continuousAt.mpr fun x => (hdJ x).continuousAt
  have hu' : IntervalIntegrable (fun x => (G' x : ℂ)) volume a b := by
    have ht : ContinuousOn G' (uIcc a b) := by simpa [uIcc_of_le hab] using hcG'
    exact (Complex.continuous_ofReal.comp_continuousOn ht).intervalIntegrable
  have hv' : IntervalIntegrable f volume a b := by
    exact (show ContinuousOn f (uIcc a b) by simpa [uIcc_of_le hab] using hf).intervalIntegrable
  have hi := integral_mul_deriv_eq_deriv_mul
    (u := fun x => (G x : ℂ)) (v := J) (u' := fun x => (G' x : ℂ)) (v' := f)
    (fun x hx => (hG x (by simpa [uIcc_of_le hab] using hx)).ofReal_comp)
    (fun x hx => by
      have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
      simpa only [g, hceq x hx'] using hdJ x) hu' hv'
  have hJa : J a = 0 := by simp [J]
  rw [hJa, mul_zero, sub_zero] at hi
  have hend : ‖(G b : ℂ) * J b‖ ≤ M * H := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hamp b ⟨hab, le_rfl⟩) (hJ b ⟨hab, le_rfl⟩) (norm_nonneg _) hM
  have hrem : ‖∫ x in a..b, (G' x : ℂ) * J x‖ ≤ (N / a * H) * (b - a) := by
    have hh := norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun x => (G' x : ℂ) * J x) (C := N / a * H) (fun x hx => by
      have hx' : x ∈ Icc a b := by
        have hu : x ∈ Ioc a b := by simpa [uIoc_of_le hab] using hx
        exact ⟨hu.1.le, hu.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hamp' x hx') (hJ x hx') (norm_nonneg _) (by positivity : 0 ≤ N / a))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have hlength : (N / a * H) * (b - a) ≤ 20 * N * H := by
    calc
      _ ≤ (N / a * H) * (20 * a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp <;> ring
  rw [hi]
  exact (norm_sub_le _ _).trans (by nlinarith)

end HardySupport.WeightedPrimitiveBound
