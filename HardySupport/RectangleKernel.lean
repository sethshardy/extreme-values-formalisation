import HardySupport.LogarithmicHeight
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.HorizontalPoleIntegral -/
section


/-! An L1 bound for a simple pole along a bounded horizontal segment.
The dependence on the vertical distance is logarithmic, rather than its
reciprocal. This estimate can be summed with analytic multiplicities. -/
noncomputable section
namespace HardySupport.HorizontalPoleIntegral
open Set MeasureTheory

def point (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

theorem point_sub_ne_zero (t : ℝ) (ρ : ℂ) (ht : t ≠ ρ.im) (σ : ℝ) : point σ t - ρ ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  norm_num [point] at hi
  exact ht (by linarith)

theorem pole_norm_continuous (t : ℝ) (ρ : ℂ) (ht : t ≠ ρ.im) :
    Continuous (fun σ : ℝ => ‖(point σ t - ρ)⁻¹‖) := by
  have hp : Continuous (fun σ : ℝ => point σ t - ρ) := by unfold point; fun_prop
  exact (hp.inv₀ (point_sub_ne_zero t ρ ht)).norm

theorem pole_norm_le (σ t : ℝ) (ρ : ℂ) (ht : t ≠ ρ.im) :
    ‖(point σ t - ρ)⁻¹‖ ≤ 2 / (|σ - ρ.re| + |t - ρ.im|) := by
  have hd : 0 < |σ - ρ.re| + |t - ρ.im| :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr ht))
  have hn : 0 < ‖point σ t - ρ‖ := norm_pos_iff.mpr (point_sub_ne_zero t ρ ht σ)
  have hr := Complex.abs_re_le_norm (point σ t - ρ)
  have hi := Complex.abs_im_le_norm (point σ t - ρ)
  norm_num only [point, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hr hi
  change |σ - ρ.re| ≤ ‖point σ t - ρ‖ at hr
  change |t - ρ.im| ≤ ‖point σ t - ρ‖ at hi
  rw [norm_inv, ← one_div]
  exact (div_le_div_iff₀ hn hd).mpr (by linarith)

theorem reciprocal_integrable {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => 1 / (|u| + d)) volume a b :=
  (continuous_const.div (continuous_abs.add continuous_const) (fun _ => by positivity)).intervalIntegrable _ _

theorem reciprocal_integral {d : ℝ} (hd : 0 < d) :
    (∫ u in (-2 : ℝ)..2, 1 / (|u| + d)) = 2 * (Real.log (d + 2) - Real.log d) := by
  have hp : (∫ u in (0 : ℝ)..2, 1 / (|u| + d)) = Real.log (d + 2) - Real.log d := by
    have he : (∫ u in (0 : ℝ)..2, 1 / (|u| + d)) = ∫ u in (0 : ℝ)..2, 1 / (u + d) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
      change 1 / (|u| + d) = 1 / (u + d)
      rw [abs_of_nonneg hu.1]
    rw [he, intervalIntegral.integral_comp_add_right (f := fun u : ℝ => 1 / u) d,
      integral_one_div_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    simp only [zero_add, add_comm 2 d]
  have hn := intervalIntegral.integral_comp_neg (f := fun u : ℝ => 1 / (|u| + d)) (a := 0) (b := 2)
  simp only [abs_neg, neg_zero] at hn
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (reciprocal_integrable hd (-2) 0) (reciprocal_integrable hd 0 2)
  rw [← ha, ← hn, hp]
  ring

theorem integral_bound {a b t : ℝ} {ρ : ℂ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hr : 0 ≤ ρ.re) (hr1 : ρ.re ≤ 1) (ht : t ≠ ρ.im) (hd : |t - ρ.im| ≤ 2) :
    (∫ σ in a..b, ‖(point σ t - ρ)⁻¹‖) ≤
      4 * (Real.log 4 + LogarithmicHeight.cost (t - ρ.im)) := by
  let d := |t - ρ.im|
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hi : IntervalIntegrable (fun σ : ℝ => 1 / (|σ - ρ.re| + d)) volume a b :=
    by simpa only [sub_add_cancel] using (reciprocal_integrable hd0 (a - ρ.re) (b - ρ.re)).comp_sub_right ρ.re
  have hmono := intervalIntegral.integral_mono_on hab
    ((pole_norm_continuous t ρ ht).intervalIntegrable a b) (hi.const_mul 2)
    (fun σ _ => by simpa only [div_eq_mul_inv, one_mul] using pole_norm_le σ t ρ ht)
  have hsub : (∫ σ in a..b, 1 / (|σ - ρ.re| + d)) ≤
      ∫ u in (-2 : ℝ)..2, 1 / (|u| + d) := by
    rw [intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => 1 / (|u| + d)) ρ.re]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun _ => by positivity)) (reciprocal_integrable hd0 _ _)
  rw [intervalIntegral.integral_const_mul] at hmono
  have he := reciprocal_integral hd0
  have hl : Real.log (d + 2) ≤ Real.log 4 := Real.log_le_log (by positivity) (by dsimp [d]; linarith)
  have hn : -Real.log d ≤ LogarithmicHeight.cost (t - ρ.im) := by
    dsimp [d, LogarithmicHeight.cost]
    rw [Real.log_abs]
    exact neg_le_abs _
  nlinarith

end HardySupport.HorizontalPoleIntegral
end
end

/-! ## HardySupport.RectangleKernel -/
section


/-! The classical positively oriented rectangle integral of the simple-pole kernel. -/
noncomputable section
open MeasureTheory
namespace HardySupport.RectangleKernel

def boundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
  (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
  Complex.I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I))

theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.log_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz

theorem log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact Complex.arg_neg_eq_arg_add_pi_of_im_neg hz

theorem log_line_integral (u v : ℂ) (A B : ℝ)
    (hslit : ∀ t ∈ Set.uIcc A B, u + (t : ℂ) * v ∈ Complex.slitPlane) :
    (∫ t in A..B, (u + (t : ℂ) * v)⁻¹ * v) =
      Complex.log (u + (B : ℂ) * v) - Complex.log (u + (A : ℂ) * v) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hh := (Complex.hasDerivAt_log (hslit t ht)).comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const v).const_add u)
    simpa only [one_mul] using hh.comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    exact ContinuousOn.inv₀ (by fun_prop) (fun t ht => Complex.slitPlane_ne_zero (hslit t ht))

theorem horizontal_kernel {z : ℂ} (a b y : ℝ) (hy : y ≠ z.im) :
    (∫ x in a..b, (((x : ℂ) + (y : ℂ) * Complex.I) - z)⁻¹) =
      Complex.log ((b : ℂ) + (y : ℂ) * Complex.I - z) -
        Complex.log ((a : ℂ) + (y : ℂ) * Complex.I - z) := by
  have hh := log_line_integral ((y : ℂ) * Complex.I - z) 1 a b (by
    intro t ht
    right
    simpa using sub_ne_zero.mpr hy)
  have he : ∀ t : ℝ, (y : ℂ) * Complex.I - z + (t : ℂ) =
      (t : ℂ) + (y : ℂ) * Complex.I - z := by intro t; ring
  simpa only [mul_one, he] using hh

theorem right_kernel {z : ℂ} (x c d : ℝ) (hx : z.re < x) :
    Complex.I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) =
      Complex.log ((x : ℂ) + (d : ℂ) * Complex.I - z) -
        Complex.log ((x : ℂ) + (c : ℂ) * Complex.I - z) := by
  have hh := log_line_integral ((x : ℂ) - z) Complex.I c d (by
    intro t ht
    left
    simpa using sub_pos.mpr hx)
  have he : ∀ t : ℝ, (x : ℂ) - z + (t : ℂ) * Complex.I =
      (x : ℂ) + (t : ℂ) * Complex.I - z := by intro t; ring
  rw [mul_comm Complex.I, ← intervalIntegral.integral_mul_const]
  simpa only [he] using hh

theorem left_kernel {z : ℂ} (x c d : ℝ) (hx : x < z.re) :
    Complex.I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) =
      Complex.log (-((x : ℂ) + (d : ℂ) * Complex.I - z)) -
        Complex.log (-((x : ℂ) + (c : ℂ) * Complex.I - z)) := by
  have hh := log_line_integral (z - (x : ℂ)) (-Complex.I) c d (by
    intro t ht
    left
    simpa using sub_pos.mpr hx)
  rw [← intervalIntegral.integral_const_mul]
  have he : (fun y : ℝ => Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) =
      (fun y : ℝ => (z - (x : ℂ) + (y : ℂ) * -Complex.I)⁻¹ * -Complex.I) := by
    funext y
    have hz : z - (x : ℂ) + (y : ℂ) * -Complex.I =
        -((x : ℂ) + (y : ℂ) * Complex.I - z) := by ring
    rw [hz, inv_neg]
    ring
  rw [he]
  have hepoint : ∀ y : ℝ, z - (x : ℂ) + (y : ℂ) * -Complex.I =
      -((x : ℂ) + (y : ℂ) * Complex.I - z) := by intro y; ring
  simpa only [hepoint] using hh

theorem integral_kernel {z : ℂ} {a b c d : ℝ}
    (ha : a < z.re) (hb : z.re < b) (hc : c < z.im) (hd : z.im < d) :
    boundaryIntegral (fun w => (w - z)⁻¹) a b c d = 2 * Real.pi * Complex.I := by
  unfold boundaryIntegral
  rw [horizontal_kernel a b c (ne_of_lt hc), horizontal_kernel a b d (ne_of_gt hd),
    right_kernel b c d hb, left_kernel a c d ha,
    log_neg_of_im_pos (by simpa using sub_pos.mpr hd),
    log_neg_of_im_neg (by simpa using sub_neg.mpr hc)]
  ring

end HardySupport.RectangleKernel
end
end
