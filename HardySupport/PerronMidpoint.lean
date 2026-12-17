import HardySupport.MonotoneFirstDerivative
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.ExponentialKernel -/
section


/-!
# The exact exponential kernel in the right side of Landau--Gonek's contour

The zero-frequency term gives the length of the interval. Every other term
has the minimum of the trivial length bound and the reciprocal-frequency bound.
These are elementary integral facts, not an assumed zero-sum formula.
-/
noncomputable section
open MeasureTheory
namespace HardySupport.ExponentialKernel
open OscillatoryIntegral

def kernel (u a b : ℝ) : ℂ := ∫ t in a..b, wave (fun y => u * y) t

theorem intervalIntegrable_wave (u a b : ℝ) :
    IntervalIntegrable (wave (fun y => u * y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_wave (continuousOn_const.mul continuousOn_id)

theorem kernel_zero (a b : ℝ) : kernel 0 a b = (b - a : ℝ) := by
  simp [kernel, wave]

theorem frequency_mul_kernel (u a b : ℝ) :
    (u : ℂ) * kernel u a b =
      -Complex.I * wave (fun y => u * y) b - (-Complex.I * wave (fun y => u * y) a) := by
  rw [kernel, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    apply hasDerivAt_wavePrimitive
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul u
  · exact (intervalIntegrable_wave u a b).const_mul _

theorem norm_kernel_le_length {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ‖kernel u a b‖ ≤ b - a := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := wave (fun y => u * y)) (a := a) (b := b) (C := (1 : ℝ))
    (fun t ht => (norm_wave _ _).le)
  simpa only [kernel, abs_of_nonneg (sub_nonneg.mpr hab), one_mul] using hh

theorem norm_kernel_le_inv {u : ℝ} (hu : u ≠ 0) (a b : ℝ) :
    ‖kernel u a b‖ ≤ 2 / |u| := by
  have hh : ‖(u : ℂ) * kernel u a b‖ ≤ 2 := by
    rw [frequency_mul_kernel]
    calc
      _ ≤ ‖-Complex.I * wave (fun y => u * y) b‖ +
          ‖-Complex.I * wave (fun y => u * y) a‖ := norm_sub_le _ _
      _ = 2 := by simp only [norm_mul, norm_neg, Complex.norm_I, norm_wave]; norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  exact (le_div_iff₀ (abs_pos.mpr hu)).2 (by nlinarith)

theorem norm_kernel_le_min {a b u : ℝ} (hab : a ≤ b) (hu : u ≠ 0) :
    ‖kernel u a b‖ ≤ min (b - a) (2 / |u|) :=
  le_min (norm_kernel_le_length hab u) (norm_kernel_le_inv hu a b)

end HardySupport.ExponentialKernel
end
end

/-! ## HardySupport.PerronMidpoint -/
section


/-! A uniform logarithmic gap at half-integer Perron cutoffs. -/
noncomputable section
namespace HardySupport.PerronMidpoint

theorem log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 1 / 2 ≤ |x - y|) :
    1 / (2 * x + 1) ≤ |Real.log (x / y)| := by
  have hden : 0 < 2 * x + 1 := by linarith
  by_cases hle : y ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
    rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hle))]
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div] at hh
    have hr : 1 / (2 * x + 1) ≤ (x - y) / x := by
      apply (div_le_div_iff₀ hden hx).mpr
      nlinarith [mul_nonneg hx.le (show 0 ≤ 2 * (x - y) - 1 by linarith)]
    linarith [show (x - y) / x = 1 - y / x by field_simp <;> ring]
  · have hlt : x < y := lt_of_not_ge hle
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
    have he : |Real.log (x / y)| = Real.log (y / x) := by
      rw [abs_of_neg (Real.log_neg (div_pos hx hy) ((div_lt_one hy).mpr hlt)),
        Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']
      ring
    rw [he]
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [inv_div] at hh
    have hr : 1 / (2 * x + 1) ≤ (y - x) / y := by
      apply (div_le_div_iff₀ hden hy).mpr
      nlinarith [mul_nonneg hx.le (show 0 ≤ 2 * (y - x) - 1 by linarith)]
    linarith [show (y - x) / y = 1 - x / y by field_simp <;> ring]

theorem half_integer_distance (N n : ℕ) : (1 / 2 : ℝ) ≤ |((N : ℝ) + 1 / 2) - (n : ℝ)| := by
  by_cases h : n ≤ N
  · have hn : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ (N : ℝ) + 1 / 2 - n)]
    linarith
  · have hn : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ n by omega)
    rw [abs_of_neg (by linarith : (N : ℝ) + 1 / 2 - n < 0)]
    linarith

theorem half_integer_log_gap (N : ℕ) {n : ℕ} (hn : 0 < n) :
    1 / (2 * ((N : ℝ) + 1 / 2) + 1) ≤ |Real.log (((N : ℝ) + 1 / 2) / (n : ℝ))| :=
  log_gap (by positivity) (by exact_mod_cast hn) (half_integer_distance N n)

end HardySupport.PerronMidpoint
end
end
