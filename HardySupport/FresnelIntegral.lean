import Mathlib
import HardySupport.ComplexGaussianLimit

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.FresnelNormalization -/
section


/-! The principal square root on the negative imaginary ray fixes the
negative-phase Fresnel constant, including its phase. -/
noncomputable section
namespace HardySupport.FresnelNormalization
open Complex

def coefficient : ℂ := Complex.I / 2
def main : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I)

theorem root_negative_imaginary {u : ℝ} (hu : 0 < u) :
    ((u : ℂ) * (-Complex.I)) ^ (1 / 2 : ℂ) =
      (Real.sqrt u : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu0 (neg_ne_zero.mpr Complex.I_ne_zero)),
    Complex.log_ofReal_mul hu (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
  have he : ((Real.log u : ℂ) + -(Real.pi / 2 : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log u / 2 : ℝ) : ℂ) + -(Real.pi / 4 : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_exp]
  apply congrArg Complex.ofReal
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu]
  congr 1
  ring

theorem pi_div_coefficient : (Real.pi : ℂ) / coefficient = ((2 * Real.pi : ℝ) : ℂ) * (-Complex.I) := by
  unfold coefficient
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, Complex.inv_I]
  push_cast
  ring

theorem coefficient_ne_zero : coefficient ≠ 0 := by norm_num [coefficient]

theorem coefficient_re : coefficient.re = 0 := by norm_num [coefficient]

theorem coefficient_im : coefficient.im = 1 / 2 := by norm_num [coefficient]

theorem pi_div_coefficient_slit : (Real.pi : ℂ) / coefficient ∈ Complex.slitPlane := by
  rw [pi_div_coefficient]
  apply Complex.mem_slitPlane_iff.mpr
  right
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
    Complex.I_im, mul_neg, mul_one, zero_mul, add_zero]
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)

theorem root_coefficient_value : ((Real.pi : ℂ) / coefficient) ^ (1 / 2 : ℂ) = main := by
  rw [pi_div_coefficient]
  exact root_negative_imaginary (by positivity)

end HardySupport.FresnelNormalization
end
end

/-! ## HardySupport.FresnelIntegral -/
section



/-! The negative-phase Fresnel integral and quantitative truncation errors,
proved by removing damping from Mathlib's complex Gaussian formula. -/
noncomputable section
namespace HardySupport.FresnelIntegral
open ComplexGaussianTail ComplexGaussianLimit FresnelNormalization Complex Set Filter Topology
open MeasureTheory intervalIntegral

def wave (t : ℝ) : ℂ := gaussian coefficient t

theorem halfMain_continuousAt : ContinuousAt halfMain coefficient := by
  have hq : ContinuousAt (fun b : ℂ => (Real.pi : ℂ) / b) coefficient :=
    continuousAt_const.div continuousAt_id coefficient_ne_zero
  exact ((continuousAt_cpow_const pi_div_coefficient_slit).comp hq).div_const 2

theorem half_error {R : ℝ} (hR : 0 < R) :
    ‖(∫ t in 0..R, wave t) - main / 2‖ ≤ 2 / R := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let b : ℕ → ℂ := fun n => coefficient + (eps n : ℂ)
  have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto b atTop (𝓝 coefficient) := by
    have hh : Tendsto (fun n : ℕ => coefficient + (eps n : ℂ)) atTop (𝓝 (coefficient + (0 : ℂ))) :=
      tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp heps)
    simpa only [Complex.ofReal_zero, add_zero, b] using hh
  have hmain := halfMain_continuousAt.tendsto.comp hb
  have hint := damping_integral_tendsto (b := coefficient) (by norm_num [coefficient_re]) hR.le
  have hnorm : Tendsto (fun n : ℕ => ‖(∫ t in 0..R, gaussian (b n) t) - halfMain (b n)‖)
      atTop (𝓝 ‖(∫ t in 0..R, wave t) - main / 2‖) := by
    have hh := (hint.sub hmain).norm
    simpa only [b, eps, wave, halfMain, root_coefficient_value, Function.comp_apply] using hh
  apply le_of_tendsto_of_tendsto hnorm tendsto_const_nhds
  apply Eventually.of_forall
  intro n
  have hre : 0 < (b n).re := by
    simp only [b, Complex.add_re, coefficient_re, Complex.ofReal_re, zero_add, eps]
    positivity
  have hi : (b n).im = 1 / 2 := by simp only [b, Complex.add_im, coefficient_im, Complex.ofReal_im, add_zero]
  have hn : (1 / 2 : ℝ) ≤ ‖b n‖ := by
    have hh := Complex.abs_im_le_norm (b n)
    rw [hi, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
    exact hh
  calc
    _ ≤ 1 / (‖b n‖ * R) := half_error_bound hre hR
    _ ≤ 1 / ((1 / 2) * R) := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right hn hR.le)
    _ = _ := by ring

theorem even_wave (t : ℝ) : wave (-t) = wave t := by simp [wave, gaussian]

theorem negative_half {L : ℝ} : (∫ t in L..0, wave t) = ∫ t in 0..(-L), wave t := by
  have hh := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := -L) wave 0
  simpa only [zero_sub, even_wave, sub_zero, neg_neg] using hh.symm

theorem two_sided_error {L R : ℝ} (hL : L < 0) (hR : 0 < R) :
    ‖(∫ t in L..R, wave t) - main‖ ≤ 2 / (-L) + 2 / R := by
  have hc : Continuous wave := continuous_gaussian coefficient
  have hh := integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable L 0) (hc.intervalIntegrable 0 R)
  rw [← hh, negative_half]
  have he : (∫ t in 0..(-L), wave t) + (∫ t in 0..R, wave t) - main =
      ((∫ t in 0..(-L), wave t) - main / 2) + ((∫ t in 0..R, wave t) - main / 2) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (half_error (neg_pos.mpr hL)) (half_error hR))

theorem symmetric_error {R : ℝ} (hR : 0 < R) :
    ‖(∫ t in -R..R, wave t) - main‖ ≤ 4 / R := by
  have hh := two_sided_error (neg_neg_of_pos hR) hR
  simpa only [neg_neg, show 2 / R + 2 / R = 4 / R by ring] using hh

theorem symmetric_tendsto :
    Tendsto (fun R : ℝ => ∫ t in -R..R, wave t) atTop (𝓝 main) := by
  have hd : Tendsto (fun R : ℝ => (∫ t in -R..R, wave t) - main) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact symmetric_error hR
    · exact tendsto_const_nhds.div_atTop tendsto_id
  simpa only [sub_add_cancel, zero_add] using hd.add_const main

end HardySupport.FresnelIntegral
end
end
