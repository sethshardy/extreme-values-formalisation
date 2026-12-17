import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.DyadicDistance -/
section




/-! Dyadic blocks for real distances at least one half. -/
noncomputable section

namespace HardySupport.DyadicDistance

def index (d : ℝ) : ℕ := Nat.floor (Real.logb 2 (2 * d))

theorem bounds {d : ℝ} (hd : (1 / 2 : ℝ) ≤ d) :
    (2 : ℝ) ^ index d ≤ 2 * d ∧ 2 * d < (2 : ℝ) ^ (index d + 1) := by
  have hd0 : 0 < 2 * d := by linarith
  have hl : 0 ≤ Real.logb 2 (2 * d) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  constructor
  · have hh := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hd0).1
      (Nat.floor_le hl)
    simpa only [Real.rpow_natCast] using hh
  · have hh := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hd0).1
      (Nat.lt_floor_add_one (Real.logb 2 (2 * d)))
    have hcast : 2 * d < (2 : ℝ) ^ ((index d + 1 : ℕ) : ℝ) := by
      simpa only [index, Nat.cast_add, Nat.cast_one] using hh
    simpa only [Real.rpow_natCast] using hcast

theorem mono {d e : ℝ} (hd : (1 / 2 : ℝ) ≤ d) (hde : d ≤ e) : index d ≤ index e := by
  apply Nat.floor_mono
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by linarith : 0 < 2 * d) (by linarith : 0 < 2 * e)).2 (by linarith)

theorem index_cast_le {d : ℝ} (hd : (1 / 2 : ℝ) ≤ d) :
    (index d : ℝ) ≤ Real.logb 2 (2 * d) :=
  Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))

end HardySupport.DyadicDistance
end
end

/-! ## HardySupport.LandauTangent -/
section


/-! The elementary hyperbolic tangent error on the Landau left line.
Its sign cancels the negative-imaginary-ray Gamma logarithm. -/
noncomputable section
namespace HardySupport.LandauTangent

theorem one_sub_tanh_bound {u : ℝ} (hu : 0 < u) :
    0 ≤ 1 - Real.tanh u ∧ 1 - Real.tanh u ≤ 1 / u := by
  have hd : 0 < Real.exp u + Real.exp (-u) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have he : 1 - Real.tanh u = 2 * Real.exp (-u) / (Real.exp u + Real.exp (-u)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
    ring
  rw [he]
  refine ⟨by positivity, ?_⟩
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * u)) (Real.exp_pos (-u)).le
  rw [← Real.exp_add, show 2 * u + -u = u by ring] at hh
  apply (div_le_div_iff₀ hd hu).mpr
  nlinarith [Real.exp_pos (-u)]

theorem scaled_tangent_bound {t : ℝ} (ht : 0 < t) :
    ‖(Real.pi / 2 : ℂ) *
      (Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * Complex.I) / 2) + Complex.I)‖ ≤ 1 / t := by
  let u : ℝ := Real.pi * t / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have he : (Real.pi : ℂ) * (2 - (t : ℂ) * Complex.I) / 2 =
      ((-u : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) := by dsimp [u]; push_cast; ring
  rw [he, Complex.tan_add_pi, Complex.tan_mul_I, ← Complex.ofReal_tanh, Real.tanh_neg]
  have hf : -((Real.tanh u : ℝ) : ℂ) * Complex.I + Complex.I =
      ((1 - Real.tanh u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.ofReal_neg, hf, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (one_sub_tanh_bound hu).1]
  have hp : ‖(Real.pi / 2 : ℂ)‖ = Real.pi / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [hp]
  have hh := mul_le_mul_of_nonneg_left (one_sub_tanh_bound hu).2 (show 0 ≤ Real.pi / 2 by positivity)
  exact hh.trans_eq (by dsimp [u]; field_simp)

end HardySupport.LandauTangent
end
end
