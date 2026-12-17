import Mathlib

/-! The normalising constant and unit shift in the pinned factorial Stirling limit. -/
noncomputable section
namespace HardySupport.StirlingNatural
open Filter Topology

def logRemainder (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log (Real.sqrt (2 * Real.pi)) -
    (((n : ℝ) + 1 / 2) * Real.log n - n)

def shiftCorrection (x : ℝ) : ℝ := 1 - (x + 1 / 2) * Real.log (1 + 1 / x)

theorem logRemainder_eq {n : ℕ} (hn : n ≠ 0) :
    logRemainder n = Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [logRemainder, Stirling.log_stirlingSeq_formula,
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi), Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero hn0.ne', Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_div hn0.ne' (Real.exp_ne_zero 1), Real.log_exp]
  ring

theorem logRemainder_tendsto :
    Tendsto (fun n : ℕ => logRemainder (n + 1)) atTop (𝓝 0) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have hl := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp hs
  have he : (fun n : ℕ => logRemainder (n + 1)) =
      fun n : ℕ => Real.log (Stirling.stirlingSeq (n + 1)) - Real.log (Real.sqrt Real.pi) := by
    funext n
    exact logRemainder_eq (Nat.succ_ne_zero n)
  rw [he]
  simpa only [sub_self] using hl.sub_const (Real.log (Real.sqrt Real.pi))

theorem log_step {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) = Real.log x + Real.log (1 + 1 / x) := by
  rw [show x + 1 = x * (1 + 1 / x) by field_simp <;> ring,
    Real.log_mul hx.ne' (by positivity : 1 + 1 / x ≠ 0)]

theorem shiftCorrection_bound {x : ℝ} (hx : 1 ≤ x) : |shiftCorrection x| ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  have hp : 0 < 1 + 1 / x := by positivity
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  have hu := Real.log_le_sub_one_of_pos hp
  have hei : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by
    field_simp
    ring
  rw [hei] at hlo
  have hu' : Real.log (1 + 1 / x) ≤ 1 / x := by linarith
  have hc : 0 ≤ x + 1 / 2 := by linarith
  have hml := mul_le_mul_of_nonneg_left hlo hc
  have hmu := mul_le_mul_of_nonneg_left hu' hc
  have hel : 1 - (x + 1 / 2) * (1 / x) = -(1 / 2) / x := by field_simp; ring
  rw [neg_div] at hel
  have heu : 1 - (x + 1 / 2) * (1 / (x + 1)) = (1 / 2) / (x + 1) := by field_simp; ring
  have hb1 : (1 / 2 : ℝ) / x ≤ 1 / x := div_le_div_of_nonneg_right (by norm_num) hx0.le
  have hb2 : (1 / 2 : ℝ) / (x + 1) ≤ 1 / x :=
    (div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) hx1.le).trans
      (one_div_le_one_div_of_le hx0 (by linarith))
  unfold shiftCorrection
  apply abs_le.mpr
  constructor <;> linarith

theorem shiftCorrection_tendsto :
    Tendsto (fun n : ℕ => shiftCorrection ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => norm_nonneg _) (fun n => ?_)
  simpa only [Real.norm_eq_abs] using shiftCorrection_bound (show (1 : ℝ) ≤ (n : ℝ) + 1 by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem shifted_log_identity {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) - Real.log (Real.sqrt (2 * Real.pi)) -
        (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1)) =
      logRemainder n + shiftCorrection n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold logRemainder shiftCorrection
  rw [log_step hn0]
  ring

end HardySupport.StirlingNatural
