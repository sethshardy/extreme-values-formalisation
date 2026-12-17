import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.LogSeparation -/
section


/-! Elementary logarithmic gaps in the Landau contour kernel. -/
noncomputable section
namespace HardySupport.LogSeparation

theorem log_sub_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  calc
    _ = 1 - (y / x)⁻¹ := by field_simp
    _ ≤ Real.log (y / x) := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    _ = _ := Real.log_div hy.ne' hx.ne'

theorem abs_log_sub_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x - y| / max x y ≤ |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy))]
    simpa only [neg_sub] using log_sub_lower hx hy
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx))]
    exact log_sub_lower hy hx

theorem abs_log_sub_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < |Real.log x - Real.log y| := by
  apply abs_pos.mpr
  exact sub_ne_zero.mpr (fun h => hne (Real.log_injOn_pos hx hy h))

theorem inv_abs_log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    2 / |Real.log x - Real.log y| ≤ 2 * max x y / |x - y| := by
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hm : 0 < max x y := hx.trans_le (le_max_left _ _)
  have hh := one_div_le_one_div_of_le (div_pos hd hm) (abs_log_sub_lower hx hy)
  have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  simpa only [one_div_div, ← div_eq_mul_one_div, mul_div_assoc] using hh'

theorem far_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfar : y ≤ x / 2 ∨ 2 * x ≤ y) :
    Real.log 2 ≤ |Real.log x - Real.log y| := by
  rcases hfar with hlo | hhi
  · have hh := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hy)
      (show 2 * y ≤ x by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy.ne'] at hh
    exact (show Real.log 2 ≤ Real.log x - Real.log y by linarith).trans (le_abs_self _)
  · have hh := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hx) hhi
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne'] at hh
    exact (show Real.log 2 ≤ -(Real.log x - Real.log y) by linarith).trans (neg_le_abs _)

theorem far_inv_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfar : y ≤ x / 2 ∨ 2 * x ≤ y) :
    2 / |Real.log x - Real.log y| ≤ 2 / Real.log 2 :=
  div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num)) (far_log_gap hx hy hfar)

end HardySupport.LogSeparation
end
end

/-! ## HardySupport.LogarithmicHeight -/
section


/-! Average logarithmic distances select one nonsingular height with
weighted logarithmic cost proportional to the total weight. -/
noncomputable section
namespace HardySupport.LogarithmicHeight
open Set MeasureTheory

def cost (u : ℝ) : ℝ := |Real.log u|
def constant : ℝ := 1 + ∫ u in (-2 : ℝ)..2, cost u

theorem cost_nonneg (u : ℝ) : 0 ≤ cost u := abs_nonneg _

theorem cost_integrable (a b : ℝ) : IntervalIntegrable cost volume a b :=
  (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).abs

theorem constant_pos : 0 < constant := by
  have hh : 0 ≤ ∫ u in (-2 : ℝ)..2, cost u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => cost_nonneg _)
  unfold constant
  linarith

theorem shifted_integrable (a b γ : ℝ) :
    IntervalIntegrable (fun t => cost (t - γ)) volume a b := by
  simpa only [sub_add_cancel] using (cost_integrable (a - γ) (b - γ)).comp_sub_right γ

theorem shifted_integral_bound {T γ : ℝ} (hγ : |γ - T| ≤ 1) :
    (∫ t in (T - 1 / 2)..(T + 1 / 2), cost (t - γ)) ≤ constant := by
  rw [intervalIntegral.integral_comp_sub_right]
  have hd := abs_le.mp hγ
  have hh := intervalIntegral.integral_mono_interval
    (by linarith : (-2 : ℝ) ≤ T - 1 / 2 - γ)
    (by linarith : T - 1 / 2 - γ ≤ T + 1 / 2 - γ)
    (by linarith : T + 1 / 2 - γ ≤ 2)
    (Filter.Eventually.of_forall (fun _ => cost_nonneg _)) (cost_integrable (-2) 2)
  unfold constant
  linarith

theorem exists_weighted_height {α : Type*} (S : Finset α) (γ w : α → ℝ) (T : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hγ : ∀ i ∈ S, |γ i - T| ≤ 1) :
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ i ∈ S, t ≠ γ i) ∧
      (∑ i ∈ S, w i * cost (t - γ i)) ≤ constant * ∑ i ∈ S, w i := by
  classical
  let f : ℝ → ℝ := fun t => ∑ i ∈ S, w i * cost (t - γ i)
  have hi : IntervalIntegrable f volume (T - 1 / 2) (T + 1 / 2) := by
    have hh := IntervalIntegrable.sum S (f := fun i t => w i * cost (t - γ i)) (fun i (_ : i ∈ S) =>
      (shifted_integrable (T - 1 / 2) (T + 1 / 2) (γ i)).const_mul (w i))
    have he : (∑ i ∈ S, fun t => w i * cost (t - γ i)) = f := by
      ext t
      simp only [Finset.sum_apply, f]
    rwa [he] at hh
  have hb : (∫ t in (T - 1 / 2)..(T + 1 / 2), f t) ≤ constant * ∑ i ∈ S, w i := by
    rw [show f = (fun t => ∑ i ∈ S, w i * cost (t - γ i)) from rfl,
      intervalIntegral.integral_finset_sum (fun i _ => (shifted_integrable _ _ _).const_mul _),
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (shifted_integral_bound (hγ i hi)) (hw i hi)).trans_eq (mul_comm _ _)
  let U := Ioo (T - 1 / 2) (T + 1 / 2)
  have hvol : volume U = 1 := by
    dsimp [U]
    rw [Real.volume_Ioo, show T + 1 / 2 - (T - 1 / 2) = 1 by ring]
    norm_num
  have his : IntegrableOn f U volume := by
    exact hi.1.mono_set Ioo_subset_Ioc_self
  have havg : (⨍ t in U, f t) ≤ constant * ∑ i ∈ S, w i := by
    rw [setAverage_eq, measureReal_def, hvol, ENNReal.toReal_one, inv_one, one_smul]
    have he : (∫ t in U, f t) = ∫ t in (T - 1 / 2)..(T + 1 / 2), f t := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    rwa [he]
  have hpos := measure_le_setAverage_pos (μ := volume) (s := U) (f := f) (by rw [hvol]; exact one_ne_zero)
    (by rw [hvol]; exact ENNReal.one_ne_top) his
  have hnull : volume (S.image γ : Set ℝ) = 0 := (S.image γ).finite_toSet.countable.measure_zero volume
  rw [← measure_diff_null hnull] at hpos
  obtain ⟨t, ⟨ht, hcost⟩, hnot⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨t, ht, ?_, hcost.trans havg⟩
  intro i hi he
  exact hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, he.symm⟩))

end HardySupport.LogarithmicHeight
end
end
