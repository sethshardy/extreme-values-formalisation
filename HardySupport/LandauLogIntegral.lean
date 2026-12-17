import HardySupport.PerronMidpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The oscillatory logarithm on the Landau left edge. Both the length
and reciprocal-frequency bounds are proved and combined as a minimum. -/
noncomputable section
namespace HardySupport.LandauLogIntegral
open Set MeasureTheory OscillatoryIntegral

def amplitude (k u : ℝ) : ℝ := Real.log u - Real.log k
def constant (k : ℝ) : ℝ := 3 + 2 * |Real.log k|
def integral (ω k T : ℝ) : ℂ :=
  ∫ u in (4 : ℝ)..T, (amplitude k u : ℂ) * wave (fun v => ω * v) u

theorem constant_pos (k : ℝ) : 0 < constant k := by unfold constant; positivity

theorem log_height {T : ℝ} (hT : 4 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 < T := (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans_le hT
  have hh := Real.log_le_log (Real.exp_pos 1) he.le
  rwa [Real.log_exp] at hh

theorem amplitude_bound (k : ℝ) {T u : ℝ} (_hT : 4 ≤ T) (hu : u ∈ Icc (4 : ℝ) T) :
    |amplitude k u| ≤ Real.log T + |Real.log k| := by
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hu.1])
  have hl := Real.log_le_log (by linarith [hu.1] : 0 < u) hu.2
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hl0]; linarith)

theorem integrable (ω k : ℝ) {T : ℝ} (hT : 4 ≤ T) :
    IntervalIntegrable (fun u => (amplitude k u : ℂ) * wave (fun v => ω * v) u) volume 4 T := by
  apply ContinuousOn.intervalIntegrable_of_Icc hT
  apply ContinuousOn.mul
  · intro u hu
    have hh : ContinuousAt (amplitude k) u :=
      (Real.continuousAt_log (by linarith [hu.1] : u ≠ 0)).sub continuousAt_const
    exact (Complex.continuous_ofReal.continuousAt.comp hh).continuousWithinAt
  · exact continuousOn_wave (continuousOn_const.mul continuousOn_id)

theorem length_bound (ω k : ℝ) {T : ℝ} (hT : 4 ≤ T) :
    ‖integral ω k T‖ ≤ constant k * Real.log T * T := by
  have hl := log_height hT
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => (amplitude k u : ℂ) * wave (fun v => ω * v) u) (a := 4) (b := T)
    (C := Real.log T + |Real.log k|) (fun u hu => by
      rw [uIoc_of_le hT] at hu
      simpa only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs] using
        amplitude_bound k hT ⟨hu.1.le, hu.2⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hT)] at hh
  have ha : Real.log T + |Real.log k| ≤ constant k * Real.log T := by
    unfold constant
    nlinarith [abs_nonneg (Real.log k)]
  have hm := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ T)
  change ‖integral ω k T‖ ≤ _ at hh
  nlinarith [abs_nonneg (Real.log k)]

theorem frequency_bound {ω T : ℝ} (hω : 0 < ω) (hT : 4 ≤ T) (k : ℝ) :
    ‖integral ω k T‖ ≤ constant k * Real.log T / ω := by
  let H : ℝ → ℝ := fun u => amplitude k u / ω
  let H' : ℝ → ℝ := fun u => (1 / u) / ω
  have hH : ∀ u ∈ Icc (4 : ℝ) T, HasDerivAt H (H' u) u := by
    intro u hu
    simpa only [H, H', one_div, amplitude] using
      ((Real.hasDerivAt_log (by linarith [hu.1] : u ≠ 0)).sub_const (Real.log k)).div_const ω
  have hc : ContinuousOn H' (Icc (4 : ℝ) T) := by
    apply ContinuousOn.div_const
    exact continuousOn_const.div continuousOn_id (fun u hu => by linarith [hu.1])
  have hb := norm_integral_le_boundary_variation hT (fun u => ω * u) (fun _ => ω) H H'
    (fun u _ => by simpa using (hasDerivAt_id u).const_mul ω) hH continuousOn_const hc
  have he : ‖integral ω k T‖ ≤ |H T| + |H 4| + ∫ u in (4 : ℝ)..T, |H' u| := by
    simpa only [integral, H, div_mul_cancel₀ _ hω.ne'] using hb
  have hHT : |H T| ≤ (Real.log T + |Real.log k|) / ω := by
    dsimp [H]
    rw [abs_div, abs_of_pos hω]
    exact div_le_div_of_nonneg_right (amplitude_bound k hT ⟨hT, le_rfl⟩) hω.le
  have hH4 : |H 4| ≤ (Real.log T + |Real.log k|) / ω := by
    dsimp [H]
    rw [abs_div, abs_of_pos hω]
    exact div_le_div_of_nonneg_right (amplitude_bound k hT ⟨le_rfl, hT⟩) hω.le
  have hInt : (∫ u in (4 : ℝ)..T, |H' u|) ≤ Real.log T / ω := by
    have hi : (∫ u in (4 : ℝ)..T, |H' u|) = (∫ u in (4 : ℝ)..T, 1 / u) / ω := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hT] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      exact abs_of_nonneg (div_nonneg (div_nonneg zero_le_one hu0.le) hω.le)
    rw [hi, integral_one_div_of_pos (by norm_num) (by linarith)]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity : 0 < T / 4) (by linarith : T / 4 ≤ T)) hω.le
  have hsum := he.trans (add_le_add (add_le_add hHT hH4) hInt)
  have hcoeff : 3 * Real.log T + 2 * |Real.log k| ≤ constant k * Real.log T := by
    unfold constant
    nlinarith [log_height hT, abs_nonneg (Real.log k)]
  exact hsum.trans ((div_le_div_of_nonneg_right hcoeff hω.le).trans_eq' (by ring))

theorem bound {ω T : ℝ} (hω : 0 < ω) (hT : 4 ≤ T) (k : ℝ) :
    ‖integral ω k T‖ ≤ constant k * Real.log T * min T (1 / ω) := by
  by_cases h : T ≤ 1 / ω
  · rw [min_eq_left h]
    exact length_bound ω k hT
  · rw [min_eq_right (le_of_not_ge h)]
    exact (frequency_bound hω hT k).trans_eq (by ring)

end HardySupport.LandauLogIntegral
