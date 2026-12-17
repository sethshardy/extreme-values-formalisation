import HardySupport.StationaryCurvature
import HardySupport.PositiveNonstationaryPhase
import HardySupport.WeightedPrimitiveBound

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.StationaryFarPhase -/
section



/-! The negative logarithmic phase when its stationary point is outside a fixed multiplicative neighbourhood. -/
noncomputable section
namespace HardySupport.StationaryFarPhase
open OscillatoryIntegral StationaryAmplitude Set MeasureTheory

theorem phase_gap {a b K t : ℝ} (hK : 0 < K) (ha : 0 < a) (ht : t ∈ Icc a b)
    (hfar : Real.exp 1 * K ≤ a ∨ Real.exp 1 * b ≤ K) :
    1 ≤ |logPhaseD1 K t| := by
  have ht0 : 0 < t := ha.trans_le ht.1
  unfold logPhaseD1
  rw [abs_neg]
  rcases hfar with hlo | hhi
  · have hrat : Real.exp 1 ≤ t / K := (le_div_iff₀ hK).mpr (hlo.trans ht.1)
    have hlog := Real.log_le_log (Real.exp_pos 1) hrat
    rw [Real.log_exp] at hlog
    exact hlog.trans (le_abs_self _)
  · have hrat : t / K ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply (div_le_div_iff₀ hK (Real.exp_pos 1)).mpr
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (Real.exp_pos 1).le]
    have hlog := Real.log_le_log (div_pos ht0 hK) hrat
    rw [Real.log_exp] at hlog
    exact (show (1 : ℝ) ≤ -Real.log (t / K) by linarith).trans (neg_le_abs _)

theorem integral_bound {a b K D α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ 20 * a) (hK : 0 < K) (hD : 1 ≤ D) (hD8 : D ≤ 8)
    (hα : -1 ≤ α) (hαabs : |α| ≤ 2) (hlog : 1 ≤ Real.log (a / D))
    (hfar : Real.exp 1 * K ≤ a ∨ Real.exp 1 * b ≤ K) (m : ℕ) :
    ‖∫ t in a..b, (amplitude m D α t : ℂ) * wave (logPhase K) t‖ ≤
      (160 * (62 + 20 * (m : ℝ))) * b ^ α * (Real.log b) ^ m := by
  let M := 160 * b ^ α * (Real.log b) ^ m
  let N := (2 + (m : ℝ)) * M
  have hD0 : 0 < D := by linarith
  have hb : 0 < b := ha.trans_le hab
  have hlogb : 0 ≤ Real.log b := by
    have hh := log_div_mono ha hab hD0
    have hd : b / D ≤ b := div_le_self hb.le hD
    have hi := Real.log_le_log (div_pos hb hD0) hd
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have ht : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  have hl : ∀ t ∈ Icc a b, 1 ≤ Real.log (t / D) :=
    fun t ht => hlog.trans (log_div_mono ha ht.1 hD0)
  have hG : ∀ t ∈ Icc a b, |amplitude m D α t| ≤ M := by
    intro t ht'
    exact amplitude_bound hD hD8 (ht t ht') ht'.2 (by linarith [ht'.1]) hα (hl t ht') m
  have hc : ContinuousOn logPhaseD2 (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht' => (ht t ht').ne')
  have hh := bounded_variation_first_derivative ha hab hba hM hN
    (logPhase K) (logPhaseD1 K) logPhaseD2 (amplitude m D α) (amplitudeD1 m D α)
    (fun t ht' => hasDerivAt_logPhase hK (ht t ht'))
    (fun t ht' => hasDerivAt_logPhaseD1 hK (ht t ht'))
    (fun t ht' => hasDerivAt_amplitude hD0 (ht t ht') m α)
    hc (amplitudeD1_continuousOn hD0 ha m α)
    (fun t ht' => phase_gap hK ha ht' hfar)
    (fun t ht' => by
      simp only [logPhaseD2, abs_div, abs_neg, abs_one, abs_of_pos (ht t ht')]
      exact one_div_le_one_div_of_le ha ht'.1)
    hG (fun t ht' => derivative_bound (ht t ht') ha ht'.1 hαabs hM (hl t ht') m (hG t ht'))
  convert hh using 1 <;> dsimp [M, N] <;> ring

end HardySupport.StationaryFarPhase
end
end

/-! ## HardySupport.StationaryFirstDerivative -/
section



/-! A first-derivative bound retaining one inverse power of the phase gap. -/
noncomputable section
namespace HardySupport.StationaryFirstDerivative
open OscillatoryIntegral StationaryAmplitude Set MeasureTheory

theorem prefix_bound {a b K ell x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 0 < K) (hell : 0 < ell)
    (hgap : ∀ t ∈ Icc a b, ell ≤ |logPhaseD1 K t|) (hx : x ∈ Icc a b) :
    ‖∫ t in a..x, wave (logPhase K) t‖ ≤ 4 / ell := by
  let H := fun t => 1 / logPhaseD1 K t
  let H' := fun t => -logPhaseD2 t / (logPhaseD1 K t) ^ 2
  have ht : ∀ t ∈ Icc a x, 0 < t := fun t ht => ha.trans_le ht.1
  have hmem : ∀ t ∈ Icc a x, t ∈ Icc a b := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
  have hn : ∀ t ∈ Icc a x, logPhaseD1 K t ≠ 0 := by
    intro t ht' he
    have hh := hgap t (hmem t ht')
    rw [he, abs_zero] at hh
    linarith
  have hD : ∀ t ∈ Icc a x, HasDerivAt H (H' t) t := by
    intro t ht'
    have hh := (hasDerivAt_const t (1 : ℝ)).div
      (hasDerivAt_logPhaseD1 hK (ht t ht')) (hn t ht')
    simpa only [zero_mul, one_mul, zero_sub] using hh
  have hcF : ContinuousOn (logPhaseD1 K) (Icc a x) :=
    fun t ht' => (hasDerivAt_logPhaseD1 hK (ht t ht')).continuousAt.continuousWithinAt
  have hcD2 : ContinuousOn logPhaseD2 (Icc a x) :=
    continuousOn_const.div continuousOn_id (fun t ht' => (ht t ht').ne')
  have hcH' : ContinuousOn H' (Icc a x) :=
    hcD2.neg.div (hcF.pow 2) (fun t ht' => pow_ne_zero 2 (hn t ht'))
  have hb : ∀ t ∈ Icc a x, |H t| ≤ 1 / ell := by
    intro t ht'
    simp only [H, abs_div, abs_one]
    exact one_div_le_one_div_of_le hell (hgap t (hmem t ht'))
  have hs : ∀ t ∈ Icc a x, 0 ≤ H' t := by
    intro t ht'
    have ht0 := ht t ht'
    have he : -logPhaseD2 t = 1 / t := by unfold logPhaseD2; ring
    change 0 ≤ (-logPhaseD2 t) / (logPhaseD1 K t) ^ 2
    rw [he]
    exact div_nonneg (one_div_pos.mpr ht0).le (sq_nonneg _)
  have hh := first_derivative_test hx.1 (by positivity : 0 ≤ 1 / ell)
    (logPhase K) (logPhaseD1 K) H H'
    (fun t ht' => hasDerivAt_logPhase hK (ht t ht')) hD hcF hcH' hb (Or.inl hs)
  have he : (∫ t in a..x, ((H t * logPhaseD1 K t : ℝ) : ℂ) * wave (logPhase K) t) =
      ∫ t in a..x, wave (logPhase K) t := by
    apply intervalIntegral.integral_congr
    intro t ht'
    have ht'' : t ∈ Icc a x := by simpa [uIcc_of_le hx.1] using ht'
    simp [H, hn t ht'']
  rw [he] at hh
  simpa only [mul_one_div] using hh

theorem weighted_bound {a b K D α ell : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ 20 * a) (hK : 0 < K) (hD : 1 ≤ D) (hD8 : D ≤ 8)
    (hα : -1 ≤ α) (hαabs : |α| ≤ 2) (hlog : 1 ≤ Real.log (a / D))
    (hell : 0 < ell) (hgap : ∀ t ∈ Icc a b, ell ≤ |logPhaseD1 K t|) (m : ℕ) :
    ‖∫ t in a..b, (amplitude m D α t : ℂ) * wave (logPhase K) t‖ ≤
      ((640 * (41 + 20 * (m : ℝ))) / ell) * b ^ α * (Real.log b) ^ m := by
  let M := 160 * b ^ α * (Real.log b) ^ m
  let N := (2 + (m : ℝ)) * M
  have hD0 : 0 < D := by linarith
  have hb : 0 < b := ha.trans_le hab
  have hlogb : 0 ≤ Real.log b := by
    have hh := log_div_mono ha hab hD0
    have hi := Real.log_le_log (div_pos hb hD0) (div_le_self hb.le hD)
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have ht : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  have hl : ∀ t ∈ Icc a b, 1 ≤ Real.log (t / D) :=
    fun t ht' => hlog.trans (log_div_mono ha ht'.1 hD0)
  have hG : ∀ t ∈ Icc a b, |amplitude m D α t| ≤ M := by
    intro t ht'
    exact amplitude_bound hD hD8 (ht t ht') ht'.2 (by linarith [ht'.1]) hα (hl t ht') m
  have hf : ContinuousOn (wave (logPhase K)) (Icc a b) := by
    apply continuousOn_wave
    intro t ht'
    exact (hasDerivAt_logPhase hK (ht t ht')).continuousAt.continuousWithinAt
  have hh := WeightedPrimitiveBound.weighted_integral_bound ha hab hba hM hN
    (by positivity : 0 ≤ 4 / ell) (wave (logPhase K))
    (amplitude m D α) (amplitudeD1 m D α) hf
    (fun t ht' => hasDerivAt_amplitude hD0 (ht t ht') m α)
    (amplitudeD1_continuousOn hD0 ha m α) hG
    (fun t ht' => derivative_bound (ht t ht') ha ht'.1 hαabs hM (hl t ht') m (hG t ht'))
    (fun x hx => prefix_bound ha hab hK hell hgap hx)
  convert hh using 1 <;> dsimp [M, N] <;> ring

theorem below_gap {a b K t : ℝ} (ha : 0 < a) (hK : 0 < K) (ht : t ∈ Icc a b) :
    (a - K) / a ≤ |logPhaseD1 K t| := by
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos ha hK)
  have he : 1 - (a / K)⁻¹ = (a - K) / a := by field_simp <;> ring
  rw [he] at hl
  have hm := log_div_mono ha ht.1 hK
  simpa only [logPhaseD1, abs_neg] using (hl.trans hm).trans (le_abs_self _)

theorem above_gap {a b K t : ℝ} (ha : 0 < a) (hK : 0 < K) (ht : t ∈ Icc a b) :
    (K - b) / K ≤ |logPhaseD1 K t| := by
  have ht0 := ha.trans_le ht.1
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hK ht0)
  have he : 1 - (K / t)⁻¹ = (K - t) / K := by field_simp <;> ring
  rw [he] at hl
  have hm : (K - b) / K ≤ (K - t) / K := div_le_div_of_nonneg_right (by linarith [ht.2]) hK.le
  have hlog : Real.log (K / t) = -Real.log (t / K) := by
    rw [Real.log_div hK.ne' ht0.ne', Real.log_div ht0.ne' hK.ne']
    ring
  rw [hlog] at hl
  simpa only [logPhaseD1, abs_neg] using (hm.trans hl).trans (neg_le_abs _)

end HardySupport.StationaryFirstDerivative
end
end
