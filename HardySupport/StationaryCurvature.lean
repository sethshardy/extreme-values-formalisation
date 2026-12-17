import HardySupport.LogarithmicMorse
import HardySupport.WeightedPrimitiveBound
import HardySupport.SecondDerivativeTest

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.StationaryAmplitude -/
section


/-! Uniform power-log amplitude estimates for the classical stationary-phase lemma. -/
noncomputable section
namespace HardySupport.StationaryAmplitude
open OscillatoryIntegral Set

def amplitude (m : ℕ) (D α t : ℝ) : ℝ := powerAmplitude D α t * (Real.log (t / D)) ^ m
def amplitudeD1 (m : ℕ) (D α t : ℝ) : ℝ :=
  (powerAmplitude D α t / t) *
    (α * (Real.log (t / D)) ^ m + (m : ℝ) * (Real.log (t / D)) ^ (m - 1))

theorem hasDerivAt_amplitude {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (m : ℕ) (α : ℝ) :
    HasDerivAt (amplitude m D α) (amplitudeD1 m D α t) t := by
  have hh := (hasDerivAt_powerAmplitude hD ht α).mul ((hasDerivAt_log_div hD ht).pow m)
  convert hh using 1 <;> dsimp [amplitude, amplitudeD1, powerAmplitudeD1] <;> ring

theorem amplitudeD1_continuousOn {D a b : ℝ} (hD : 0 < D) (ha : 0 < a)
    (m : ℕ) (α : ℝ) : ContinuousOn (amplitudeD1 m D α) (Icc a b) := by
  have hp : ContinuousOn (powerAmplitude D α) (Icc a b) := by
    intro t ht
    exact (hasDerivAt_powerAmplitude hD (ha.trans_le ht.1) α).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun t => Real.log (t / D)) (Icc a b) := by
    intro t ht
    exact (hasDerivAt_log_div hD (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  exact (hp.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')).mul
    ((continuousOn_const.mul (hl.pow m)).add (continuousOn_const.mul (hl.pow (m - 1))))

theorem power_interval_bound {t B α : ℝ} (ht : 0 < t) (htB : t ≤ B)
    (hBt : B ≤ 20 * t) (hα : -1 ≤ α) : t ^ α ≤ 20 * B ^ α := by
  have hB : 0 < B := ht.trans_le htB
  by_cases hp : 0 ≤ α
  · have hh := Real.rpow_le_rpow ht.le htB hp
    nlinarith [Real.rpow_pos_of_pos hB α]
  · have hrat : 1 ≤ B / t := (one_le_div ht).mpr htB
    have hr : (B / t) ^ (-α) ≤ 20 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hrat (by linarith : -α ≤ 1)
      rw [Real.rpow_one] at hh
      exact hh.trans ((div_le_iff₀ ht).mpr hBt)
    have he : t ^ α = B ^ α * (B / t) ^ (-α) := by
      rw [Real.div_rpow hB.le ht.le, Real.rpow_neg hB.le, Real.rpow_neg ht.le]
      field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hB.le α)]

theorem power_scale_bound {D t α : ℝ} (hD : 1 ≤ D) (hD8 : D ≤ 8)
    (ht : 0 < t) (hα : -1 ≤ α) : powerAmplitude D α t ≤ 8 * t ^ α := by
  have hD0 : 0 < D := by linarith
  have hd := Real.rpow_le_rpow_of_exponent_le hD (by linarith : -α ≤ 1)
  rw [Real.rpow_one] at hd
  have he : powerAmplitude D α t = t ^ α * D ^ (-α) := by
    rw [powerAmplitude_eq_rpow hD0 ht, Real.div_rpow ht.le hD0.le, Real.rpow_neg hD0.le]
    rfl
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hd.trans hD8) (Real.rpow_nonneg ht.le α)).trans_eq (mul_comm _ _)

theorem amplitude_bound {D t B α : ℝ} (hD : 1 ≤ D) (hD8 : D ≤ 8)
    (ht : 0 < t) (htB : t ≤ B) (hBt : B ≤ 20 * t) (hα : -1 ≤ α)
    (hl : 1 ≤ Real.log (t / D)) (m : ℕ) :
    |amplitude m D α t| ≤ 160 * B ^ α * (Real.log B) ^ m := by
  have hD0 : 0 < D := by linarith
  have hp := power_scale_bound hD hD8 ht hα
  have hB0 := ht.trans_le htB
  have hq := power_interval_bound ht htB hBt hα
  have htD : t / D ≤ B := (div_le_self ht.le hD).trans htB
  have hlog := Real.log_le_log (div_pos ht hD0) htD
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (t / D)) hlog m
  have hg : 0 ≤ amplitude m D α t := mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  rw [abs_of_nonneg hg]
  unfold amplitude
  have hbase : powerAmplitude D α t ≤ 160 * B ^ α := by linarith
  exact mul_le_mul hbase hpow (pow_nonneg (by linarith) _) (by positivity)

theorem derivative_bound {D t a α M : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hat : a ≤ t) (hα : |α| ≤ 2) (hM : 0 ≤ M) (hl : 1 ≤ Real.log (t / D))
    (m : ℕ) (hamp : |amplitude m D α t| ≤ M) :
    |amplitudeD1 m D α t| ≤ ((2 + (m : ℝ)) * M) / a := by
  have hp : 0 ≤ powerAmplitude D α t := (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (t / D) := by linarith
  have hpow : (Real.log (t / D)) ^ (m - 1) ≤ (Real.log (t / D)) ^ m :=
    pow_le_pow_right₀ hl (Nat.sub_le _ _)
  have hval : 0 ≤ amplitude m D α t := mul_nonneg hp (pow_nonneg hlog _)
  have hmain : powerAmplitude D α t * (Real.log (t / D)) ^ m ≤ M := by
    exact (le_abs_self _).trans hamp
  have hnum : powerAmplitude D α t *
      |α * (Real.log (t / D)) ^ m + (m : ℝ) * (Real.log (t / D)) ^ (m - 1)| ≤
      (2 + (m : ℝ)) * M := by
    have hb := abs_add_le (α * (Real.log (t / D)) ^ m) ((m : ℝ) * (Real.log (t / D)) ^ (m - 1))
    simp only [abs_mul, abs_of_nonneg (pow_nonneg hlog m),
      abs_of_nonneg (pow_nonneg hlog (m - 1)), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hb
    have h1 := mul_le_mul_of_nonneg_right hα (pow_nonneg hlog m)
    have h2 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) m)
    have h3 := mul_le_mul_of_nonneg_left (hb.trans (add_le_add h1 h2)) hp
    have h4 := mul_le_mul_of_nonneg_left hmain (show 0 ≤ 2 + (m : ℝ) by positivity)
    nlinarith
  unfold amplitudeD1
  rw [abs_mul, abs_div, abs_of_nonneg hp, abs_of_pos ht]
  calc
    _ = (powerAmplitude D α t * |α * (Real.log (t / D)) ^ m +
        (m : ℝ) * (Real.log (t / D)) ^ (m - 1)|) / t := by ring
    _ ≤ ((2 + (m : ℝ)) * M) / t := div_le_div_of_nonneg_right hnum ht.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ha hat

end HardySupport.StationaryAmplitude
end
end

/-! ## HardySupport.StationaryCurvature -/
section




/-! A square-root estimate for all logarithmic-phase stationary parameters. -/
noncomputable section
namespace HardySupport.StationaryCurvature
open OscillatoryIntegral StationaryAmplitude Set MeasureTheory

theorem prefix_bound {a b K x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 0 < K) (hx : x ∈ Icc a b) :
    ‖∫ t in a..x, wave (logPhase K) t‖ ≤ 10 * Real.sqrt b := by
  have hb : 0 < b := ha.trans_le hab
  have ht : ∀ t ∈ Icc a x, 0 < t := fun t ht => ha.trans_le ht.1
  have hc : ContinuousOn logPhaseD2 (Icc a x) :=
    continuousOn_const.div continuousOn_id (fun t ht' => (ht t ht').ne')
  have hh := second_derivative_test_unweighted hx.1 (by positivity : 0 < 1 / b)
    (logPhase K) (logPhaseD1 K) logPhaseD2
    (fun t ht' => hasDerivAt_logPhase hK (ht t ht'))
    (fun t ht' => hasDerivAt_logPhaseD1 hK (ht t ht')) hc
    (Or.inr (fun t ht' => by
      have hm := one_div_le_one_div_of_le (ht t ht') (ht'.2.trans hx.2)
      simpa only [logPhaseD2, neg_div] using neg_le_neg hm))
  simpa only [one_div b, Real.sqrt_inv, div_inv_eq_mul] using hh.2

theorem weighted_bound {a b K D α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ 20 * a) (hK : 0 < K) (hD : 1 ≤ D) (hD8 : D ≤ 8)
    (hα : -1 ≤ α) (hαabs : |α| ≤ 2) (hlog : 1 ≤ Real.log (a / D)) (m : ℕ) :
    ‖∫ t in a..b, (amplitude m D α t : ℂ) * wave (logPhase K) t‖ ≤
      (1600 * (41 + 20 * (m : ℝ))) * (b ^ α * Real.sqrt b) * (Real.log b) ^ m := by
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
    (by positivity : 0 ≤ 10 * Real.sqrt b) (wave (logPhase K))
    (amplitude m D α) (amplitudeD1 m D α) hf
    (fun t ht' => hasDerivAt_amplitude hD0 (ht t ht') m α)
    (amplitudeD1_continuousOn hD0 ha m α) hG
    (fun t ht' => derivative_bound (ht t ht') ha ht'.1 hαabs hM (hl t ht') m (hG t ht'))
    (fun x hx => prefix_bound ha hab hK hx)
  convert hh using 1 <;> dsimp [M, N] <;> ring

end HardySupport.StationaryCurvature
end
end
