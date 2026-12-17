import HardyNearZeros.PaperStatements
import HardySupport.StationaryFirstDerivative
import Mathlib.Analysis.Complex.ExponentialBounds
import HardySupport.StationaryCurvature
import HardySupport.FresnelIntegral
import HardySupport.MorseAmplitudeFamily

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.StationaryDefinitions -/
section


noncomputable section
namespace HardyNearZeros.ClassicalInputs

def zeroCountingMain (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi)

def stationaryIntegral (m : ℕ) (σ r A B : ℝ) : ℂ :=
  ∫ t in A..B,
    (((t / (2 * Real.pi)) ^ (σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) *
        (Real.log (t / (2 * Real.pi * r * Real.exp 1)) : ℂ))

def stationaryMain (m : ℕ) (σ r A B : ℝ) : ℂ := by
  classical
  exact if A / (2 * Real.pi) < r ∧ r ≤ B / (2 * Real.pi) then
    ((2 * Real.pi * r ^ σ * (Real.log r) ^ m : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) -
        (Real.pi / 4 : ℂ) * Complex.I)
  else 0

def stationaryError (σ r A B : ℝ) : ℝ :=
  B ^ (σ - 1 / 2) + A ^ (σ + 1 / 2) / (|A - 2 * Real.pi * r| + Real.sqrt A) +
    B ^ (σ + 1 / 2) / (|B - 2 * Real.pi * r| + Real.sqrt B)


end HardyNearZeros.ClassicalInputs
end
end

/-! ## HardyNearZeros.StationaryEndpointGeometry -/
section


/-! Comparison of the original stationary-phase endpoint error with the stationary scale. -/
noncomputable section
namespace HardyNearZeros.StationaryEndpointGeometry
open ClassicalInputs

theorem height_power_comparison {A B σ : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hBA : B ≤ 20 * A) (hσ : σ ≤ 2) : B ^ σ ≤ 400 * A ^ σ := by
  have hB := hA.trans_le hAB
  have hrat : 1 ≤ B / A := (one_le_div hA).mpr hAB
  have hrat20 : B / A ≤ 20 := (div_le_iff₀ hA).mpr hBA
  have hp := Real.rpow_le_rpow_of_exponent_le hrat hσ
  rw [Real.rpow_two] at hp
  have h400 : (B / A) ^ σ ≤ 400 := by nlinarith
  have he : B ^ σ = A ^ σ * (B / A) ^ σ := by
    rw [Real.div_rpow hB.le hA.le]
    field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left h400 (Real.rpow_nonneg hA.le σ)).trans_eq (mul_comm _ _)

theorem endpoint_term_lower {t K σ : ℝ} (ht : 0 < t) (hnear : |t - K| ≤ Real.sqrt t) :
    t ^ σ / 2 ≤ t ^ (σ + 1 / 2) / (|t - K| + Real.sqrt t) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hd : 0 < |t - K| + Real.sqrt t := by positivity
  rw [Real.rpow_add ht, ← Real.sqrt_eq_rpow]
  apply (le_div_iff₀ hd).mpr
  nlinarith [mul_le_mul_of_nonneg_left hnear (Real.rpow_nonneg ht.le σ)]

theorem error_nonneg {A B σ r : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    0 ≤ stationaryError σ r A B := by
  have hB := hA.trans_le hAB
  unfold stationaryError
  positivity

theorem error_lower {A B σ r : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hBA : B ≤ 20 * A) (hσ : σ ≤ 2)
    (hnear : |A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B) :
    B ^ σ ≤ 800 * stationaryError σ r A B := by
  have hB := hA.trans_le hAB
  have h0 : 0 ≤ B ^ (σ - 1 / 2) := Real.rpow_nonneg hB.le _
  have ha : 0 ≤ A ^ (σ + 1 / 2) / (|A - 2 * Real.pi * r| + Real.sqrt A) := by positivity
  have hb : 0 ≤ B ^ (σ + 1 / 2) / (|B - 2 * Real.pi * r| + Real.sqrt B) := by positivity
  have hE := error_nonneg (σ := σ) (r := r) hA hAB
  rcases hnear with hn | hn
  · have hl := endpoint_term_lower (σ := σ) hA hn
    have hp := height_power_comparison hA hAB hBA hσ
    unfold stationaryError at *
    linarith
  · have hl := endpoint_term_lower (σ := σ) hB hn
    unfold stationaryError at *
    linarith

end HardyNearZeros.StationaryEndpointGeometry
end
end

/-! ## HardyNearZeros.StationaryFarConsequences -/
section




/-! The original C07 integral and error bound when the stationary point is far outside the interval.
This proves a range of C07; its complete proof is assembled in StationaryPhaseComplete. -/
noncomputable section
namespace HardyNearZeros.StationaryFarConsequences
open ClassicalInputs HardySupport.OscillatoryIntegral HardySupport.StationaryAmplitude
open Set MeasureTheory

def constant (m : ℕ) : ℝ := 160 * (62 + 20 * (m : ℝ))

theorem constant_pos (m : ℕ) : 0 < constant m := by unfold constant; positivity

theorem integral_identity {A B r : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hr : 0 < r)
    (m : ℕ) (σ : ℝ) : stationaryIntegral m σ r A B =
      ∫ t in A..B, (amplitude m (2 * Real.pi) (σ - 1 / 2) t : ℂ) *
        wave (logPhase (2 * Real.pi * r)) t := by
  unfold stationaryIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc A B := by simpa [uIcc_of_le hAB] using ht
  have ht0 : 0 < t := hA.trans_le ht'.1
  unfold amplitude wave
  dsimp only
  rw [powerAmplitude_eq_rpow (by positivity) ht0,
    logPhase_eq_log_exp (by positivity) ht0]
  push_cast
  congr 2 <;> ring

theorem integral_bound {A B r σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r)
    (hfar : Real.exp 1 * (2 * Real.pi * r) ≤ A ∨ Real.exp 1 * B ≤ 2 * Real.pi * r)
    (m : ℕ) :
    ‖stationaryIntegral m σ r A B‖ ≤ constant m * B ^ (σ - 1 / 2) * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog : 1 ≤ Real.log (A / (2 * Real.pi)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      (by simpa only [mul_comm (Real.exp 1)] using hA))
    simpa only [Real.log_exp] using hh
  rw [integral_identity hA0 hAB hr]
  exact HardySupport.StationaryFarPhase.integral_bound hA0 hAB hBA (by positivity) hπ
    (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
    (by linarith : -1 ≤ σ - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hlog hfar m

theorem main_zero {A B r : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hr : 0 < r)
    (hfar : Real.exp 1 * (2 * Real.pi * r) ≤ A ∨ Real.exp 1 * B ≤ 2 * Real.pi * r)
    (m : ℕ) (σ : ℝ) : stationaryMain m σ r A B = 0 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hB : 0 < B := hA.trans_le hAB
  unfold stationaryMain
  apply if_neg
  intro h
  have hlo : A < 2 * Real.pi * r := by
    simpa only [mul_comm r] using (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h.1
  have hhi : 2 * Real.pi * r ≤ B := by
    simpa only [mul_comm r] using (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h.2
  rcases hfar with hfar | hfar <;> nlinarith

theorem far_bound {A B r σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r)
    (hfar : Real.exp 1 * (2 * Real.pi * r) ≤ A ∨ Real.exp 1 * B ≤ 2 * Real.pi * r)
    (m : ℕ) :
    ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
      constant m * stationaryError σ r A B * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have he : B ^ (σ - 1 / 2) ≤ stationaryError σ r A B := by
    unfold stationaryError
    have h1 : 0 ≤ A ^ (σ + 1 / 2) / (|A - 2 * Real.pi * r| + Real.sqrt A) := by positivity
    have h2 : 0 ≤ B ^ (σ + 1 / 2) / (|B - 2 * Real.pi * r| + Real.sqrt B) := by positivity
    linarith
  have hB1 : 1 ≤ B := by
    have he1 : 1 ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le
    have hp := Real.pi_gt_three
    nlinarith
  rw [main_zero hA0 hAB hr hfar, sub_zero]
  exact (integral_bound hσ hσ2 hA hAB hBA hr hfar m).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (constant_pos m).le)
      (pow_nonneg (Real.log_nonneg hB1) m))

theorem uniform_far_estimate (m : ℕ) (σ0 : ℝ) (hσ0 : 0 < σ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
        (Real.exp 1 * (2 * Real.pi * r) ≤ A ∨ Real.exp 1 * B ≤ 2 * Real.pi * r) →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m := by
  refine ⟨constant m, constant_pos m, max 4 (4 * Real.pi * Real.exp 1), le_max_left _ _, ?_⟩
  intro σ T r A B hσ hσ2 hT hr hA hAB hB hfar
  apply far_bound (hσ0.trans_le hσ) hσ2 _ hAB _ hr hfar m
  · have hh := (le_max_right _ _).trans hT
    linarith
  · linarith

end HardyNearZeros.StationaryFarConsequences
end
end

/-! ## HardyNearZeros.StationaryEndpointConsequences -/
section




/-! The original C07 estimate in the square-root neighbourhood of either endpoint. -/
noncomputable section
namespace HardyNearZeros.StationaryEndpointConsequences
open ClassicalInputs HardySupport.OscillatoryIntegral HardySupport.StationaryAmplitude

def curvatureConstant (m : ℕ) : ℝ := 1600 * (41 + 20 * (m : ℝ))
def endpointConstant (m : ℕ) : ℝ := 800 * (curvatureConstant m + 8)

theorem curvatureConstant_pos (m : ℕ) : 0 < curvatureConstant m := by
  unfold curvatureConstant
  positivity

theorem endpointConstant_pos (m : ℕ) : 0 < endpointConstant m := by
  unfold endpointConstant
  have hh := curvatureConstant_pos m
  positivity

theorem power_sqrt {B : ℝ} (hB : 0 < B) (σ : ℝ) :
    B ^ (σ - 1 / 2) * Real.sqrt B = B ^ σ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB]
  congr 1
  ring

theorem integral_bound {A B r σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r) (m : ℕ) :
    ‖stationaryIntegral m σ r A B‖ ≤ curvatureConstant m * B ^ σ * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have hlog : 1 ≤ Real.log (A / (2 * Real.pi)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      (by simpa only [mul_comm (Real.exp 1)] using hA))
    simpa only [Real.log_exp] using hh
  rw [StationaryFarConsequences.integral_identity hA0 hAB hr]
  have hh := HardySupport.StationaryCurvature.weighted_bound hA0 hAB hBA
    (by positivity : 0 < 2 * Real.pi * r)
    (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)
    (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
    (by linarith : -1 ≤ σ - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hlog m
  simpa only [power_sqrt hB0 σ] using hh

theorem main_bound {A B r σ : ℝ} (hσ : 0 < σ)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hr : 0 < r) (m : ℕ) :
    ‖stationaryMain m σ r A B‖ ≤ 8 * B ^ σ * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hB1 : 1 ≤ B := by nlinarith [Real.pi_gt_three]
  have hlogB := Real.log_nonneg hB1
  have hright : 0 ≤ 8 * B ^ σ * (Real.log B) ^ m := by positivity
  unfold stationaryMain
  split_ifs with h
  · have hlo : A < r * (2 * Real.pi) := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h.1
    have hhi : r * (2 * Real.pi) ≤ B := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h.2
    have hr1 : 1 ≤ r := by nlinarith [Real.pi_pos]
    have hrB : r ≤ B := by nlinarith [Real.pi_gt_three]
    have hp := Real.rpow_le_rpow hr.le hrB hσ.le
    have hl := Real.log_le_log hr hrB
    have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hpow := pow_le_pow_left₀ hlogr hl m
    have hphase : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) - (Real.pi / 4 : ℂ) * Complex.I).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hphase, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * r ^ σ * (Real.log r) ^ m)]
    calc
      _ ≤ (2 * Real.pi) * B ^ σ * (Real.log B) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hpow
          (pow_nonneg hlogr _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
          (Real.rpow_nonneg hB0.le σ)) (pow_nonneg (Real.log_nonneg hB1) m)
  · simpa only [norm_zero] using hright

theorem endpoint_bound {A B r σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r)
    (hnear : |A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B)
    (m : ℕ) :
    ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
      endpointConstant m * stationaryError σ r A B * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have he1 : 1 ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le
  have hB1 : 1 ≤ B := by nlinarith [Real.pi_gt_three]
  have hi := integral_bound hσ hσ2 hA hAB hBA hr m
  have hm := main_bound hσ hA hAB hr m
  have hnorm := norm_sub_le (stationaryIntegral m σ r A B) (stationaryMain m σ r A B)
  have he := StationaryEndpointGeometry.error_lower hA0 hAB hBA hσ2 hnear
  have hC := curvatureConstant_pos m
  have hw : 0 ≤ (Real.log B) ^ m := pow_nonneg (Real.log_nonneg hB1) _
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ curvatureConstant m + 8 by positivity)) hw
  dsimp [endpointConstant]
  nlinarith

theorem uniform_endpoint_estimate (m : ℕ) (σ0 : ℝ) (hσ0 : 0 < σ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
        (|A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B) →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m := by
  refine ⟨endpointConstant m, endpointConstant_pos m,
    max 4 (4 * Real.pi * Real.exp 1), le_max_left _ _, ?_⟩
  intro σ T r A B hσ hσ2 hT hr hA hAB hB hnear
  apply endpoint_bound (hσ0.trans_le hσ) hσ2 _ hAB _ hr hnear m
  · have hh := (le_max_right _ _).trans hT
    linarith
  · linarith

theorem uniform_covered_estimate (m : ℕ) (σ0 : ℝ) (hσ0 : 0 < σ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
        ((Real.exp 1 * (2 * Real.pi * r) ≤ A ∨ Real.exp 1 * B ≤ 2 * Real.pi * r) ∨
          (|A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B)) →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m := by
  obtain ⟨C1, hC1, T1, hT1, hb1⟩ := StationaryFarConsequences.uniform_far_estimate m σ0 hσ0
  obtain ⟨C2, hC2, T2, hT2, hb2⟩ := uniform_endpoint_estimate m σ0 hσ0
  refine ⟨C1 + C2, by positivity, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro σ T r A B hσ hσ2 hT hr hA hAB hB hcover
  have hT1' := (le_max_left _ _).trans hT
  have hT2' := (le_max_right _ _).trans hT
  have hT4 : 4 ≤ T := hT1.trans hT1'
  have hA0 : 0 < A := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hE := StationaryEndpointGeometry.error_nonneg (σ := σ) (r := r) hA0 hAB
  have hw : 0 ≤ (Real.log B) ^ m := pow_nonneg (Real.log_nonneg hB1) _
  rcases hcover with hf | hn
  · exact (hb1 σ T r A B hσ hσ2 hT1' hr hA hAB hB hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : C1 ≤ C1 + C2) hE) hw)
  · exact (hb2 σ T r A B hσ hσ2 hT2' hr hA hAB hB hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : C2 ≤ C1 + C2) hE) hw)

end HardyNearZeros.StationaryEndpointConsequences
end
end

/-! ## HardyNearZeros.StationaryOutsideGeometry -/
section


/-! Convert one inverse power of the phase gap to the original C07 endpoint errors. -/
noncomputable section
namespace HardyNearZeros.StationaryOutsideGeometry
open ClassicalInputs

theorem regularized_reciprocal {t d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hsep : Real.sqrt t ≤ d) : p / d ≤ 2 * (p / (d + Real.sqrt t)) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hd (by positivity : 0 < d + Real.sqrt t)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsep hp]

theorem below_ratio {A B r σ : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hσ : σ ≤ 2) (hK : 2 * Real.pi * r < A) (hsep : Real.sqrt A ≤ A - 2 * Real.pi * r) :
    B ^ (σ - 1 / 2) / ((A - 2 * Real.pi * r) / A) ≤ 800 * stationaryError σ r A B := by
  have hB := hA.trans_le hAB
  have hd : 0 < A - 2 * Real.pi * r := sub_pos.mpr hK
  have hp := StationaryEndpointGeometry.height_power_comparison hA hAB hBA
    (show σ - 1 / 2 ≤ 2 by linarith)
  have hpow : A ^ (σ - 1 / 2) * A = A ^ (σ + 1 / 2) := by
    rw [show σ + 1 / 2 = (σ - 1 / 2) + 1 by ring, Real.rpow_add hA, Real.rpow_one]
  have hn : B ^ (σ - 1 / 2) / ((A - 2 * Real.pi * r) / A) ≤
      400 * (A ^ (σ + 1 / 2) / (A - 2 * Real.pi * r)) := by
    calc
      _ = B ^ (σ - 1 / 2) * (A / (A - 2 * Real.pi * r)) := by field_simp <;> ring
      _ ≤ (400 * A ^ (σ - 1 / 2)) * (A / (A - 2 * Real.pi * r)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_div_assoc, hpow]
  have hr := regularized_reciprocal hd (Real.rpow_nonneg hA.le (σ + 1 / 2)) hsep
  have he : A ^ (σ + 1 / 2) / (A - 2 * Real.pi * r + Real.sqrt A) ≤ stationaryError σ r A B := by
    have h0 := Real.rpow_nonneg hB.le (σ - 1 / 2)
    have hb : 0 ≤ B ^ (σ + 1 / 2) / (|B - 2 * Real.pi * r| + Real.sqrt B) := by positivity
    unfold stationaryError
    rw [abs_of_nonneg hd.le]
    linarith
  nlinarith

theorem above_ratio {A B r σ : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hK : B < 2 * Real.pi * r) (hKB : 2 * Real.pi * r ≤ 3 * B)
    (hsep : Real.sqrt B ≤ 2 * Real.pi * r - B) :
    B ^ (σ - 1 / 2) / ((2 * Real.pi * r - B) / (2 * Real.pi * r)) ≤
      6 * stationaryError σ r A B := by
  have hB := hA.trans_le hAB
  have hK0 : 0 < 2 * Real.pi * r := hB.trans hK
  have hd : 0 < 2 * Real.pi * r - B := sub_pos.mpr hK
  have hpow : B ^ (σ - 1 / 2) * B = B ^ (σ + 1 / 2) := by
    rw [show σ + 1 / 2 = (σ - 1 / 2) + 1 by ring, Real.rpow_add hB, Real.rpow_one]
  have hn : B ^ (σ - 1 / 2) / ((2 * Real.pi * r - B) / (2 * Real.pi * r)) ≤
      3 * (B ^ (σ + 1 / 2) / (2 * Real.pi * r - B)) := by
    calc
      _ = B ^ (σ - 1 / 2) * ((2 * Real.pi * r) / (2 * Real.pi * r - B)) := by field_simp <;> ring
      _ ≤ B ^ (σ - 1 / 2) * ((3 * B) / (2 * Real.pi * r - B)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hKB hd.le) (Real.rpow_nonneg hB.le _)
      _ = _ := by rw [show (3 * B) / (2 * Real.pi * r - B) = 3 * (B / (2 * Real.pi * r - B)) by ring]
                  rw [mul_left_comm, ← mul_div_assoc, hpow]
  have hr := regularized_reciprocal hd (Real.rpow_nonneg hB.le (σ + 1 / 2)) hsep
  have he : B ^ (σ + 1 / 2) / (2 * Real.pi * r - B + Real.sqrt B) ≤ stationaryError σ r A B := by
    have h0 := Real.rpow_nonneg hB.le (σ - 1 / 2)
    have ha : 0 ≤ A ^ (σ + 1 / 2) / (|A - 2 * Real.pi * r| + Real.sqrt A) := by positivity
    unfold stationaryError
    rw [abs_of_neg (sub_neg.mpr hK)]
    have hid : -(B - 2 * Real.pi * r) = 2 * Real.pi * r - B := by ring
    rw [hid]
    linarith
  nlinarith

end HardyNearZeros.StationaryOutsideGeometry
end
end

/-! ## HardyNearZeros.StationaryOutsideConsequences -/
section




/-! C07 when the stationary point is not strictly inside the interval. -/
noncomputable section
namespace HardyNearZeros.StationaryOutsideConsequences
open ClassicalInputs HardySupport.OscillatoryIntegral HardySupport.StationaryAmplitude Set

def coefficient (m : ℕ) : ℝ := 640 * (41 + 20 * (m : ℝ))
def constant (m : ℕ) : ℝ := 800 * coefficient m

theorem coefficient_pos (m : ℕ) : 0 < coefficient m := by unfold coefficient; positivity
theorem constant_pos (m : ℕ) : 0 < constant m := by
  unfold constant
  exact mul_pos (by norm_num) (coefficient_pos m)

theorem gap_integral_bound {A B r σ ell : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r) (hell : 0 < ell)
    (hgap : ∀ t ∈ Icc A B, ell ≤ |logPhaseD1 (2 * Real.pi * r) t|) (m : ℕ) :
    ‖stationaryIntegral m σ r A B‖ ≤ (coefficient m / ell) * B ^ (σ - 1 / 2) * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hlog : 1 ≤ Real.log (A / (2 * Real.pi)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      (by simpa only [mul_comm (Real.exp 1)] using hA))
    simpa only [Real.log_exp] using hh
  rw [StationaryFarConsequences.integral_identity hA0 hAB hr]
  exact HardySupport.StationaryFirstDerivative.weighted_bound hA0 hAB hBA
    (by positivity : 0 < 2 * Real.pi * r)
    (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)
    (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
    (by linarith : -1 ≤ σ - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hlog hell hgap m

theorem main_zero {A B r : ℝ} (houtside : 2 * Real.pi * r ≤ A ∨ B < 2 * Real.pi * r)
    (m : ℕ) (σ : ℝ) : stationaryMain m σ r A B = 0 := by
  unfold stationaryMain
  apply if_neg
  intro h
  have hlo := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h.1
  have hhi := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h.2
  rcases houtside with hh | hh <;> nlinarith

theorem below_bound {A B r σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r) (hK : 2 * Real.pi * r < A) (hsep : Real.sqrt A ≤ A - 2 * Real.pi * r) (m : ℕ) :
    ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
      constant m * stationaryError σ r A B * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have hB1 : 1 ≤ B := by
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hell : 0 < (A - 2 * Real.pi * r) / A := div_pos (sub_pos.mpr hK) hA0
  have hg : ∀ t ∈ Icc A B, (A - 2 * Real.pi * r) / A ≤ |logPhaseD1 (2 * Real.pi * r) t| :=
    fun t ht => HardySupport.StationaryFirstDerivative.below_gap hA0
      (by positivity : 0 < 2 * Real.pi * r) ht
  have hi := gap_integral_bound hσ hσ2 hA hAB hBA hr hell hg m
  have he := StationaryOutsideGeometry.below_ratio hA0 hAB hBA hσ2 hK hsep
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (coefficient_pos m).le)
    (pow_nonneg (Real.log_nonneg hB1) m)
  rw [main_zero (Or.inl hK.le), sub_zero]
  simp only [div_eq_mul_inv] at hi hs
  dsimp [constant]
  nlinarith

theorem above_bound {A B r σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hr : 0 < r) (hK : B < 2 * Real.pi * r) (hKB : 2 * Real.pi * r ≤ 3 * B)
    (hsep : Real.sqrt B ≤ 2 * Real.pi * r - B) (m : ℕ) :
    ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
      constant m * stationaryError σ r A B * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have hB1 : 1 ≤ B := by
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hell : 0 < (2 * Real.pi * r - B) / (2 * Real.pi * r) :=
    div_pos (sub_pos.mpr hK) (by positivity)
  have hg : ∀ t ∈ Icc A B, (2 * Real.pi * r - B) / (2 * Real.pi * r) ≤ |logPhaseD1 (2 * Real.pi * r) t| :=
    fun t ht => HardySupport.StationaryFirstDerivative.above_gap hA0
      (by positivity : 0 < 2 * Real.pi * r) ht
  have hi := gap_integral_bound hσ hσ2 hA hAB hBA hr hell hg m
  have he := StationaryOutsideGeometry.above_ratio (σ := σ) hA0 hAB hK hKB hsep
  have hE := StationaryEndpointGeometry.error_nonneg (σ := σ) (r := r) hA0 hAB
  have he' : B ^ (σ - 1 / 2) / ((2 * Real.pi * r - B) / (2 * Real.pi * r)) ≤
      800 * stationaryError σ r A B := by linarith
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (coefficient_pos m).le)
    (pow_nonneg (Real.log_nonneg hB1) m)
  rw [main_zero (Or.inr hK), sub_zero]
  simp only [div_eq_mul_inv] at hi hs
  dsimp [constant]
  nlinarith

theorem uniform_noninterior_estimate (m : ℕ) (σ0 : ℝ) (hσ0 : 0 < σ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
        (2 * Real.pi * r ≤ A ∨ B ≤ 2 * Real.pi * r) →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m := by
  obtain ⟨C, hC, S, hS, hb⟩ := StationaryEndpointConsequences.uniform_covered_estimate m σ0 hσ0
  refine ⟨C + constant m, by have hh := constant_pos m; positivity,
    max S (4 * Real.pi * Real.exp 1), hS.trans (le_max_left _ _), ?_⟩
  intro σ T r A B hσ hσ2 hT hr hA hAB hB houtside
  have hTS := (le_max_left _ _).trans hT
  have hT4 := hS.trans hTS
  have hAe : 2 * Real.pi * Real.exp 1 ≤ A := by
    have hh := (le_max_right _ _).trans hT
    linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hBA : B ≤ 20 * A := by linarith
  have hE := StationaryEndpointGeometry.error_nonneg (σ := σ) (r := r) hA0 hAB
  have hw : 0 ≤ (Real.log B) ^ m := pow_nonneg (Real.log_nonneg hB1) _
  by_cases hcovered : ((Real.exp 1 * (2 * Real.pi * r) ≤ A ∨ Real.exp 1 * B ≤ 2 * Real.pi * r) ∨
      (|A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B))
  · exact (hb σ T r A B hσ hσ2 hTS hr hA hAB hB hcovered).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (constant_pos m).le) hE) hw)
  have hawayA : Real.sqrt A < |A - 2 * Real.pi * r| :=
    lt_of_not_ge (fun h => hcovered (Or.inr (Or.inl h)))
  have hawayB : Real.sqrt B < |B - 2 * Real.pi * r| :=
    lt_of_not_ge (fun h => hcovered (Or.inr (Or.inr h)))
  have hi : ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
      constant m * stationaryError σ r A B * (Real.log B) ^ m := by
    rcases houtside with hlow | hhigh
    · rw [abs_of_nonneg (sub_nonneg.mpr hlow)] at hawayA
      exact below_bound (hσ0.trans_le hσ) hσ2 hAe hAB hBA hr
        (by linarith [Real.sqrt_pos.mpr hA0]) hawayA.le m
    · rw [abs_of_nonpos (sub_nonpos.mpr hhigh), neg_sub] at hawayB
      have hmod : 2 * Real.pi * r < Real.exp 1 * B :=
        lt_of_not_ge (fun h => hcovered (Or.inl (Or.inr h)))
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hKB : 2 * Real.pi * r ≤ 3 * B :=
        hmod.le.trans (mul_le_mul_of_nonneg_right he hB0.le)
      exact above_bound (hσ0.trans_le hσ) hσ2 hAe hAB hBA hr
        (by linarith [Real.sqrt_pos.mpr hB0]) hKB hawayB.le m
  exact hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : constant m ≤ C + constant m) hE) hw)

theorem uniform_resolved_estimate (m : ℕ) (σ0 : ℝ) (hσ0 : 0 < σ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
        ((2 * Real.pi * r ≤ A ∨ B ≤ 2 * Real.pi * r) ∨
          (|A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B)) →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m := by
  obtain ⟨C1, hC1, T1, hT1, hb1⟩ := uniform_noninterior_estimate m σ0 hσ0
  obtain ⟨C2, hC2, T2, hT2, hb2⟩ := StationaryEndpointConsequences.uniform_endpoint_estimate m σ0 hσ0
  refine ⟨C1 + C2, by positivity, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro σ T r A B hσ hσ2 hT hr hA hAB hB hresolved
  have hT1' := (le_max_left _ _).trans hT
  have hT2' := (le_max_right _ _).trans hT
  have hT4 := hT1.trans hT1'
  have hA0 : 0 < A := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hE := StationaryEndpointGeometry.error_nonneg (σ := σ) (r := r) hA0 hAB
  have hw : 0 ≤ (Real.log B) ^ m := pow_nonneg (Real.log_nonneg hB1) _
  rcases hresolved with ho | hn
  · exact (hb1 σ T r A B hσ hσ2 hT1' hr hA hAB hB ho).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : C1 ≤ C1 + C2) hE) hw)
  · exact (hb2 σ T r A B hσ hσ2 hT2' hr hA hAB hB hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : C2 ≤ C1 + C2) hE) hw)

end HardyNearZeros.StationaryOutsideConsequences
end
end

/-! ## HardyNearZeros.StationaryGaussianNormalization -/
section



/-! The Gaussian stationary model has exactly the main term printed in C07. -/
noncomputable section
namespace HardyNearZeros.StationaryGaussianNormalization
open ClassicalInputs Complex

def height (r : ℝ) : ℝ := 2 * Real.pi * r
def scale (r : ℝ) : ℝ := Real.sqrt (height r)
def amplitude (m : ℕ) (σ r : ℝ) : ℝ := r ^ (σ - 1 / 2) * (Real.log r) ^ m
def prefactor (m : ℕ) (σ r : ℝ) : ℂ :=
  ((amplitude m σ r * scale r : ℝ) : ℂ) * Complex.exp (Complex.I * (height r : ℂ))

theorem height_pos {r : ℝ} (hr : 0 < r) : 0 < height r := by unfold height; positivity
theorem scale_pos {r : ℝ} (hr : 0 < r) : 0 < scale r := Real.sqrt_pos.mpr (height_pos hr)
theorem scale_sq {r : ℝ} (hr : 0 < r) : (scale r) ^ 2 = height r := Real.sq_sqrt (height_pos hr).le

theorem scale_normalization {r : ℝ} (hr : 0 < r) :
    scale r * Real.sqrt (2 * Real.pi) = 2 * Real.pi * Real.sqrt r := by
  rw [scale, height, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
  calc
    _ = (Real.sqrt (2 * Real.pi)) ^ 2 * Real.sqrt r := by ring
    _ = _ := by rw [hs]

theorem amplitude_normalization {r : ℝ} (hr : 0 < r) (m : ℕ) (σ : ℝ) :
    amplitude m σ r * scale r * Real.sqrt (2 * Real.pi) = 2 * Real.pi * r ^ σ * (Real.log r) ^ m := by
  have hp := StationaryEndpointConsequences.power_sqrt hr σ
  have hs := scale_normalization hr
  unfold amplitude
  calc
    _ = (r ^ (σ - 1 / 2) * Real.sqrt r) * (2 * Real.pi) * (Real.log r) ^ m := by rw [mul_assoc, hs]; ring
    _ = _ := by rw [hp]; ring

theorem prefactor_norm {r : ℝ} (hr : 0 < r) (m : ℕ) (σ : ℝ) :
    ‖prefactor m σ r‖ = r ^ (σ - 1 / 2) * |Real.log r| ^ m * scale r := by
  have hs := scale_pos hr
  simp [prefactor, amplitude, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), abs_of_pos hs, abs_pow]

theorem main_identity {r A B : ℝ} (hr : 0 < r) (hA : A < height r) (hB : height r ≤ B)
    (m : ℕ) (σ : ℝ) : prefactor m σ r * HardySupport.FresnelNormalization.main = stationaryMain m σ r A B := by
  have hcut : A / (2 * Real.pi) < r ∧ r ≤ B / (2 * Real.pi) := by
    constructor
    · exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by simpa [height, mul_comm r] using hA)
    · exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by simpa [height, mul_comm r] using hB)
  rw [stationaryMain, if_pos hcut]
  unfold prefactor HardySupport.FresnelNormalization.main
  calc
    _ = (((amplitude m σ r * scale r * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (height r : ℂ) - (Real.pi / 4 : ℂ) * Complex.I) := by
      rw [Complex.exp_sub, show -(Real.pi / 4 : ℂ) * Complex.I = -((Real.pi / 4 : ℂ) * Complex.I) by ring,
        Complex.exp_neg]
      push_cast
      ring
    _ = _ := by
      rw [amplitude_normalization hr]
      congr 1
      congr 1
      unfold height
      push_cast
      ring

end HardyNearZeros.StationaryGaussianNormalization
end
end

/-! ## HardyNearZeros.StationaryGaussianModel -/
section



/-! Exact Gaussian stationary main term and quantitative endpoint error for the
quadratic model of the C07 integral. This module does not identify that model
with the original nonquadratic phase. -/
noncomputable section
namespace HardyNearZeros.StationaryGaussianModel
open ClassicalInputs StationaryGaussianNormalization Complex Set MeasureTheory intervalIntegral

def model (m : ℕ) (σ r A B : ℝ) : ℂ := prefactor m σ r *
  ∫ u in ((A - height r) / scale r)..((B - height r) / scale r), HardySupport.FresnelIntegral.wave u

def physicalModel (m : ℕ) (σ r A B : ℝ) : ℂ := (amplitude m σ r : ℂ) *
  ∫ t in A..B, Complex.exp (Complex.I * (height r : ℂ) -
    Complex.I * ((t : ℂ) - (height r : ℂ)) ^ 2 / (2 * (height r : ℂ)))

theorem wave_identity {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HardySupport.FresnelIntegral.wave ((t - height r) / scale r) =
      Complex.exp (-Complex.I * ((t : ℂ) - (height r : ℂ)) ^ 2 / (2 * (height r : ℂ))) := by
  have hs : ((scale r : ℂ)) ^ 2 = (height r : ℂ) := by exact_mod_cast scale_sq hr
  unfold HardySupport.FresnelIntegral.wave HardySupport.ComplexGaussianTail.gaussian
    HardySupport.FresnelNormalization.coefficient
  rw [Complex.ofReal_div, Complex.ofReal_sub, div_pow, hs]
  congr 1
  ring

theorem affine_integral {r : ℝ} (hr : 0 < r) (A B : ℝ) :
    (∫ t in A..B, HardySupport.FresnelIntegral.wave ((t - height r) / scale r)) =
      (scale r : ℂ) * ∫ u in ((A - height r) / scale r)..((B - height r) / scale r),
        HardySupport.FresnelIntegral.wave u := by
  have hs := scale_pos hr
  have hfun : (fun t : ℝ => HardySupport.FresnelIntegral.wave ((t - height r) / scale r)) =
      fun t : ℝ => HardySupport.FresnelIntegral.wave ((1 / scale r) * t + (-height r / scale r)) := by
    funext t
    congr 1
    ring
  rw [hfun, intervalIntegral.integral_comp_mul_add HardySupport.FresnelIntegral.wave
    (by positivity : (1 / scale r) ≠ 0) (-height r / scale r)]
  simp only [one_div, inv_inv, Complex.real_smul]
  congr 2 <;> ring

theorem physical_identity {r : ℝ} (hr : 0 < r) (m : ℕ) (σ A B : ℝ) :
    physicalModel m σ r A B = model m σ r A B := by
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (height r : ℂ) -
      Complex.I * ((t : ℂ) - (height r : ℂ)) ^ 2 / (2 * (height r : ℂ)))) =
      fun t : ℝ => Complex.exp (Complex.I * (height r : ℂ)) *
        HardySupport.FresnelIntegral.wave ((t - height r) / scale r) := by
    funext t
    rw [wave_identity hr, ← Complex.exp_add]
    congr 1
    ring
  unfold physicalModel model prefactor
  rw [hfun, intervalIntegral.integral_const_mul, affine_integral hr]
  push_cast
  ring

theorem raw_error_bound {r A B : ℝ} (hr : 0 < r) (hA : A < height r) (hB : height r < B)
    (m : ℕ) (σ : ℝ) :
    ‖model m σ r A B - stationaryMain m σ r A B‖ ≤
      2 * height r * r ^ (σ - 1 / 2) * |Real.log r| ^ m *
        (1 / (height r - A) + 1 / (B - height r)) := by
  have hs := scale_pos hr
  have hf := HardySupport.FresnelIntegral.two_sided_error
    (div_neg_of_neg_of_pos (sub_neg.mpr hA) hs)
    (div_pos (sub_pos.mpr hB) hs)
  rw [← main_identity hr hA hB.le m σ]
  unfold model
  rw [← mul_sub, norm_mul, prefactor_norm hr]
  have hp : 0 ≤ r ^ (σ - 1 / 2) * |Real.log r| ^ m * scale r := by positivity
  have hh := mul_le_mul_of_nonneg_left hf hp
  have he : (r ^ (σ - 1 / 2) * |Real.log r| ^ m * scale r) *
      (2 / (-((A - height r) / scale r)) + 2 / ((B - height r) / scale r)) =
      2 * height r * r ^ (σ - 1 / 2) * |Real.log r| ^ m *
        (1 / (height r - A) + 1 / (B - height r)) := by
    have hsum : 2 / (-((A - height r) / scale r)) + 2 / ((B - height r) / scale r) =
        2 * scale r * (1 / (height r - A) + 1 / (B - height r)) := by
      rw [show -((A - height r) / scale r) = (height r - A) / scale r by ring]
      field_simp <;> ring
    rw [hsum]
    calc
      _ = 2 * (scale r) ^ 2 * r ^ (σ - 1 / 2) * |Real.log r| ^ m *
          (1 / (height r - A) + 1 / (B - height r)) := by ring
      _ = _ := by rw [scale_sq hr]
  exact hh.trans_eq he

theorem critical_power {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    height r * r ^ (σ - 1 / 2) = (2 * Real.pi) * r ^ (σ + 1 / 2) := by
  rw [show σ + 1 / 2 = (σ - 1 / 2) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  unfold height
  ring

theorem power_four_bound {r A γ : ℝ} (hr : 0 < r) (hA : 0 < A) (hrA : r ≤ 4 * A)
    (hγ : 0 ≤ γ) (hγ3 : γ ≤ 3) : r ^ γ ≤ 64 * A ^ γ := by
  have hp := Real.rpow_le_rpow hr.le hrA hγ
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hA.le] at hp
  have hq := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hγ3
  norm_num at hq
  exact hp.trans (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hA.le _))

theorem original_error_bound {r A B σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 2 * Real.pi * Real.exp 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hAK : A < height r) (hKB : height r < B)
    (hsepA : Real.sqrt A ≤ height r - A) (hsepB : Real.sqrt B ≤ B - height r) (m : ℕ) :
    ‖model m σ r A B - stationaryMain m σ r A B‖ ≤
      2048 * stationaryError σ r A B * (Real.log B) ^ m := by
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hr1 : 1 ≤ r := by have hh := Real.pi_pos; dsimp [height] at hAK; nlinarith
  have hrB : r ≤ B := by have hh := Real.pi_gt_three; dsimp [height] at hKB; nlinarith
  have hrA : r ≤ 4 * A := by have hh := Real.pi_gt_three; dsimp [height] at hKB; nlinarith
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hlogB : 0 ≤ Real.log B := hlogr.trans (Real.log_le_log hr hrB)
  have hw := pow_le_pow_left₀ hlogr (Real.log_le_log hr hrB) m
  have hPA := power_four_bound hr hA0 hrA (show 0 ≤ σ + 1 / 2 by linarith)
    (show σ + 1 / 2 ≤ 3 by linarith)
  have hPB := Real.rpow_le_rpow hr.le hrB (show 0 ≤ σ + 1 / 2 by linarith)
  have hcA : height r * r ^ (σ - 1 / 2) ≤ 512 * A ^ (σ + 1 / 2) := by
    rw [critical_power hr]
    have hp := mul_le_mul_of_nonneg_left hPA (show 0 ≤ 2 * Real.pi by positivity)
    have hq := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (show 0 ≤ 64 * A ^ (σ + 1 / 2) by positivity)
    nlinarith
  have hcB : height r * r ^ (σ - 1 / 2) ≤ 8 * B ^ (σ + 1 / 2) := by
    rw [critical_power hr]
    exact (mul_le_mul_of_nonneg_left hPB (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity))
  have hregA := StationaryOutsideGeometry.regularized_reciprocal (sub_pos.mpr hAK)
    (Real.rpow_nonneg hA0.le (σ + 1 / 2)) hsepA
  have hregB := StationaryOutsideGeometry.regularized_reciprocal (sub_pos.mpr hKB)
    (Real.rpow_nonneg hB0.le (σ + 1 / 2)) hsepB
  have hdA : 0 < height r - A := sub_pos.mpr hAK
  have hdB : 0 < B - height r := sub_pos.mpr hKB
  have hc : 2 * height r * r ^ (σ - 1 / 2) *
      (1 / (height r - A) + 1 / (B - height r)) ≤ 2048 * stationaryError σ r A B := by
    have hpA := div_le_div_of_nonneg_right hcA hdA.le
    have hpB := div_le_div_of_nonneg_right hcB hdB.le
    have hbase := Real.rpow_nonneg hB0.le (σ - 1 / 2)
    have htermB : 0 ≤ B ^ (σ + 1 / 2) / (B - height r + Real.sqrt B) := by positivity
    unfold stationaryError
    rw [abs_of_neg (by simpa [height] using sub_neg.mpr hAK),
      abs_of_pos (by simpa [height] using sub_pos.mpr hKB)]
    simp only [neg_sub]
    dsimp [height] at hpA hpB hregA hregB htermB ⊢
    simp only [div_eq_mul_inv] at hpA hpB hregA hregB htermB ⊢
    nlinarith
  have hi := raw_error_bound hr hAK hKB m σ
  rw [abs_of_nonneg hlogr] at hi
  have hw' := mul_le_mul hc hw (pow_nonneg hlogr _) (by
    have hE := StationaryEndpointGeometry.error_nonneg (σ := σ) (r := r) hA0 hAB
    positivity : 0 ≤ 2048 * stationaryError σ r A B)
  nlinarith [hi]

end HardyNearZeros.StationaryGaussianModel
end
end

/-! ## HardyNearZeros.StationaryInteriorGeometry -/
section


/-! Convert the global Morse error budget to C07's exact regularised error. -/
noncomputable section
namespace HardyNearZeros.StationaryInteriorGeometry
open ClassicalInputs StationaryGaussianNormalization

theorem power_comparison {r B α : ℝ} (hr : 0 < r) (hrB : r ≤ B)
    (hBr : B ≤ 160 * r) (hα : -1 ≤ α) : r ^ α ≤ 160 * B ^ α := by
  have hB := hr.trans_le hrB
  by_cases hp : 0 ≤ α
  · have hh := Real.rpow_le_rpow hr.le hrB hp
    nlinarith [Real.rpow_pos_of_pos hB α]
  · have hrat : 1 ≤ B / r := (one_le_div hr).mpr hrB
    have hq : (B / r) ^ (-α) ≤ 160 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hrat (by linarith : -α ≤ 1)
      rw [Real.rpow_one] at hh
      exact hh.trans ((div_le_iff₀ hr).mpr hBr)
    have he : r ^ α = B ^ α * (B / r) ^ (-α) := by
      rw [Real.div_rpow hB.le hr.le, Real.rpow_neg hB.le, Real.rpow_neg hr.le]
      field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hB.le α)]

theorem bulk_ratio {r A B σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hA : 0 < A)
    (hAB : A ≤ B) (hBA : B ≤ 20 * A) (hAK : A < height r) (hKB : height r < B) :
    r ^ (σ - 1 / 2) ≤ 160 * stationaryError σ r A B := by
  have hrB : r ≤ B := by dsimp [height] at hKB; nlinarith [Real.pi_gt_three]
  have hBr : B ≤ 160 * r := by dsimp [height] at hAK; nlinarith [Real.pi_lt_four]
  have hh := power_comparison hr hrB hBr (show -1 ≤ σ - 1 / 2 by linarith)
  have hB := hA.trans_le hAB
  have ha : 0 ≤ A ^ (σ + 1 / 2) / (|A - 2 * Real.pi * r| + Real.sqrt A) := by positivity
  have hb : 0 ≤ B ^ (σ + 1 / 2) / (|B - 2 * Real.pi * r| + Real.sqrt B) := by positivity
  unfold stationaryError
  linarith

theorem endpoint_ratio {r A B σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hA : 0 < A) (hAB : A ≤ B) (hBA : B ≤ 20 * A)
    (hAK : A < height r) (hKB : height r < B)
    (hsepA : Real.sqrt A ≤ height r - A) (hsepB : Real.sqrt B ≤ B - height r) :
    height r * r ^ (σ - 1 / 2) * (1 / (height r - A) + 1 / (B - height r)) ≤
      1024 * stationaryError σ r A B := by
  have hB := hA.trans_le hAB
  have hrB : r ≤ B := by dsimp [height] at hKB; nlinarith [Real.pi_gt_three]
  have hrA : r ≤ 4 * A := by dsimp [height] at hKB; nlinarith [Real.pi_gt_three]
  have hPA := StationaryGaussianModel.power_four_bound hr hA hrA
    (show 0 ≤ σ + 1 / 2 by linarith) (show σ + 1 / 2 ≤ 3 by linarith)
  have hPB := Real.rpow_le_rpow hr.le hrB (show 0 ≤ σ + 1 / 2 by linarith)
  have hcA : height r * r ^ (σ - 1 / 2) ≤ 512 * A ^ (σ + 1 / 2) := by
    rw [StationaryGaussianModel.critical_power hr]
    have hp := mul_le_mul_of_nonneg_left hPA (show 0 ≤ 2 * Real.pi by positivity)
    have hq := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (show 0 ≤ 64 * A ^ (σ + 1 / 2) by positivity)
    nlinarith
  have hcB : height r * r ^ (σ - 1 / 2) ≤ 8 * B ^ (σ + 1 / 2) := by
    rw [StationaryGaussianModel.critical_power hr]
    exact (mul_le_mul_of_nonneg_left hPB (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity))
  have hregA := StationaryOutsideGeometry.regularized_reciprocal (sub_pos.mpr hAK)
    (Real.rpow_nonneg hA.le (σ + 1 / 2)) hsepA
  have hregB := StationaryOutsideGeometry.regularized_reciprocal (sub_pos.mpr hKB)
    (Real.rpow_nonneg hB.le (σ + 1 / 2)) hsepB
  have hpA := div_le_div_of_nonneg_right hcA (sub_nonneg.mpr hAK.le)
  have hpB := div_le_div_of_nonneg_right hcB (sub_nonneg.mpr hKB.le)
  have hbase := Real.rpow_nonneg hB.le (σ - 1 / 2)
  have hdb := sub_pos.mpr hKB
  have htermB : 0 ≤ B ^ (σ + 1 / 2) / (B - height r + Real.sqrt B) := by positivity
  unfold stationaryError
  rw [abs_of_neg (by simpa [height] using sub_neg.mpr hAK),
    abs_of_pos (by simpa [height] using sub_pos.mpr hKB)]
  simp only [neg_sub]
  dsimp [height] at hpA hpB hregA hregB htermB ⊢
  simp only [div_eq_mul_inv] at hpA hpB hregA hregB htermB ⊢
  nlinarith

end HardyNearZeros.StationaryInteriorGeometry
end
end

/-! ## HardyNearZeros.StationaryPhysicalNormalization -/
section



/-! Exact physical-variable normalisation of C07's original integral. -/
noncomputable section
namespace HardyNearZeros.StationaryPhysicalNormalization
open ClassicalInputs StationaryGaussianNormalization HardySupport.OscillatoryIntegral
open HardySupport.MorseAmplitudeFamily Set MeasureTheory

theorem logarithmic_parameter {r : ℝ} (hr : Real.exp 1 ≤ r) :
    1 / Real.log r ∈ Icc (0 : ℝ) 1 := by
  have hr0 : 0 < r := (Real.exp_pos 1).trans_le hr
  have hl : 1 ≤ Real.log r := by simpa using Real.log_le_log (Real.exp_pos 1) hr
  exact ⟨by positivity, (div_le_one (by linarith : 0 < Real.log r)).mpr hl⟩

theorem scaled_amplitude {r u : ℝ} (hr : 1 < r) (hu : 0 < u) (m : ℕ) (σ : ℝ) :
    HardySupport.StationaryAmplitude.amplitude m (2 * Real.pi) (σ - 1 / 2) (height r * u) =
      amplitude m σ r * family m (σ, 1 / Real.log r) u := by
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  unfold HardySupport.StationaryAmplitude.amplitude
  rw [powerAmplitude_eq_rpow (by positivity : 0 < 2 * Real.pi) (mul_pos (height_pos hr0) hu)]
  have he : height r * u / (2 * Real.pi) = r * u := by unfold height; field_simp <;> ring
  rw [he, normalized_amplitude m hr hu]
  rfl

theorem integral_rescaling {r A B : ℝ} (hr : 1 < r) (hA : 0 < A) (hAB : A ≤ B)
    (m : ℕ) (σ : ℝ) : stationaryIntegral m σ r A B =
      ((height r * amplitude m σ r : ℝ) : ℂ) *
        ∫ u in (A / height r)..(B / height r),
          (family m (σ, 1 / Real.log r) u : ℂ) * wave (logPhase (height r)) (height r * u) := by
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have hK := height_pos hr0
  let f := fun t => ((HardySupport.StationaryAmplitude.amplitude m (2 * Real.pi) (σ - 1 / 2) t : ℝ) : ℂ) *
    wave (logPhase (height r)) t
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := A / height r) (b := B / height r) f (height r)
  have heA : height r * (A / height r) = A := by field_simp
  have heB : height r * (B / height r) = B := by field_simp
  rw [heA, heB] at hchange
  rw [StationaryFarConsequences.integral_identity hA hAB hr0]
  change (∫ t in A..B, f t) = _
  rw [← hchange, Complex.real_smul, ← intervalIntegral.integral_const_mul]
  have he : (∫ u in (A / height r)..(B / height r), f (height r * u)) =
      (amplitude m σ r : ℂ) * ∫ u in (A / height r)..(B / height r),
        (family m (σ, 1 / Real.log r) u : ℂ) * wave (logPhase (height r)) (height r * u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc (A / height r) (B / height r) := by
      simpa only [uIcc_of_le ((div_le_div_of_nonneg_right hAB hK.le))] using hu
    have hu0 : 0 < u := (div_pos hA hK).trans_le hu'.1
    change ((HardySupport.StationaryAmplitude.amplitude m (2 * Real.pi) (σ - 1 / 2) (height r * u) : ℝ) : ℂ) * _ = _
    rw [scaled_amplitude hr hu0]
    push_cast
    ring
  rw [intervalIntegral.integral_const_mul, he]
  push_cast
  ring

theorem physical_main {r A B : ℝ} (hr : 0 < r) (hAK : A < height r) (hKB : height r ≤ B)
    (m : ℕ) (σ : ℝ) :
    ((height r * amplitude m σ r : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (height r : ℂ)) * ((1 / scale r : ℝ) : ℂ) * HardySupport.FresnelNormalization.main) =
      stationaryMain m σ r A B := by
  rw [← main_identity hr hAK hKB m σ]
  have hs : (scale r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos hr).ne'
  have hsq : (scale r : ℂ) ^ 2 = (height r : ℂ) := by exact_mod_cast scale_sq hr
  unfold prefactor
  push_cast
  rw [← hsq]
  field_simp
  <;> ring

end HardyNearZeros.StationaryPhysicalNormalization
end
end
