import HardyNearZeros.Definitions
import Mathlib
import HardySupport.GammaRightHalfPlane
import HardySupport.GammaRayBounds

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ClassicalInputs.StirlingDefinitions -/
section


/-! Shared formulae for the two classical Stirling inputs.
The public names and bodies are preserved from ClassicalInputs. -/
noncomputable section
namespace HardyNearZeros.ClassicalInputs

def stirlingMain (s : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp ((s - 1 / 2) * Complex.log s - s)

def chiMain (σ t : ℝ) : ℂ :=
  Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
    (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (t : ℂ) *
      (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))

def ComplexStirlingEstimate : Prop := ∀ η : ℝ, 0 < η → η < Real.pi →
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → |s.arg| ≤ Real.pi - η →
      ‖Complex.Gamma s / stirlingMain s - 1‖ ≤ C / ‖s‖

def ChiStirlingEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
    |σ| ≤ 2 → 1 ≤ t →
      ‖chiStandard ((σ : ℂ) + (t : ℂ) * Complex.I) / chiMain σ t - 1‖ ≤ C / t

end HardyNearZeros.ClassicalInputs
end
end

/-! ## HardyNearZeros.GammaRightStripBound -/
section


/-! A bounded-right-strip consequence of the exact differentiated Stirling
input at eta=pi/2. The classical hypothesis is explicit, and is supplied by
C02 when the complete C05 theorem is assembled. -/
noncomputable section
namespace HardyNearZeros.GammaRightStripBound

def StirlingEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
  2 ≤ ‖s‖ → |s.arg| ≤ Real.pi - Real.pi / 2 →
  ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ ≤ C / ‖s‖ ^ 2

theorem log_height_ge_half {T : ℝ} (hT : 4 ≤ |T|) : 1 / 2 ≤ Real.log |T| := by
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  exact hl2.trans (Real.log_le_log (by norm_num) (by linarith))

theorem norm_log_bound {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 3)
    (him : 4 ≤ |s.im|) : ‖Complex.log s‖ ≤ 2 * Real.log |s.im| + Real.pi := by
  have hnlo : 4 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  have hnhi : ‖s‖ ≤ |s.im| ^ 2 := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
    nlinarith [sq_nonneg (|s.im| - 4)]
  have hlog0 : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < ‖s‖) hnhi
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hh := Complex.norm_le_abs_re_add_abs_im (Complex.log s)
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg hlog0] at hh
  exact hh.trans (by nlinarith [Complex.abs_arg_le_pi s])

theorem exists_gamma_bound (hΓ : StirlingEstimate) : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ,
    1 / 2 ≤ s.re → s.re ≤ 3 → 4 ≤ |s.im| →
      ‖logDeriv Complex.Gamma s‖ ≤ K * Real.log |s.im| := by
  obtain ⟨C, hC, hb⟩ := hΓ
  refine ⟨2 * C + 2 * Real.pi + 4, by positivity, ?_⟩
  intro s hlo hhi him
  have hn : 4 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    have hh := Complex.abs_arg_le_pi_div_two_iff.mpr (show 0 ≤ s.re by linarith)
    linarith
  have he := hb s (by linarith) harg
  have herr : C / ‖s‖ ^ 2 ≤ C := div_le_self hC.le (by nlinarith)
  have hi : ‖(1 : ℂ) / (2 * s)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul]
    norm_num only [Complex.norm_ofNat]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hspl : logDeriv Complex.Gamma s =
      (logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)) + Complex.log s -
        1 / (2 * s) := by ring
  have hh : ‖logDeriv Complex.Gamma s‖ ≤
      ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ + ‖Complex.log s‖ +
        ‖(1 : ℂ) / (2 * s)‖ := by
    calc
      _ = _ := congrArg norm hspl
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hl := norm_log_bound hlo hhi him
  have hscale := mul_le_mul_of_nonneg_left (log_height_ge_half him)
    (show 0 ≤ 2 * C + 2 * Real.pi + 2 by positivity)
  nlinarith [hh, he, herr, hi, hl, hscale]

end HardyNearZeros.GammaRightStripBound
end
end

/-! ## HardyNearZeros.GammaHalfPlaneInput -/
section



/-! The exact eta=pi/2 specialization used by the paper, now proved.
The wider C02 sector statement is retained separately and unchanged. -/
noncomputable section
namespace HardyNearZeros.GammaHalfPlaneInput

theorem sector_bound {η : ℝ} (hη : Real.pi / 2 ≤ η) {w : ℂ} (hn : 2 ≤ ‖w‖)
    (harg : |w.arg| ≤ Real.pi - η) :
    ‖logDeriv Complex.Gamma w - Complex.log w + 1 / (2 * w)‖ ≤ 3 / ‖w‖ ^ 2 := by
  have hre : 0 ≤ w.re := Complex.abs_arg_le_pi_div_two_iff.mp (by linarith)
  exact HardySupport.GammaRightHalfPlane.stirling hre hn

theorem estimate : GammaRightStripBound.StirlingEstimate := by
  refine ⟨3, by norm_num, ?_⟩
  intro w hn harg
  exact sector_bound le_rfl hn harg

end HardyNearZeros.GammaHalfPlaneInput
end
end

/-! ## HardyNearZeros.GammaSectorConsequences -/
section



/-! The full differentiated complex Stirling theorem, with the original
closed sectors and quantifier order. No analytic input is assumed. -/
noncomputable section
namespace HardyNearZeros.GammaSectorConsequences
open HardySupport

theorem exists_estimate : ∀ η : ℝ, 0 < η → η < Real.pi →
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → |s.arg| ≤ Real.pi - η →
      ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ ≤ C / ‖s‖ ^ 2 := by
  intro η hη hηπ
  let κ := GammaSector.separation η
  have hk : 0 < κ := GammaSector.separation_pos hη hηπ
  refine ⟨3 + 2 / κ + 2 / κ ^ 3, by positivity, ?_⟩
  intro s hn harg
  by_cases hre : 0 ≤ s.re
  · apply (GammaRightHalfPlane.stirling hre hn).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg ‖s‖)
    have ha : 0 ≤ 2 / κ := by positivity
    have hb : 0 ≤ 2 / κ ^ 3 := by positivity
    linarith
  · have h := GammaSector.control_of_sector hη hηπ hn harg
    have hb := GammaRay.digamma_stirling h
      (GammaSector.integerComplement_of_re_neg h.slit (lt_of_not_ge hre))
    have hb' : ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ ≤
        (2 / κ + 2 / κ ^ 3) / ‖s‖ ^ 2 := by
      simpa only [GammaSeries.digamma, div_div] using hb
    apply hb'.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg ‖s‖)
    linarith

end HardyNearZeros.GammaSectorConsequences
end
end
