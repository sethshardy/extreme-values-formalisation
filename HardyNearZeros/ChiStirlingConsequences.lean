import HardyNearZeros.ChiStirlingLargeHeight
import HardyNearZeros.TwistedZerosWeight

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ChiStirlingCompact -/
section



/-! Admission-free extension of a chi relative-error estimate over bounded heights. -/
noncomputable section
namespace HardyNearZeros.ChiStirlingCompact
open Complex Set ClassicalInputs ChiStirlingModel HardySupport.StirlingLog

theorem main_continuousAt {p : ℝ × ℝ} (ht : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => chiMain q.1 q.2) p := by
  have hb : 0 < p.2 / (2 * Real.pi) := by positivity
  have hp : 0 < p.2 / (2 * Real.pi * Real.exp 1) := by positivity
  have hb0 := hb.ne'
  have hp0 := hp.ne'
  have hr : ContinuousAt (fun q : ℝ × ℝ => (q.2 / (2 * Real.pi)) ^ (1 / 2 - q.1)) p :=
    (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => q.2 / (2 * Real.pi)) p).rpow
      (by fun_prop) (Or.inl hb0)
  have ha := Complex.continuous_ofReal.continuousAt.comp hr
  have hl : ContinuousAt (fun q : ℝ × ℝ => Real.log (q.2 / (2 * Real.pi * Real.exp 1))) p :=
    (continuous_snd.continuousAt.div_const (2 * Real.pi * Real.exp 1)).log hp0
  have hlc := Complex.continuous_ofReal.continuousAt.comp hl
  have htime : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt
  have hphase : ContinuousAt (fun q : ℝ × ℝ =>
      -I * (q.2 : ℂ) * (Real.log (q.2 / (2 * Real.pi * Real.exp 1)) : ℂ)) p :=
    (continuousAt_const.mul htime).mul hlc
  unfold chiMain
  exact (continuousAt_const.mul ha).mul (Complex.continuous_exp.continuousAt.comp hphase)

theorem error_continuousAt {p : ℝ × ℝ} (ht : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => chiStandard (point q.1 q.2) / chiMain q.1 q.2 - 1) p := by
  have hs : 0 < (point p.1 p.2).im := by simpa [point] using ht
  have hc := (TwistedZerosWeight.chi_differentiableAt hs).continuousAt
  have hpoint : ContinuousAt (fun q : ℝ × ℝ => point q.1 q.2) p := by unfold point; fun_prop
  have hc' : ContinuousAt (fun q : ℝ × ℝ => chiStandard (point q.1 q.2)) p :=
    ContinuousAt.comp (g := chiStandard) (f := fun q : ℝ × ℝ => point q.1 q.2) hc hpoint
  exact (hc'.div (main_continuousAt ht) (main_ne_zero p.1 ht)).sub continuousAt_const

theorem exists_bound (U : ℝ) (hU : 1 ≤ U) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ t : ℝ, |σ| ≤ 2 → 1 ≤ t → t ≤ U →
      ‖chiStandard (point σ t) / chiMain σ t - 1‖ ≤ K / t := by
  have hcompact : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (1 : ℝ) U) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => chiStandard (point p.1 p.2) / chiMain p.1 p.2 - 1)
      (Icc (-2 : ℝ) 2 ×ˢ Icc (1 : ℝ) U) := by
    intro p hp
    exact (error_continuousAt (by linarith [hp.2.1] : 0 < p.2)).continuousWithinAt
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hc
  refine ⟨U * (|M| + 1), by positivity, ?_⟩
  intro σ t hσ ht htu
  have ht0 : 0 < t := by linarith
  have hm := hM (σ, t) ⟨abs_le.mp hσ, ⟨ht, htu⟩⟩
  have hm' : ‖chiStandard (point σ t) / chiMain σ t - 1‖ ≤ |M| + 1 :=
    hm.trans (by linarith [le_abs_self M])
  apply (le_div_iff₀ ht0).mpr
  calc
    _ ≤ (|M| + 1) * t := mul_le_mul_of_nonneg_right hm' ht0.le
    _ ≤ (|M| + 1) * U := mul_le_mul_of_nonneg_left htu (by positivity)
    _ = _ := mul_comm _ _

end HardyNearZeros.ChiStirlingCompact
end
end

/-! ## HardyNearZeros.ChiStirlingConsequences -/
section



/-! The full original C03 statement follows from the explicit classical C01 input. -/
noncomputable section
namespace HardyNearZeros.ChiStirlingConsequences
open ClassicalInputs HardySupport.StirlingLog

theorem exists_estimate (hΓ : ComplexStirlingEstimate) : ChiStirlingEstimate := by
  obtain ⟨K, hK, T0, hT0, hlarge⟩ := ChiStirlingLargeHeight.exists_bound hΓ
  obtain ⟨B, hB, hbounded⟩ := ChiStirlingCompact.exists_bound T0 (by linarith)
  refine ⟨K + B, by positivity, ?_⟩
  intro σ t hσ ht
  have ht0 : 0 < t := by linarith
  by_cases h : T0 ≤ t
  · exact (hlarge σ t hσ h).trans (div_le_div_of_nonneg_right (by linarith) ht0.le)
  · exact (hbounded σ t hσ ht (le_of_lt (lt_of_not_ge h))).trans
      (div_le_div_of_nonneg_right (by linarith) ht0.le)

end HardyNearZeros.ChiStirlingConsequences
end
end
