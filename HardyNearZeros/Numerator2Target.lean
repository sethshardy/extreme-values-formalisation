import HardyNearZeros.PaperTargets

/-! The latest upload strengthens P2's slope from log(T) to log(T)^2.
The previous target remains unchanged, with the implication proved below. -/
noncomputable section
namespace HardyNearZeros.Numerator2Target

def logSquared (χ : ℂ → ℂ) : Prop := GRH →
  ∃ C : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < C ε) ∧
    ∀ c : ℝ, 0 < c → c < 1 → ForSmallPositive (fun ε =>
      ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 2 ≤ T0 ∧
        ∀ T N : ℝ, T0 ≤ T → T ^ ε ≤ N → N ≤ T ^ (c / 4) → N ≤ T ^ (1 - c - ε) →
          ∀ Z : ZeroSample T, Z.IsComplete → ∃ M : TwiceDifferentiableModel,
            (∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
              ‖secondNumerator χ Z N c δ - M.value δ‖ ≤ C ε * T * eulerMass N) ∧
            a * T * (Real.log T) ^ 2 * resonatorGain N ≤ (M.first 0).im ∧
            (∀ ξ : ℝ, |ξ| ≤ 1 / Real.log T →
              ‖M.second ξ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N))

theorem implies_previous (χ : ℂ → ℂ) (h : logSquared χ) : PaperTargets.numerator2 χ := by
  intro hGRH
  obtain ⟨C, hC, hc⟩ := h hGRH
  refine ⟨C, hC, ?_⟩
  intro c hc0 hc1
  obtain ⟨ε0, hε0, he⟩ := hc c hc0 hc1
  refine ⟨ε0, hε0, ?_⟩
  intro ε hε hεsmall
  obtain ⟨a, ha, B, hB, T0, hT0, hb⟩ := he ε hε hεsmall
  refine ⟨a, ha, B, hB, max T0 (Real.exp 1), hT0.trans (le_max_left _ _), ?_⟩
  intro T N hT hN hNc hNT Z hZ
  obtain ⟨M, happ, hslope, hcurv⟩ := hb T N ((le_max_left _ _).trans hT) hN hNc hNT Z hZ
  have hTpos : 0 < T := by linarith [(le_max_left T0 (Real.exp 1)).trans hT]
  have hlog : 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((le_max_right T0 (Real.exp 1)).trans hT)
  have hgain := resonatorGain_nonneg N
  refine ⟨M, happ, ?_, hcurv⟩
  have hh := mul_le_mul_of_nonneg_left (show Real.log T ≤ (Real.log T) ^ 2 by nlinarith)
    (mul_nonneg (mul_nonneg ha.le hTpos.le) hgain)
  calc
    _ ≤ a * T * (Real.log T) ^ 2 * resonatorGain N := by convert hh using 1 <;> ring
    _ ≤ _ := hslope

end HardyNearZeros.Numerator2Target
