import HardyNearZeros.ZetaReflectionBound
import HardyNearZeros.ZeroWindowSplit

/-! Quantitative change in the actual zero sum over nearby upper endpoints.
All samples are complete with their actual analytic multiplicities. -/
noncomputable section

namespace HardyNearZeros.ZeroEndpointError

def powerSum {A B : ℝ} (Z : ComplexZeroSample A B) (x : ℝ) : ℂ :=
  ∑ j, (x : ℂ) ^ Z.zero j

theorem exists_block_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ∀ A B x : ℝ, T - 1 / 2 ≤ A → B ≤ T + 1 / 2 → 1 < x →
      ∀ Z : ComplexZeroSample A B, Z.IsComplete → ‖powerSum Z x‖ ≤ C * x * Real.log |T| := by
  obtain ⟨C, hC, hcount⟩ := ZetaLocalZeroCount.exists_sample_size_bound
  refine ⟨C, hC, ?_⟩
  intro T hT A B x hA hB hx Z hZ
  have hh := mul_le_mul_of_nonneg_right (hcount T hT A B hA hB Z hZ)
    (by linarith : 0 ≤ x)
  exact (ZeroWindowSplit.norm_power_sum_le hx Z).trans (by convert hh using 1 <;> ring)

theorem difference_eq_tail {T U x : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (Z : ComplexZeroSample 0 T) (hZ : Z.IsComplete)
    (W : ComplexZeroSample 0 U) (hW : W.IsComplete)
    (V : ComplexZeroSample T U) (hV : V.IsComplete) :
    powerSum W x - powerSum Z x = powerSum V x := by
  have he := ZeroWindowSplit.sample_sum_split hT hTU W hW Z hZ V hV (fun z => (x : ℂ) ^ z)
  change powerSum W x = powerSum Z x + powerSum V x at he
  rw [he, add_sub_cancel_left]

theorem exists_nearby_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ T U x : ℝ,
    4 ≤ T → |U - T| ≤ 1 / 2 → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
        ∀ W : ComplexZeroSample 0 U, W.IsComplete →
          ‖powerSum Z x - powerSum W x‖ ≤ C * x * Real.log T := by
  obtain ⟨C, hC, hblock⟩ := exists_block_bound
  refine ⟨C, hC, ?_⟩
  intro T U x hT hUT hx Z hZ W hW
  have hTabs : 4 ≤ |T| := by simpa [abs_of_nonneg (by linarith : 0 ≤ T)] using hT
  obtain ⟨hlo, hhi⟩ := abs_le.1 hUT
  by_cases hTU : T ≤ U
  · let V := canonicalComplexZeroSample T U
    have hV := canonicalComplexZeroSample_complete T U
    have he := difference_eq_tail (x := x) (by linarith) hTU Z hZ W hW V hV
    rw [norm_sub_rev, he]
    simpa [abs_of_nonneg (by linarith : 0 ≤ T)] using
      hblock T hTabs T U x (by linarith) (by linarith) hx V hV
  · let V := canonicalComplexZeroSample U T
    have hV := canonicalComplexZeroSample_complete U T
    have he := difference_eq_tail (x := x) (by linarith) (le_of_not_ge hTU) W hW Z hZ V hV
    rw [he]
    simpa [abs_of_nonneg (by linarith : 0 ≤ T)] using
      hblock T hTabs U T x (by linarith) (by linarith) hx V hV

end HardyNearZeros.ZeroEndpointError
