import HardyNearZeros.Numerator2Expansion
import HardyNearZeros.AFEErrorBound
import HardyNearZeros.LandauConjugate
import HardyNearZeros.Numerator1EndpointBound

/-! Equality endpoints in the actual P2 zero sum. The chi twist has unit
norm on the critical line, so the proved local multiplicity bound controls
these atoms uniformly in the shift, without Zeros Result 2. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2EndpointAtoms
open ResonatorExpansion Numerator2Expansion

def openNumerator (χ : ℂ → ℂ) {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      (Numerator1Expansion.coefficient N m n k : ℂ) * wave (ratio m n k) δ *
        ZeroSubwindows.intervalSum Z (max T (Numerator1Expansion.cutoffHeight (1 - c) k)) (2 * T)
          (fun t => χ (criticalPoint (t + δ)) * wave (ratio m n k) t)

def endpointCorrection (χ : ℂ → ℂ) {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      (Numerator1Expansion.coefficient N m n k : ℂ) * wave (ratio m n k) δ *
        ZeroSubwindows.pointSum Z (Numerator1Expansion.cutoffHeight (1 - c) k)
          (fun t => χ (criticalPoint (t + δ)) * wave (ratio m n k) t)

theorem secondNumerator_split (χ : ℂ → ℂ) {T c : ℝ} (hT : 0 ≤ T) (hc1 : c < 1)
    (Z : ZeroSample T) (N δ : ℝ) :
    secondNumerator χ Z N c δ = openNumerator χ Z N c δ + endpointCorrection χ Z N c δ := by
  rw [secondNumerator_expansion χ hT hc1.le]
  simp only [cutoffSum_endpoint_split χ hT hc1, openNumerator, endpointCorrection,
    mul_add, Finset.sum_add_distrib]

theorem point_twist_factor (χ : ℂ → ℂ) {T : ℝ} (Z : ZeroSample T) (A δ x : ℝ) :
    ZeroSubwindows.pointSum Z A (fun t => χ (criticalPoint (t + δ)) * wave x t) =
      χ (criticalPoint (A + δ)) * ZeroSubwindows.pointSum Z A (wave x) := by
  classical
  unfold ZeroSubwindows.pointSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem twisted_point_bound : ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ A δ x : ℝ, ∀ Z : ZeroSample T, Z.IsComplete →
      ‖ZeroSubwindows.pointSum Z A (fun t => chiStandard (criticalPoint (t + δ)) * wave x t)‖ ≤
        D * Real.log (2 * T) := by
  obtain ⟨D, hD, hbound⟩ := LandauPhases.point_phase_bound
  refine ⟨D, hD, ?_⟩
  intro T hT A δ x Z hZ
  rw [point_twist_factor, norm_mul, WeightedAFE.chi_norm_critical, one_mul]
  by_cases hA : A ≤ 2 * T
  · exact hbound T A hT hA Z hZ x
  · rw [ZeroSubwindows.point_sum_zero Z (Or.inr (lt_of_not_ge hA)), norm_zero]
    exact mul_nonneg hD.le (Real.log_nonneg (by linarith))

theorem exists_endpoint_bound : ∃ D : ℝ, 0 < D ∧ ∀ T N c δ : ℝ,
    4 ≤ T → c < 1 → ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - openNumerator chiStandard Z N c δ‖ ≤
        D * Real.log (2 * T) * Numerator1EndpointBound.coefficientMass N
          (Numerator1Expansion.upperCutoff T (1 - c)) := by
  obtain ⟨D, hD, hpoint⟩ := twisted_point_bound
  refine ⟨D, hD, ?_⟩
  intro T N c δ hT hc Z hZ
  rw [secondNumerator_split chiStandard (by linarith) hc, add_sub_cancel_left]
  have hsum : ‖endpointCorrection chiStandard Z N c δ‖ ≤
      ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          Numerator1Expansion.coefficient N m n k * (D * Real.log (2 * T)) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro m hm
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro n hn
    have hw := Numerator1EndpointBound.coefficient_nonneg N m n k
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, wave_norm, mul_one]
    exact mul_le_mul_of_nonneg_left
      (hpoint T hT (Numerator1Expansion.cutoffHeight (1 - c) k) δ (ratio m n k) Z hZ) hw
  apply hsum.trans
  simp only [Numerator1EndpointBound.coefficientMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro n hn
  exact le_of_eq (mul_comm _ _)

theorem endpoint_error_paper_scale : ∃ D : ℝ, 0 < D ∧ ∀ T N c δ : ℝ,
    4 ≤ T → 1 ≤ N → c < 1 → N ≤ T ^ c → ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - openNumerator chiStandard Z N c δ‖ ≤
        D * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := exists_endpoint_bound
  refine ⟨2 * D, by positivity, ?_⟩
  intro T N c δ hT hN hc hNT Z hZ
  have hrange : N ≤ T ^ (1 - (1 - c)) := by simpa only [sub_sub_cancel] using hNT
  exact (hbound T N c δ hT hc Z hZ).trans
    (Numerator1EndpointBound.endpoint_error_le hT hN (by linarith : 0 ≤ 1 - c) hrange hD.le)

end HardyNearZeros.Numerator2EndpointAtoms
