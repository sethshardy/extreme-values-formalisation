import HardyNearZeros.ClassicalInputs
import HardyNearZeros.LandauFixedBottom
import HardyNearZeros.Numerator1ZeroSum
import HardyNearZeros.PaperTargets
import HardyNearZeros.Reduction

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.PaperDeductions -/
section




/-! Paper deductions conditional on the explicitly registered classical inputs.
Only ClassicalInputs may contain admissions. The paper's propositions,
resonator gain and analytic-package construction are not assumed here.
-/
noncomputable section

namespace HardyNearZeros.PaperDeductions

def landauError (T x : ℝ) : ℝ :=
  x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
    Real.log x * min T (x / otherPrimePowerDistance x) +
    Real.log (2 * T) * min T (1 / Real.log x)

/-- Exact half-open interval deduction from the cited Landau--Gonek input.
One absolute constant works before A, B, x and the complete enumeration. -/
theorem landau_interval : ∃ C : ℝ, 0 < C ∧ ∀ A B x : ℝ,
    1 < A → A ≤ B → 1 < x →
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖LandauFixedBottom.correctedSum Z x‖ ≤ C * (landauError A x + landauError B x) := by
  obtain ⟨C, hC, hLG⟩ := ClassicalInputs.landau_gonek
  refine ⟨C, hC, ?_⟩
  intro A B x hA hAB hx Z hZ
  let U := canonicalComplexZeroSample 0 A
  let V := canonicalComplexZeroSample 0 B
  have hU := canonicalComplexZeroSample_complete 0 A
  have hV := canonicalComplexZeroSample_complete 0 B
  have hu := hLG A x hA hx U hU
  have hv := hLG B x (hA.trans_le hAB) hx V hV
  have hsplit := ZeroWindowSplit.sample_sum_split (by linarith : 0 ≤ A) hAB
    V hV U hU Z hZ (fun z => (x : ℂ) ^ z)
  have he : LandauFixedBottom.correctedSum Z x =
      LandauFixedBottom.correctedSum V x - LandauFixedBottom.correctedSum U x := by
    unfold LandauFixedBottom.correctedSum
    rw [hsplit]
    push_cast
    ring
  have hu' : ‖LandauFixedBottom.correctedSum U x‖ ≤ C * landauError A x := by
    simpa only [LandauFixedBottom.correctedSum, sub_zero, landauError] using hu
  have hv' : ‖LandauFixedBottom.correctedSum V x‖ ≤ C * landauError B x := by
    simpa only [LandauFixedBottom.correctedSum, sub_zero, landauError] using hv
  rw [he]
  exact (norm_sub_le _ _).trans (by nlinarith)

/-- The critical-line window used by Proposition 1; RH is an explicit premise.
This is an input application, not the numerator approximation of Proposition 1. -/
theorem critical_window_landau (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 1 < T → 1 < x →
      ∀ Z : ZeroSample T, Z.IsComplete →
        ‖(∑ j, (x : ℂ) ^ criticalPoint (Z.ordinate j)) +
          ((T / (2 * Real.pi) * realVonMangoldt x : ℝ) : ℂ)‖ ≤
            C * (landauError T x + landauError (2 * T) x) := by
  obtain ⟨C, hC, hbound⟩ := landau_interval
  refine ⟨C, hC, ?_⟩
  intro T x hT hx Z hZ
  have hh := hbound T (2 * T) x hT (by linarith) hx
    (Numerator1ZeroSum.toComplex Z) (Numerator1ZeroSum.toComplex_complete hRH Z hZ)
  simpa only [LandauFixedBottom.correctedSum, Numerator1ZeroSum.toComplex,
    show 2 * T - T = T by ring] using hh

/-- The denominator's interval zero-count diagonal, before expanding its
elementary main term. This uses only the registered Riemann--von Mangoldt input. -/
theorem zero_count_interval : ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ,
    2 ≤ A → A ≤ B → ∀ Z : ComplexZeroSample A B, Z.IsComplete →
      |(Z.size : ℝ) - (ClassicalInputs.zeroCountingMain B - ClassicalInputs.zeroCountingMain A)| ≤
        C * (Real.log (2 * A) + Real.log (2 * B)) := by
  obtain ⟨C, hC, hcount⟩ := ClassicalInputs.riemann_von_mangoldt
  refine ⟨C, hC, ?_⟩
  intro A B hA hAB Z hZ
  let U := canonicalComplexZeroSample 0 A
  let V := canonicalComplexZeroSample 0 B
  have hU := canonicalComplexZeroSample_complete 0 A
  have hV := canonicalComplexZeroSample_complete 0 B
  have hu := hcount A hA U hU
  have hv := hcount B (hA.trans hAB) V hV
  have hs := ZeroWindowSplit.sample_sum_split (by linarith : 0 ≤ A) hAB
    V hV U hU Z hZ (fun _ => (1 : ℕ))
  have hs' : V.size = U.size + Z.size := by simpa using hs
  have hsr : (V.size : ℝ) = (U.size : ℝ) + (Z.size : ℝ) := by exact_mod_cast hs'
  have he : (Z.size : ℝ) - (ClassicalInputs.zeroCountingMain B - ClassicalInputs.zeroCountingMain A) =
      ((V.size : ℝ) - ClassicalInputs.zeroCountingMain B) -
        ((U.size : ℝ) - ClassicalInputs.zeroCountingMain A) := by linarith
  rw [he]
  exact (abs_sub _ _).trans (by nlinarith)

theorem critical_window_zero_count (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ Z : ZeroSample T, Z.IsComplete →
        |(Z.size : ℝ) - (ClassicalInputs.zeroCountingMain (2 * T) - ClassicalInputs.zeroCountingMain T)| ≤
          C * (Real.log (2 * T) + Real.log (2 * (2 * T))) := by
  obtain ⟨C, hC, hbound⟩ := zero_count_interval
  refine ⟨C, hC, ?_⟩
  intro T hT Z hZ
  exact hbound T (2 * T) hT (by linarith) (Numerator1ZeroSum.toComplex Z)
    (Numerator1ZeroSum.toComplex_complete hRH Z hZ)

end HardyNearZeros.PaperDeductions
end
end

/-! ## HardyNearZeros.ConditionalPaper -/
section





/-! Entry point for the blueprint-first conditional branch.

This branch is intentionally separate from the admission-free supporting
subset. Importing this file is not evidence that Milestone A is complete:
the paper's propositions and AnalyticConstruction are still unproved.
Per-declaration admission dependencies are in blueprint-status.json.
-/
end
