import HardyNearZeros.PaperStatements

/-! Uniformity-sensitive targets for the paper's two numerator propositions.
These are proposition definitions, not additional assumptions or proved facts.
They preserve the uniformity that the older sufficient obligations relaxed.
See the explicit interpretation of fixed parameters in DEPENDENCY_BLUEPRINT.md.
-/
noncomputable section
namespace HardyNearZeros.PaperTargets

/-- Approximation C(c) is independent of epsilon and delta; the slope a(epsilon)
is independent of c. Curvature and the height threshold may depend on c,epsilon. -/
def numerator1 : Prop := RiemannHypothesis →
  ∃ C a : ℝ → ℝ,
    (∀ c : ℝ, 0 < c → c < 1 → 0 < C c) ∧
    (∀ ε : ℝ, 0 < ε → 0 < a ε) ∧
    ∀ c : ℝ, 0 < c → c < 1 → ForSmallPositive (fun ε =>
      ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 2 ≤ T0 ∧
        ∀ T N : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c - ε) → N ≤ T ^ (1 - c) →
          ∀ Z : ZeroSample T, Z.IsComplete → ∃ M : TwiceDifferentiableModel,
            (∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
              ‖firstNumerator Z N c δ - M.value δ‖ ≤
                C c * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2) ∧
            a ε * T * (Real.log T) ^ 2 * resonatorGain N ≤ (M.first 0).im ∧
            (∀ ξ : ℝ, |ξ| ≤ 1 / Real.log T →
              ‖M.second ξ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N))

/-- Approximation C(epsilon) is independent of c and delta. The slope,
curvature constant and threshold may depend on c and epsilon. -/
def numerator2 (χ : ℂ → ℂ) : Prop := GRH →
  ∃ C : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < C ε) ∧
    ∀ c : ℝ, 0 < c → c < 1 → ForSmallPositive (fun ε =>
      ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 2 ≤ T0 ∧
        ∀ T N : ℝ, T0 ≤ T → T ^ ε ≤ N → N ≤ T ^ (c / 4) → N ≤ T ^ (1 - c - ε) →
          ∀ Z : ZeroSample T, Z.IsComplete → ∃ M : TwiceDifferentiableModel,
            (∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
              ‖secondNumerator χ Z N c δ - M.value δ‖ ≤ C ε * T * eulerMass N) ∧
            a * T * Real.log T * resonatorGain N ≤ (M.first 0).im ∧
            (∀ ξ : ℝ, |ξ| ≤ 1 / Real.log T →
              ‖M.second ξ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N))

end HardyNearZeros.PaperTargets
