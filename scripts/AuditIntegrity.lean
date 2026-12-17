import HardyNearZeros

/-! Independent, expanded statement checks for the integrity audit.
These deliberately avoid the project's aliases for the main conclusion,
shift range, growth rate, critical point, and shifted zeta function. -/

example :
    (RiemannHypothesis ∧
      ∀ (q : Nat) [NeZero q] (χ : DirichletCharacter Complex q) (s : Complex),
        0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) →
    ∃ ε0 : Real, 0 < ε0 ∧
      ∀ ε : Real, 0 < ε → ε < ε0 →
        ∃ C : Real, 0 < C ∧ ∃ T0 : Real, 2 ≤ T0 ∧
          ∀ T : Real, T0 ≤ T → ∀ δ : Real,
            (Real.exp (-((1 / Real.sqrt 5 - ε) *
              Real.sqrt (Real.log T / Real.log (Real.log T)))) ≤ |δ| ∧
              |δ| ≤ 1 / (Real.log T * Real.log (Real.log T))) →
            ∃ γ : Real, T ≤ γ ∧ γ ≤ 2 * T ∧
              riemannZeta ((1 / 2 : Complex) + (γ : Complex) * Complex.I) = 0 ∧
              C * |δ| * Real.exp ((1 / Real.sqrt 5 - ε) *
                Real.sqrt (Real.log T / Real.log (Real.log T))) ≤
                ‖riemannZeta ((1 / 2 : Complex) +
                  ((γ + δ : Real) : Complex) * Complex.I)‖ :=
  HardyNearZeros.main

-- Neither sign of the shift has been excluded.
example (ε T δ : Real) :
    HardyNearZeros.AllowedShift ε T (-δ) ↔
      HardyNearZeros.AllowedShift ε T δ := by
  simp only [HardyNearZeros.AllowedShift, abs_neg]

-- The factor used by the proved results is the standard Gamma ratio.
example (s : Complex) :
    HardyNearZeros.chiStandard s =
      (Real.pi : Complex) ^ (s - 1 / 2) *
        Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2) := rfl

#print axioms HardyNearZeros.main
#print axioms HardyNearZeros.analytic_construction
#print axioms HardyNearZeros.canonicalZeroSample_complete
