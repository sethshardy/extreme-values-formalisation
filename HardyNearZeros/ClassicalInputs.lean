import HardyNearZeros.AFEUniformComplete
import HardyNearZeros.PrimeNumberTheoremComplete
import HardyNearZeros.ZetaCountingComplete
import HardyNearZeros.LandauGonekComplete
import HardyNearZeros.CharacterPsiBound
import HardyNearZeros.TitchmarshSecondDerivative
import HardyNearZeros.ZetaReflectionBound
import HardyNearZeros.GammaVerticalConsequences
import HardyNearZeros.GammaSectorConsequences
import HardyNearZeros.ChiStirlingConsequences
import HardyNearZeros.GammaStirlingConsequences

/-! Explicit classical inputs for Milestone A.

Every registered classical result below now has a proved body, with its
original function, range, constants and uniformity visible in the type.
No classical input or paper conclusion remains admitted. The canonical
main theorem retains only GRH as an explicit premise; Milestone B is complete.
The corrected factor chiStandard is named explicitly; no identity with the
printed chi factor is claimed. See docs/DEPENDENCY_BLUEPRINT.md.
-/
noncomputable section

namespace HardyNearZeros.ClassicalInputs
open scoped BigOperators

/-- C01. Uniform relative complex Stirling estimate on each closed sector. -/
theorem complex_stirling : ∀ η : ℝ, 0 < η → η < Real.pi →
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → |s.arg| ≤ Real.pi - η →
      ‖Complex.Gamma s / stirlingMain s - 1‖ ≤ C / ‖s‖ :=
  GammaStirlingConsequences.exists_estimate

/-- C02. Differentiated Stirling estimate; C depends only on the sector. -/
theorem gamma_log_derivative : ∀ η : ℝ, 0 < η → η < Real.pi →
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → |s.arg| ≤ Real.pi - η →
      ‖logDeriv Complex.Gamma s - Complex.log s + 1 / (2 * s)‖ ≤ C / ‖s‖ ^ 2 :=
  GammaSectorConsequences.exists_estimate

/-- C03. The paper's bounded-strip chi asymptotic, for chiStandard explicitly. -/
theorem chi_stirling : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
    |σ| ≤ 2 → 1 ≤ t →
      ‖chiStandard ((σ : ℂ) + (t : ℂ) * Complex.I) / chiMain σ t - 1‖ ≤ C / t :=
  ChiStirlingConsequences.exists_estimate complex_stirling

/-- C04. Riemann--von Mangoldt with complete actual samples and an absolute C. -/
theorem riemann_von_mangoldt : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      |(Z.size : ℝ) - zeroCountingMain T| ≤ C * Real.log (2 * T) :=
  ZetaCountingComplete.riemann_von_mangoldt

/-- Already proved: the local count with actual analytic multiplicity. -/
theorem local_zero_count : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ((∑ z ∈ ZetaLocalZeroCount.zeros T, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤
      C * Real.log |T| := ZetaLocalZeroCount.exists_local_multiplicity_bound

/-- Already proved: a nearby height separated from every actual zero. -/
theorem separated_height : ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 4 ≤ T →
    ∃ t ∈ Set.Ioo (T - 1 / 2) (T + 1 / 2),
      ∀ z : ℂ, riemannZeta z = 0 → c / Real.log T ≤ |t - z.im| :=
  ZetaQuantitativeHeights.exists_log_separated_height

/-- C05. Local partial-fraction estimate, uniform on the stated strip.
The finite sum uses analytic multiplicities, including boundary ordinates. -/
theorem zeta_log_derivative_local : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
    |σ| ≤ 2 → 4 ≤ t →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      riemannZeta s ≠ 0 →
        ‖logDeriv riemannZeta s -
          ∑ z ∈ ZetaLocalZeroCount.zeros t,
            ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log t :=
  GammaVerticalConsequences.exists_local_bound

/-- C06. Gonek's cited Landau formula, exactly the existing explicit statement. -/
theorem landau_gonek : LandauGonekObligation :=
  LandauGonekComplete.landau_gonek

/-- C07. Lemma 3.2: fixed m and sigma0; one C and threshold work for all
sigma, T, r, A, B. The threshold makes the source's large-T convention explicit. -/
theorem stationary_phase : ∀ m : ℕ, ∀ σ0 : ℝ, 0 < σ0 →
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m :=
  StationaryPhaseComplete.exists_estimate

/-- C08. Titchmarsh's approximate functional equation with the explicitly
named standard factor; this is not an assertion about chiPrinted. -/
theorem approximate_functional_equation : ApproximateFunctionalEquationObligation chiStandard :=
  AFEUniformComplete.uniform_afe

def characterPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ positiveIntegersUpTo x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ := by
  classical
  exact if χ = 1 then (x : ℂ) else 0

/-- C09. Classical GRH character-sum estimate. The paper must still derive
its twisted progression formula by partial summation and orthogonality. -/
theorem grh_character_psi : GRH → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 2 ≤ x →
      ‖characterPsi χ x - characterMain χ x‖ ≤
        C * Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2 := by
  intro hGRH
  obtain ⟨C, hC, h⟩ := CharacterPsiBound.uniform_bound hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ χ x hx
  have hmain : characterMain χ x = DirichletGRHAnalytic.principalIndicator χ * (x : ℂ) := by
    classical
    by_cases hχ : χ = 1 <;>
      simp [characterMain, DirichletGRHAnalytic.principalIndicator, hχ]
  simpa only [characterPsi, positiveIntegersUpTo, CharacterPerronApproximation.characterSum,
    hmain] using h q χ x hx

/-- C10. Qualitative PNT, with epsilon chosen before the threshold.
No resonator-specific Rankin or Euler-product conclusion is assumed. -/
theorem prime_number_theorem : ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, 2 ≤ X0 ∧
    ∀ x : ℝ, X0 ≤ x →
      |(∑ n ∈ positiveIntegersUpTo x, ArithmeticFunction.vonMangoldt n) - x| ≤ ε * x :=
  PrimeNumberTheoremComplete.prime_number_theorem

end HardyNearZeros.ClassicalInputs
