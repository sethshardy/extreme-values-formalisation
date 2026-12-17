import HardyNearZeros.DenominatorUniformError
import HardyNearZeros.DenominatorUniformError

/-! The exact Proposition 3 denominator asymptotic, with RH as its only
explicit premise. Classical admitted dependencies are C04, C06 and C11. -/
noncomputable section
open Filter
namespace HardyNearZeros.DenominatorProposition

theorem eventually_uniform (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ N δ : ℝ, Real.log T < N → N ≤ Real.sqrt T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      |Z.denominator N δ - (T / (2 * Real.pi)) * Real.log T * eulerMass N| ≤
        ε * ((T / (2 * Real.pi)) * Real.log T * eulerMass N) := by
  obtain ⟨E, hE, hOff⟩ := DenominatorOffDiagonal.uniform_off_diagonal hRH
  obtain ⟨Tz, hTz, hdiag⟩ := ZeroCountAsymptotic.diagonal_relative_error hRH (ε / 4) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (DenominatorCompletion.eventually_mass_relative (show 0 < ε / 4 by positivity))
  have henv := Numerator2HeightBounds.eventually_envelope_small (show 0 < ε / (8 * Real.pi) by positivity)
  have hlength := DenominatorUniformError.eventually_length_error (show 0 < ε / (8 * Real.pi * E) by positivity)
  filter_upwards [eventually_ge_atTop (8 : ℝ), eventually_ge_atTop Tz,
    Real.tendsto_log_atTop.eventually_ge_atTop (max N0 (Real.exp (Real.exp 1))), henv, hlength] with T hT hTzT hlogT henvT hlengthT
  intro N δ hN hNT Z hZ
  have hT0 : 0 ≤ T := by linarith
  have hNlarge : Real.exp (Real.exp 1) ≤ N := ((le_max_right _ _).trans hlogT).trans hN.le
  have hNpos : 0 < N := (Real.exp_pos _).trans_le hNlarge
  have hN1 : 1 ≤ N := by
    have hh := Real.add_one_le_exp (Real.exp 1)
    linarith [Real.exp_pos (1 : ℝ)]
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hNsT : N ≤ T := hNT.trans (by nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T] : Real.sqrt T ≤ T)
  have henvN := henvT N hNlarge hNsT
  have hlen := hlengthT N hN hNT
  have hmass := hN0 N (((le_max_left _ _).trans hlogT).trans hN.le)
  let H : ℝ := T / (2 * Real.pi) * Real.log T
  have hH : 0 ≤ H := mul_nonneg (by positivity) hlog
  have henvPart : T * Numerator2PrimeWeights.envelope N * eulerMass N ≤ (ε / 4) * (H * eulerMass N) := by
    have hh := mul_le_mul_of_nonneg_right henvN (mul_nonneg hT0 (eulerMass_pos N).le)
    convert hh using 1 <;> dsimp [H] <;> field_simp <;> ring
  have hlengthPart : E * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 ≤ (ε / 4) * (H * eulerMass N) := by
    have hh := mul_le_mul_of_nonneg_left hlen (mul_nonneg hE.le hlog)
    convert hh using 1 <;> dsimp [H] <;> field_simp [hE.ne', Real.pi_ne_zero] <;> ring
  have hoff : |Z.denominator N δ - (Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N| ≤
      (ε / 2) * (H * eulerMass N) := by
    have hh := (hOff T N δ hT hN1 hNT Z hZ).trans (add_le_add henvPart hlengthPart)
    convert hh using 1 <;> ring
  have hdiagP : |(Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N - H * ZeroCountAsymptotic.truncatedMass N| ≤
      (ε / 4) * (H * eulerMass N) := by
    exact (hdiag T N hTzT Z hZ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (DenominatorCompletion.mass_le hNpos) hH) (by positivity))
  have hcompletion : |H * ZeroCountAsymptotic.truncatedMass N - H * eulerMass N| ≤ (ε / 4) * (H * eulerMass N) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hH]
    have hh := mul_le_mul_of_nonneg_left hmass hH
    convert hh using 1 <;> ring
  have he : Z.denominator N δ - H * eulerMass N =
      (Z.denominator N δ - (Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N) +
      ((Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N - H * ZeroCountAsymptotic.truncatedMass N) +
      (H * ZeroCountAsymptotic.truncatedMass N - H * eulerMass N) := by ring
  change |Z.denominator N δ - H * eulerMass N| ≤ ε * (H * eulerMass N)
  rw [he]
  calc
    _ ≤ |Z.denominator N δ - (Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N| +
        |(Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N - H * ZeroCountAsymptotic.truncatedMass N| +
        |H * ZeroCountAsymptotic.truncatedMass N - H * eulerMass N| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ _ := by nlinarith [hoff, hdiagP, hcompletion]

theorem proposition3 : DenominatorObligation := by
  intro hRH ε hε
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (eventually_uniform hRH hε)
  refine ⟨max 2 T0, le_max_left _ _, ?_⟩
  intro T N δ hT hN hNT Z hZ
  exact hT0 T ((le_max_right _ _).trans hT) N δ hN hNT Z hZ

end HardyNearZeros.DenominatorProposition
