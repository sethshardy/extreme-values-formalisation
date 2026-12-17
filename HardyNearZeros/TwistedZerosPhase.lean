import HardyNearZeros.Numerator2EndpointAtoms
import HardyNearZeros.ZeroSubwindows
import HardyNearZeros.LandauConjugate

/-! Zeros Result 2 is an explicit hypothesis in this module. Its conversion
to the unit-modulus phase on the actual sample introduces no admission. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.TwistedZerosPhase
open ResonatorExpansion ZeroSampleSums

theorem criticalPoint_shift (t δ : ℝ) :
    criticalPoint t + (δ : ℂ) * Complex.I = criticalPoint (t + δ) := by
  unfold criticalPoint
  push_cast
  ring

theorem interval_formula (χ : ℂ → ℂ) (hZ2 : TwistedZerosObligation χ)
    (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ T A B x δ : ℝ, 2 ≤ T → |δ| ≤ 1 / Real.log T →
      T ≤ A → A ≤ B → B ≤ 2 * T → 1 / (50 * T) ≤ x → x ≤ T / 50 →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖ZeroSubwindows.intervalSum Z A B
          (fun t => χ (criticalPoint (t + δ)) * wave x (t + δ)) +
        (Real.sqrt x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤
        C * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2) / Real.sqrt x := by
  obtain ⟨C, hC, hz⟩ := hZ2
  refine ⟨C, hC, ?_⟩
  intro T A B x δ hT hδ hTA hAB hBT hxlo hxhi Z hZ
  have hT0 : 0 < T := by linarith
  have hx : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hxlo
  have hs : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  let W := canonicalComplexZeroSample A B
  have hW := canonicalComplexZeroSample_complete A B
  have hb := hz T A B x δ hT hδ (by linarith) hAB (by linarith) hxlo hxhi W hW
  have he : (∑ j, χ (W.zero j + (δ : ℂ) * Complex.I) *
      (x : ℂ) ^ (W.zero j + (δ : ℂ) * Complex.I)) =
      (Real.sqrt x : ℂ) * ∑ j, χ (criticalPoint ((W.zero j).im + δ)) *
        wave x ((W.zero j).im + δ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hcrit := Numerator1ZeroSum.criticalPoint_eq_of_RH hRH
      (W.re_pos j) (W.re_lt_one j) (W.isZero j)
    rw [← hcrit, criticalPoint_shift, critical_power hx]
    simp only [criticalPoint_im]
    ring
  have hw : (∑ j, χ (criticalPoint ((W.zero j).im + δ)) * wave x ((W.zero j).im + δ)) =
      ZeroSubwindows.intervalSum Z A B
        (fun t => χ (criticalPoint (t + δ)) * wave x (t + δ)) := by
    rw [ZeroSubwindows.interval_sum_eq hRH Z hZ hTA hBT]
    simpa only [nsmul_eq_mul] using complex_sum W hW
      (fun z => χ (criticalPoint (z.im + δ)) * wave x (z.im + δ))
  have hid : ZeroSubwindows.intervalSum Z A B
      (fun t => χ (criticalPoint (t + δ)) * wave x (t + δ)) +
        (Real.sqrt x : ℂ) * twistedPrimeIntervalSum A B x δ =
      ((∑ j, χ (W.zero j + (δ : ℂ) * Complex.I) *
        (x : ℂ) ^ (W.zero j + (δ : ℂ) * Complex.I)) +
          (x : ℂ) * twistedPrimeIntervalSum A B x δ) / (Real.sqrt x : ℂ) := by
    rw [he, hw]
    have hh : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
      exact_mod_cast Real.sq_sqrt hx.le
    field_simp
    rw [← hh]
    ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg x)

theorem shifted_interval (χ : ℂ → ℂ) {T : ℝ} (Z : ZeroSample T) (A B x δ : ℝ) :
    wave x δ * ZeroSubwindows.intervalSum Z A B
        (fun t => χ (criticalPoint (t + δ)) * wave x t) =
      ZeroSubwindows.intervalSum Z A B
        (fun t => χ (criticalPoint (t + δ)) * wave x (t + δ)) := by
  unfold ZeroSubwindows.intervalSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [wave_add]
  ring

end HardyNearZeros.TwistedZerosPhase
