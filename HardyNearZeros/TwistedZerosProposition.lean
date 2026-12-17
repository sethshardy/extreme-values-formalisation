import HardyNearZeros.TwistedZerosBoundedHeight

/-! Zeros Result 2 with the original T>=2 range and all original parameters.
The large-height proof uses the registered C02/C03/C05/C07 inputs; the
bounded-height extension is admission-free. There is no Z2 premise. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosProposition
open TwistedZerosWeight

theorem zeros_result2 : TwistedZerosObligation chiStandard := by
  obtain ⟨L, hL, T0, hT0, hl⟩ := TwistedZerosLargeHeight.exists_uniform_large_height
  obtain ⟨B0, hB0, hb⟩ := TwistedZerosBoundedHeight.exists_bounded_height_bound T0 hT0
  refine ⟨L + B0, by positivity, ?_⟩
  intro T A B x δ hT hδ hA hAB hB hx hxT Z hZ
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have he : 0 ≤ x * Real.log T + Real.sqrt T * (Real.log T) ^ 2 := by positivity
  change ‖zeroSum Z x δ + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ _
  by_cases hlarge : T0 ≤ T
  · have hh := hl T A B x δ hlarge hA hAB hB hx hxT hδ Z hZ
    nlinarith only [hh, mul_nonneg hB0.le he]
  · have hh := hb T A B x δ hT (le_of_not_ge hlarge) hA hAB hB hx hxT hδ Z hZ
    nlinarith only [hh, mul_nonneg hL.le he]

end HardyNearZeros.TwistedZerosProposition
