import HardyNearZeros.Numerator2FinalError
import HardyNearZeros.Numerator2Target

/-! The exact strengthened and original Proposition 2 targets, conditional
on the paper's exact Zeros Result 2. Classical dependencies are C09 and C11. -/
noncomputable section
open Filter
namespace HardyNearZeros.Numerator2Proposition

theorem proposition2 (hZ2 : TwistedZerosObligation chiStandard) : Numerator2Target.logSquared chiStandard := by
  intro hGRH
  obtain ⟨E1, E2, hE1, hE2, hb⟩ := Numerator2ErrorHeight.uniform_candidate_estimates hZ2 hGRH
  refine ⟨Numerator2FinalError.constant E1 E2, (fun ε hε => Numerator2FinalError.constant_pos hE1 hE2 hε), ?_⟩
  intro c hc hc1
  refine ⟨1, by norm_num, ?_⟩
  intro ε hε hε1
  obtain ⟨a, ha, B, hB, T1, hT1, hm⟩ := hb c hc hc1 ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (Numerator2FinalError.eventually_bound hE1.le hE2.le hε)
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hε).eventually_ge_atTop N0)
  refine ⟨a, ha, B, hB, max T1 T2, le_trans (by linarith : 2 ≤ T1) (le_max_left _ _), ?_⟩
  intro T N hT hN hNc hNr Z hZ
  obtain ⟨happ, hslope, hcurv⟩ := hm T N ((le_max_left T1 T2).trans hT) hN hNc hNr Z hZ
  obtain ⟨hσ, herr⟩ := hN0 N ((hT2 T ((le_max_right T1 T2).trans hT)).trans hN)
  refine ⟨Numerator2Candidate.model N T c, ?_, hslope, hcurv⟩
  intro δ hδ
  have hT0 : 0 ≤ T := by linarith [(le_max_left T1 T2).trans hT]
  have hh := mul_le_mul_of_nonneg_left herr (mul_nonneg hT0 (eulerMass_pos N).le)
  calc
    _ ≤ T * eulerMass N * Numerator2ErrorHeight.value E1 E2 ε N (Numerator2PrimeParameters.sigma N) := happ δ hδ _ hσ
    _ ≤ T * eulerMass N * Numerator2FinalError.constant E1 E2 ε := hh
    _ = _ := by ring

theorem proposition2_previous (hZ2 : TwistedZerosObligation chiStandard) : PaperTargets.numerator2 chiStandard :=
  Numerator2Target.implies_previous chiStandard (proposition2 hZ2)

end HardyNearZeros.Numerator2Proposition
