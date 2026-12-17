import HardyNearZeros.Numerator1BelowIdentity
import HardyNearZeros.Numerator1AboveIdentity
import HardyNearZeros.Numerator1Ranges
import HardyNearZeros.Numerator1BelowIdentity
import HardyNearZeros.PaperTargets

/-! Proposition 1 with the manuscript's full constant uniformity. The
finite main-term identities are proved here; the only admitted dependency
in the final approximation is the registered C06 Landau--Gonek input. -/
noncomputable section
namespace HardyNearZeros.Numerator1Proposition

theorem rawMain_eq_model {T N c : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N) (hc : 0 < c)
    (hbulk : N ≤ Numerator1Diagonal.bulkCutoff T c) (Z : ZeroSample T) (δ : ℝ) :
    Numerator1Landau.rawMain Z N c δ = (Numerator1CandidateModel.model Z N c).value δ := by
  rw [Numerator1MainSplit.rawMain_split hT hN hc.le hbulk,
    Numerator1BelowIdentity.below_eq_candidate hT hN hc,
    Numerator1AboveIdentity.above_eq_candidate hT hN hc hbulk]
  simp only [Numerator1CandidateModel.model, Numerator1Correction.combined, add_assoc]

theorem proposition1 : PaperTargets.numerator1 := by
  intro hRH
  obtain ⟨A, hA, happ⟩ := Numerator1RawApproximation.uniform_raw_approximation hRH
  refine ⟨fun _ => A, fun ε => ε ^ 2 / (256 * Real.pi),
    (fun c hc hc1 => hA), (fun ε hε => by positivity), ?_⟩
  intro c hc hc1
  refine ⟨1, by norm_num, ?_⟩
  intro ε hε hε1
  obtain ⟨Td, hTd, hderiv⟩ := Numerator1CandidateModel.uniform_model_derivative_bounds hc hc1.le hε
  let E := Real.exp (c * Real.log (2 * Real.pi) / ε)
  let T0 := max 4 (max Td E)
  refine ⟨185, by norm_num, T0, ?_, ?_⟩
  · exact (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_left _ _)
  intro T N hT hN hNε hNT Z hZ
  have hT4 : 4 ≤ T := (le_max_left 4 (max Td E)).trans hT
  have hTdT : Td ≤ T := ((le_max_left Td E).trans (le_max_right 4 (max Td E))).trans hT
  have hET : E ≤ T := ((le_max_right Td E).trans (le_max_right 4 (max Td E))).trans hT
  have hbulk : N ≤ Numerator1Diagonal.bulkCutoff T c :=
    hNε.trans (Numerator1Diagonal.bulk_threshold (by linarith) hε hET)
  obtain ⟨hslope, hcurv⟩ := hderiv T N hTdT hN hNε Z
  refine ⟨Numerator1CandidateModel.model Z N c, ?_, hslope, ?_⟩
  · intro δ hδ
    rw [← rawMain_eq_model (by linarith) (by linarith) hc hbulk]
    exact happ T c ε N δ hT4 hc hc1 hε hN hNε hNT Z hZ
  · intro ξ hξ
    exact hcurv ξ

end HardyNearZeros.Numerator1Proposition
