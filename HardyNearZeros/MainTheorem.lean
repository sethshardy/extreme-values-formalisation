import HardyNearZeros.MainConditional
import HardyNearZeros.Numerator2Proposition
import HardyNearZeros.TwistedZerosProposition

/-! Milestone A: the exact paper conclusions without a Z2 premise.
Only registered classical inputs are admitted. Milestone B remains open. -/
namespace HardyNearZeros

theorem analytic_construction : AnalyticConstruction :=
  AnalyticAssembly.construction TwistedZerosProposition.zeros_result2

theorem proposition2 : Numerator2Target.logSquared chiStandard :=
  Numerator2Proposition.proposition2 TwistedZerosProposition.zeros_result2

theorem proposition2_previous : PaperTargets.numerator2 chiStandard :=
  Numerator2Proposition.proposition2_previous TwistedZerosProposition.zeros_result2

theorem main : MainClaim :=
  main_of_zeros_result2 TwistedZerosProposition.zeros_result2

end HardyNearZeros
