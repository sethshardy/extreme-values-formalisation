import HardyNearZeros.AnalyticAssembly

/-! MainClaim with the exact, unproved Zeros Result 2 explicit. The remaining
admitted dependencies are the registered classical C04, C06, C08, C09, C11. -/
namespace HardyNearZeros

theorem main_of_zeros_result2 (hZ2 : TwistedZerosObligation chiStandard) : MainClaim :=
  main_from_analytic_construction (AnalyticAssembly.construction hZ2)

end HardyNearZeros
