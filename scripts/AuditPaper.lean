import HardyNearZeros
import HardyNearZeros.TitchmarshSecondDerivative

/-! Reader audit, in paper order. This file introduces no assumptions.
See docs/PAPER_GUIDE.md for statements, manuscript labels and proof routes. -/

set_option maxRecDepth 4096

-- Main theorem: extreme values near zeros.
#check (HardyNearZeros.main : HardyNearZeros.GRH → HardyNearZeros.MainConclusion)
#print axioms HardyNearZeros.main

-- Propositions 1, 2 and 3. Proposition 2 is the latest log-squared target.
#check (HardyNearZeros.Numerator1Proposition.proposition1 : HardyNearZeros.PaperTargets.numerator1)
#check (HardyNearZeros.proposition2 : HardyNearZeros.Numerator2Target.logSquared HardyNearZeros.chiStandard)
#check (HardyNearZeros.DenominatorProposition.proposition3 : HardyNearZeros.DenominatorObligation)
#print axioms HardyNearZeros.Numerator1Proposition.proposition1
#print axioms HardyNearZeros.proposition2
#print axioms HardyNearZeros.DenominatorProposition.proposition3

-- Zeros Result 1: Landau--Gonek. Zeros Result 2: shifted chi-twisted formula.
#check (HardyNearZeros.ClassicalInputs.landau_gonek : HardyNearZeros.LandauGonekObligation)
#check (HardyNearZeros.TwistedZerosProposition.zeros_result2 :
  HardyNearZeros.TwistedZerosObligation HardyNearZeros.chiStandard)
#print axioms HardyNearZeros.ClassicalInputs.landau_gonek
#print axioms HardyNearZeros.TwistedZerosProposition.zeros_result2

-- Prime Number Result 1 and the final Euler-product gain.
#check (HardyNearZeros.PrimeProgression.primes_in_progressions : HardyNearZeros.PrimeProgressionObligation)
#check (HardyNearZeros.EulerGainProposition.euler_gain : HardyNearZeros.EulerGainObligation)
#print axioms HardyNearZeros.PrimeProgression.primes_in_progressions
#print axioms HardyNearZeros.EulerGainProposition.euler_gain

-- Classical results, including the full uniform AFE.
#print axioms HardyNearZeros.ClassicalInputs.complex_stirling
#print axioms HardyNearZeros.ClassicalInputs.gamma_log_derivative
#print axioms HardyNearZeros.ClassicalInputs.chi_stirling
#print axioms HardyNearZeros.ClassicalInputs.riemann_von_mangoldt
#print axioms HardyNearZeros.ClassicalInputs.local_zero_count
#print axioms HardyNearZeros.ClassicalInputs.separated_height
#print axioms HardyNearZeros.ClassicalInputs.zeta_log_derivative_local
#print axioms HardyNearZeros.ClassicalInputs.stationary_phase
#check (HardyNearZeros.ClassicalInputs.approximate_functional_equation :
  HardyNearZeros.ApproximateFunctionalEquationObligation HardyNearZeros.chiStandard)
#print axioms HardyNearZeros.ClassicalInputs.approximate_functional_equation
#print axioms HardyNearZeros.ClassicalInputs.grh_character_psi
#print axioms HardyNearZeros.ClassicalInputs.prime_number_theorem
#print axioms HardyNearZeros.ClassicalInputs.weighted_mertens

-- The AFE bridge uses the documented coarser error, not the sharper paper claim.
#print axioms HardyNearZeros.AFEErrorBound.balanced_numerator_decomposition
#print axioms HardyNearZeros.analytic_construction

-- Independently retained classical variants. Their hypotheses are explicit.
#check HardyNearZeros.titchmarsh_second_derivative_bounded
#check HardyNearZeros.titchmarsh_second_derivative_on_pieces
#print axioms HardyNearZeros.titchmarsh_second_derivative_bounded
#print axioms HardyNearZeros.titchmarsh_second_derivative_on_pieces
