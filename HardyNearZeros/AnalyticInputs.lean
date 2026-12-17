import HardyNearZeros.Quantitative

/-!
# Explicit UNPROVED analytic input to the reduction

This module defines certificates; it does not construct them. In particular,
no statement here establishes that GRH supplies these certificates.

The fields collect the three manuscript propositions, the approximate functional
equation/cutoff adjustment, and the Rankin/Euler-product lower bound. The final
reduction uses a slightly coarser approximation error e*T*log(T)*P, retaining the
extra log(T) in the main term to absorb it.
-/

noncomputable section
namespace HardyNearZeros

/-- Analytic work still required at a single height. Every proof field is a
visible hypothesis. This is substantially stronger than GRH alone syntactically,
and is NOT offered as an already proved consequence of GRH. -/
structure AtHeightData (T N a b e d g : Real) where
  zeros : ZeroSample T
  complete : zeros.IsComplete
  N_pos : 0 < N
  M1 : Real -> Complex
  M2 : Real -> Complex
  dM1 : Real -> Complex
  dM2 : Real -> Complex
  ddM1 : Real -> Complex
  ddM2 : Real -> Complex
  derivative1 : ∀ x : Real, |x| <= 1 / Real.log T ->
    HasDerivAt M1 (dM1 x) x
  derivative2 : ∀ x : Real, |x| <= 1 / Real.log T ->
    HasDerivAt M2 (dM2 x) x
  secondDerivative1 : ∀ x : Real, |x| <= 1 / Real.log T ->
    HasDerivAt dM1 (ddM1 x) x
  secondDerivative2 : ∀ x : Real, |x| <= 1 / Real.log T ->
    HasDerivAt dM2 (ddM2 x) x
  slope1 : a * T * (Real.log T) ^ 2 * resonatorGain N <= (dM1 0).im
  slope2 : 0 <= (dM2 0).im
  secondBound : ∀ x : Real, |x| <= 1 / Real.log T ->
    ‖ddM1 x + ddM2 x‖ <= b * T * (Real.log T) ^ 3 * resonatorGain N
  approximation : ∀ x : Real, |x| <= 1 / Real.log T ->
    ‖zeros.numerator N x - (M1 x + M2 x)‖ <=
      e * T * Real.log T * eulerMass N
  denominator_pos : ∀ x : Real, |x| <= 1 / Real.log T ->
    0 < zeros.denominator N x
  denominator_upper : ∀ x : Real, |x| <= 1 / Real.log T ->
    zeros.denominator N x <= d * T * Real.log T * eulerMass N
  euler_gain : eulerMass N * Real.exp g <= resonatorGain N

/-- Uniformity is crucial: a,b,e,d and eta are fixed before T and delta.
An inhabitant is not constructed anywhere in this draft. -/
structure AnalyticPackage (epsilon : Real) where
  eta : Real
  eta_pos : 0 < eta
  eta_small : eta < 1 / 10
  a : Real
  b : Real
  e : Real
  d : Real
  a_pos : 0 < a
  b_nonneg : 0 <= b
  e_nonneg : 0 <= e
  d_pos : 0 < d
  T0 : Real
  estimates : ∀ T : Real, T0 <= T ->
    Nonempty (AtHeightData T (T ^ (1 / 5 - eta)) a b e d (growthRate epsilon T))

/-- This is the remaining analytic theorem, stated as a proposition. It is not
an axiom and it is not proved in this package. It contains most of the paper. -/
def AnalyticConstruction : Prop :=
  ∃ epsilon0 : Real, 0 < epsilon0 ∧
    ∀ epsilon : Real, 0 < epsilon -> epsilon < epsilon0 ->
      GRH -> Nonempty (AnalyticPackage epsilon)

end HardyNearZeros
