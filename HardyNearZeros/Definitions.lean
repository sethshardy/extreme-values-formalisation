import Mathlib

/-!
# Definitions for Hardy's paper

STATUS: source draft; this file has not been elaborated by Lean in the authoring
session. See README.md and docs/STATUS.md. Definitions of the zeta and L-functions
are imported from Mathlib, not replaced with uninterpreted functions.

Source: uploaded manuscript, lines 77-85, 148-164, 201-206.
The real cutoff N is retained; only summation indices use its natural floor.
-/

noncomputable section

namespace HardyNearZeros

/-- The point on the critical line with ordinate t. -/
def criticalPoint (t : Real) : Complex :=
  (1 / 2 : Complex) + (t : Complex) * Complex.I

/-- The actual Mathlib zeta function evaluated a real distance delta from gamma. -/
def shiftedZeta (gamma delta : Real) : Complex :=
  riemannZeta (criticalPoint (gamma + delta))

/-- The exponential rate in the paper's main theorem. -/
def growthRate (epsilon T : Real) : Real :=
  (1 / Real.sqrt 5 - epsilon) *
    Real.sqrt (Real.log T / Real.log (Real.log T))

def upperShift (T : Real) : Real :=
  1 / (Real.log T * Real.log (Real.log T))

def AllowedShift (epsilon T delta : Real) : Prop :=
  Real.exp (-growthRate epsilon T) <= |delta| ∧
  |delta| <= upperShift T

/-- GRH for positive-modulus Dirichlet L-functions in their open critical strip. -/
def DirichletGRH : Prop :=
  ∀ (q : Nat) [NeZero q] (chi : DirichletCharacter Complex q) (s : Complex),
    0 < s.re -> s.re < 1 -> chi.LFunction s = 0 -> s.re = 1 / 2

/-- Explicitly includes the ordinary RH, as the manuscript requests. -/
def GRH : Prop := RiemannHypothesis ∧ DirichletGRH

/-- Fully quantified fixed-epsilon conclusion. A witness replaces the maximum.
The witness formulation avoids an implicit assertion that a maximum exists. -/
def UniformExtreme (epsilon : Real) : Prop :=
  ∃ C : Real, 0 < C ∧ ∃ T0 : Real, 2 <= T0 ∧
    ∀ T : Real, T0 <= T -> ∀ delta : Real,
      AllowedShift epsilon T delta ->
      ∃ gamma : Real, T <= gamma ∧ gamma <= 2 * T ∧
        riemannZeta (criticalPoint gamma) = 0 ∧
        C * |delta| * Real.exp (growthRate epsilon T) <=
          ‖shiftedZeta gamma delta‖

/-- The phrase 'for sufficiently small epsilon > 0', with the quantifier explicit. -/
def MainConclusion : Prop :=
  ∃ epsilon0 : Real, 0 < epsilon0 ∧
    ∀ epsilon : Real, 0 < epsilon -> epsilon < epsilon0 ->
      UniformExtreme epsilon

/-- This is a proposition to be proved, NOT a theorem declaration. -/
def MainClaim : Prop := GRH -> MainConclusion

/-- The paper's resonator parameter. -/
def resonatorL (N : Real) : Real :=
  Real.sqrt (Real.log N * Real.log (Real.log N))

def primeCutoff (N : Real) : Real :=
  Real.exp ((Real.log (resonatorL N)) ^ 2)

/-- The prime coefficient, exactly with the paper's closed support interval. -/
def primeCoeff (N : Real) (p : Nat) : Real := by
  classical
  exact if p.Prime ∧ (resonatorL N) ^ 2 <= (p : Real) ∧
      (p : Real) <= primeCutoff N then
    resonatorL N / (Real.log (p : Real) * Real.sqrt (p : Real))
  else 0

/-- Multiplicative squarefree extension. Zero is explicitly excluded. -/
def resonatorCoeff (N : Real) (n : Nat) : Real := by
  classical
  exact if n = 0 then 0 else if Squarefree n then
    n.primeFactors.prod (primeCoeff N)
  else 0

/-- Positive integers up to a real cutoff; 0 never enters Dirichlet polynomials. -/
def positiveIntegersUpTo (N : Real) : Finset Nat :=
  Finset.Icc 1 (Nat.floor N)

/-- Exponential form of n^(-it). Only positive n are summed below. -/
def dirichletPhase (n : Nat) (t : Real) : Complex :=
  Complex.exp (-Complex.I * (t : Complex) * (Real.log (n : Real) : Complex))

def resonator (N t : Real) : Complex :=
  (positiveIntegersUpTo N).sum fun n =>
    (resonatorCoeff N n : Complex) * dirichletPhase n t

/-- A finite set containing every prime on which the coefficient can be nonzero. -/
def resonatorPrimes (N : Real) : Finset Nat := by
  classical
  exact (positiveIntegersUpTo (primeCutoff N)).filter Nat.Prime

/-- Finite Euler product. Identifying it with an infinite product is a separate
finite-support lemma, not an assumption about convergence. -/
def eulerMass (N : Real) : Real :=
  (resonatorPrimes N).prod fun p => 1 + (primeCoeff N p) ^ 2

def coefficientSum (N : Real) : Real :=
  (positiveIntegersUpTo N).sum fun n =>
    resonatorCoeff N n / Real.sqrt (n : Real)

/-- The coprime double sum in both numerator derivative estimates. -/
def resonatorGain (N : Real) : Real := by
  classical
  exact (positiveIntegersUpTo N).sum fun d =>
    (resonatorCoeff N d) ^ 2 *
      ((positiveIntegersUpTo (N / (d : Real))).filter
        (fun m => Nat.Coprime m d)).sum (fun m =>
          resonatorCoeff N m / Real.sqrt (m : Real))

/-- The printed Gamma ratio is preserved for the issue ledger. It is deliberately
NOT used as the functional-equation factor in any claimed result. -/
def chiPrinted (s : Complex) : Complex :=
  (Real.pi : Complex) ^ (s - 1 / 2) *
    Complex.Gamma (1 - s / 2) / Complex.Gamma (s / 2)

/-- Proposed correction, explicitly distinct from chiPrinted. The numerator is
Gamma((1-s)/2), not Gamma(1-s/2). No equality with chiPrinted is asserted. -/
def chiStandard (s : Complex) : Complex :=
  (Real.pi : Complex) ^ (s - 1 / 2) *
    Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)

/-- Finite indexed sample of critical-line zeros in (T,2T]. Repeated ordinates
are allowed, so multiplicity is not accidentally discarded. Completeness is
stated separately; arbitrary finite samples suffice for the resonance inequality. -/
structure ZeroSample (T : Real) where
  size : Nat
  ordinate : Fin size -> Real
  lower : ∀ j, T < ordinate j
  upper : ∀ j, ordinate j <= 2 * T
  isZero : ∀ j, riemannZeta (criticalPoint (ordinate j)) = 0

namespace ZeroSample

/-- Every critical-line zero in the window occurs, and the number of occurrences
is its analytic vanishing order. Existence of such a sample is not proved here. -/
def IsComplete {T : Real} (Z : ZeroSample T) : Prop := by
  classical
  exact
    (∀ gamma : Real, T < gamma -> gamma <= 2 * T ->
      riemannZeta (criticalPoint gamma) = 0 ->
      ∃ j : Fin Z.size, Z.ordinate j = gamma) ∧
    (∀ gamma : Real, T < gamma -> gamma <= 2 * T ->
      (Finset.univ.filter (fun j : Fin Z.size => Z.ordinate j = gamma)).card =
        (analyticOrderAt riemannZeta (criticalPoint gamma)).toNat)

def weight {T : Real} (Z : ZeroSample T) (N delta : Real) (j : Fin Z.size) : Real :=
  ‖resonator N (Z.ordinate j + delta)‖ ^ 2

def denominator {T : Real} (Z : ZeroSample T) (N delta : Real) : Real :=
  Finset.univ.sum (Z.weight N delta)

def numerator {T : Real} (Z : ZeroSample T) (N delta : Real) : Complex :=
  Finset.univ.sum fun j : Fin Z.size =>
    (Z.weight N delta j : Complex) * shiftedZeta (Z.ordinate j) delta

theorem weight_nonneg {T : Real} (Z : ZeroSample T) (N delta : Real)
    (j : Fin Z.size) : 0 <= Z.weight N delta j := by
  exact sq_nonneg _

theorem denominator_nonneg {T : Real} (Z : ZeroSample T) (N delta : Real) :
    0 <= Z.denominator N delta := by
  exact Finset.sum_nonneg (fun j _ => Z.weight_nonneg N delta j)

/-- The exact vanishing used to control M1(0)+M2(0); no RH is needed after the
sample has already been certified to lie on the critical line. -/
theorem numerator_zero {T : Real} (Z : ZeroSample T) (N : Real) :
    Z.numerator N 0 = 0 := by
  unfold numerator
  apply Finset.sum_eq_zero
  intro j _
  simp [shiftedZeta, Z.isZero j]

end ZeroSample

theorem primeCoeff_nonneg (N : Real) (p : Nat) : 0 <= primeCoeff N p := by
  classical
  unfold primeCoeff
  split_ifs with h
  · apply div_nonneg (Real.sqrt_nonneg _)
    apply mul_nonneg
    · apply Real.log_nonneg
      exact_mod_cast h.1.one_lt.le
    · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem resonatorCoeff_nonneg (N : Real) (n : Nat) :
    0 <= resonatorCoeff N n := by
  classical
  unfold resonatorCoeff
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg (fun p _ => primeCoeff_nonneg N p)
  · exact le_rfl

@[simp] theorem resonatorCoeff_zero (N : Real) : resonatorCoeff N 0 = 0 := by
  simp [resonatorCoeff]

@[simp] theorem resonatorCoeff_one (N : Real) : resonatorCoeff N 1 = 1 := by
  simp [resonatorCoeff]

theorem eulerMass_pos (N : Real) : 0 < eulerMass N := by
  apply Finset.prod_pos
  intro p _
  positivity

theorem resonatorGain_nonneg (N : Real) : 0 <= resonatorGain N := by
  classical
  unfold resonatorGain
  apply Finset.sum_nonneg
  intro d _
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro m _
  exact div_nonneg (resonatorCoeff_nonneg N m) (Real.sqrt_nonneg _)

end HardyNearZeros
