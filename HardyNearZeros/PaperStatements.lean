import HardyNearZeros.Definitions

/-!
# Formal statements of remaining analytic obligations

EVERY declaration below ending in `Obligation` is a definition of a proposition,
not a proved theorem. Nothing in this module is postulated with `axiom`.

The numerator obligations are versions sufficient for the main theorem: they
allow constants to depend on c and epsilon. In particular they do NOT assert
all of the additional constant-uniformity claims in the manuscript.

The chi-dependent statements take chi as an explicit argument. Using chiStandard
rather than chiPrinted requires the correction recorded in docs/ISSUES.md.
-/

noncomputable section
namespace HardyNearZeros

/-- The literal meaning of 'for sufficiently small positive epsilon'. -/
def ForSmallPositive (P : Real -> Prop) : Prop :=
  ∃ epsilon0 : Real, 0 < epsilon0 ∧
    ∀ epsilon : Real, 0 < epsilon -> epsilon < epsilon0 -> P epsilon

structure TwiceDifferentiableModel where
  value : Real -> Complex
  first : Real -> Complex
  second : Real -> Complex
  derivative : ∀ x, HasDerivAt value (first x) x
  secondDerivative : ∀ x, HasDerivAt first (second x) x

def firstDirichletPiece (X t : Real) : Complex :=
  (positiveIntegersUpTo X).sum fun k => 1 / (k : Complex) ^ criticalPoint t

def secondDirichletPiece (Y t : Real) : Complex :=
  (positiveIntegersUpTo Y).sum fun k =>
    1 / (k : Complex) ^ ((1 / 2 : Complex) - (t : Complex) * Complex.I)

def firstNumerator {T : Real} (Z : ZeroSample T) (N c delta : Real) : Complex :=
  Finset.univ.sum fun j : Fin Z.size =>
    (Z.weight N delta j : Complex) *
      firstDirichletPiece ((Z.ordinate j / (2 * Real.pi)) ^ c)
        (Z.ordinate j + delta)

def secondNumerator (chi : Complex -> Complex) {T : Real}
    (Z : ZeroSample T) (N c delta : Real) : Complex :=
  Finset.univ.sum fun j : Fin Z.size =>
    (Z.weight N delta j : Complex) * chi (criticalPoint (Z.ordinate j + delta)) *
      secondDirichletPiece ((Z.ordinate j / (2 * Real.pi)) ^ (1 - c))
        (Z.ordinate j + delta)

/-- The approximate functional equation, for positive t, with an explicit
uniform absolute error constant. Source: manuscript 160-164. -/
def ApproximateFunctionalEquationObligation (chi : Complex -> Complex) : Prop :=
  ∃ C : Real, 0 < C ∧
    ∀ (t x y : Real), 2 <= t -> 1 <= x -> 1 <= y -> 2 * Real.pi * x * y = t ->
      ‖riemannZeta (criticalPoint t) - firstDirichletPiece x t -
        chi (criticalPoint t) * secondDirichletPiece y t‖ <=
          C * (x ^ (-1 / 2 : Real) * Real.log |t| + y ^ (-1 / 2 : Real))

/-- Numerator estimate 1, with constants allowed to depend on c and epsilon.
This is a sufficient weakening of the source's finer uniformity assertions. -/
def Numerator1Obligation : Prop :=
  RiemannHypothesis -> ∀ c : Real, 0 < c -> c < 1 ->
    ForSmallPositive (fun epsilon =>
      ∃ C : Real, 0 < C ∧ ∃ a : Real, 0 < a ∧ ∃ B : Real, 0 < B ∧
      ∃ T0 : Real, 2 <= T0 ∧
        ∀ (T N : Real), T0 <= T -> 1 <= N ->
          N <= T ^ (c - epsilon) -> N <= T ^ (1 - c) ->
          ∀ Z : ZeroSample T, Z.IsComplete ->
            ∃ M : TwiceDifferentiableModel,
              (∀ delta : Real, |delta| <= 1 / Real.log T ->
                ‖firstNumerator Z N c delta - M.value delta‖ <=
                  C * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2) ∧
              a * T * (Real.log T) ^ 2 * resonatorGain N <= (M.first 0).im ∧
              (∀ x : Real, |x| <= 1 / Real.log T ->
                ‖M.second x‖ <= B * T * (Real.log T) ^ 3 * resonatorGain N))

/-- Numerator estimate 2, again only a proposition to be established. -/
def Numerator2Obligation (chi : Complex -> Complex) : Prop :=
  GRH -> ∀ c : Real, 0 < c -> c < 1 ->
    ForSmallPositive (fun epsilon =>
      ∃ C : Real, 0 < C ∧ ∃ a : Real, 0 < a ∧ ∃ B : Real, 0 < B ∧
      ∃ T0 : Real, 2 <= T0 ∧
        ∀ (T N : Real), T0 <= T -> T ^ epsilon <= N ->
          N <= T ^ (c / 4) -> N <= T ^ (1 - c - epsilon) ->
          ∀ Z : ZeroSample T, Z.IsComplete ->
            ∃ M : TwiceDifferentiableModel,
              (∀ delta : Real, |delta| <= 1 / Real.log T ->
                ‖secondNumerator chi Z N c delta - M.value delta‖ <=
                  C * T * eulerMass N) ∧
              a * T * Real.log T * resonatorGain N <= (M.first 0).im ∧
              (∀ x : Real, |x| <= 1 / Real.log T ->
                ‖M.second x‖ <= B * T * (Real.log T) ^ 3 * resonatorGain N))

/-- Uniform relative little-o statement for the denominator, unpacked as epsilon
and threshold quantifiers. Source: manuscript 201-206 and 697-775. -/
def DenominatorObligation : Prop :=
  RiemannHypothesis -> ∀ error : Real, 0 < error ->
    ∃ T0 : Real, 2 <= T0 ∧ ∀ (T N delta : Real), T0 <= T ->
      Real.log T < N -> N <= Real.sqrt T ->
        ∀ Z : ZeroSample T, Z.IsComplete ->
          |Z.denominator N delta - (T / (2 * Real.pi)) * Real.log T * eulerMass N| <=
            error * ((T / (2 * Real.pi)) * Real.log T * eulerMass N)

/-- Real extension of the von Mangoldt function: non-integral and negative
arguments vanish. Natural arguments use Mathlib's arithmetic function. -/
def realVonMangoldt (x : Real) : Real := by
  classical
  exact if x = (Nat.floor x : Real) then
    ArithmeticFunction.vonMangoldt (Nat.floor x)
  else 0

/-- The distance used in the Landau--Gonek estimate. The prime power x itself
is explicitly removed, including when x is an integer prime power. -/
def otherPrimePowerDistance (x : Real) : Real :=
  Metric.infDist x {y : Real | ∃ (p k : Nat), p.Prime ∧ 1 <= k ∧
    y = (p : Real) ^ k ∧ y ≠ x}

/-- Finite list of nontrivial complex zeros in (A,B], with repetitions allowed.
This is used for unconditional statements and does not assume RH. -/
structure ComplexZeroSample (A B : Real) where
  size : Nat
  zero : Fin size -> Complex
  re_pos : ∀ j, 0 < (zero j).re
  re_lt_one : ∀ j, (zero j).re < 1
  lower : ∀ j, A < (zero j).im
  upper : ∀ j, (zero j).im <= B
  isZero : ∀ j, riemannZeta (zero j) = 0

namespace ComplexZeroSample

def IsComplete {A B : Real} (Z : ComplexZeroSample A B) : Prop := by
  classical
  exact
    (∀ z : Complex, 0 < z.re -> z.re < 1 -> A < z.im -> z.im <= B ->
      riemannZeta z = 0 -> ∃ j : Fin Z.size, Z.zero j = z) ∧
    (∀ z : Complex, 0 < z.re -> z.re < 1 -> A < z.im -> z.im <= B ->
      (Finset.univ.filter (fun j : Fin Z.size => Z.zero j = z)).card =
        (analyticOrderAt riemannZeta z).toNat)

end ComplexZeroSample

/-- Zeros Result 1, stated with an explicit absolute constant.
No Landau--Gonek result is assumed to have been imported from Mathlib. -/
def LandauGonekObligation : Prop :=
  ∃ C : Real, 0 < C ∧ ∀ (T x : Real), 1 < T -> 1 < x ->
    ∀ Z : ComplexZeroSample 0 T, Z.IsComplete ->
      ‖(Finset.univ.sum fun j : Fin Z.size => (x : Complex) ^ Z.zero j) +
        ((T / (2 * Real.pi) * realVonMangoldt x : Real) : Complex)‖ <=
      C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
        Real.log x * min T (x / otherPrimePowerDistance x) +
        Real.log (2 * T) * min T (1 / Real.log x))

def exponentialPhase (x : Real) : Complex :=
  Complex.exp (2 * (Real.pi : Complex) * Complex.I * (x : Complex))

def twistedPrimeIntervalSum (A B x delta : Real) : Complex := by
  classical
  exact ((positiveIntegersUpTo (B / (2 * Real.pi * x))).filter
    (fun n : Nat => A / (2 * Real.pi * x) < (n : Real))).sum (fun n : Nat =>
      (ArithmeticFunction.vonMangoldt n : Complex) *
        (n : Complex) ^ (-(delta : Complex) * Complex.I) *
          exponentialPhase ((n : Real) * x))

/-- The paper's unconditional chi-twisted zero formula. Source: 282-287.
The chi argument makes the unresolved printed-definition issue visible. -/
def TwistedZerosObligation (chi : Complex -> Complex) : Prop :=
  ∃ C : Real, 0 < C ∧ ∀ (T A B x delta : Real),
    2 <= T -> |delta| <= 1 / Real.log T ->
    T / 2 <= A -> A <= B -> B <= 10 * T ->
    1 / (50 * T) <= x -> x <= T / 50 ->
    ∀ Z : ComplexZeroSample A B, Z.IsComplete ->
      ‖(Finset.univ.sum fun j : Fin Z.size =>
        chi (Z.zero j + (delta : Complex) * Complex.I) *
          (x : Complex) ^ (Z.zero j + (delta : Complex) * Complex.I)) +
        (x : Complex) * twistedPrimeIntervalSum A B x delta‖ <=
        C * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2)

def twistedProgressionSum (x t : Real) (a q : Nat) : Complex := by
  classical
  exact ((positiveIntegersUpTo x).filter (fun n => Nat.ModEq q n a)).sum fun n =>
    (ArithmeticFunction.vonMangoldt n : Complex) *
      (n : Complex) ^ ((t : Complex) * Complex.I)

/-- Prime Number Result, following the STATEMENT with +it, not the sign-mismatched
principal-character equation in its proof. This choice is documented. -/
def PrimeProgressionObligation : Prop :=
  GRH -> ∃ C : Real, 0 < C ∧ ∀ (x t : Real) (a q : Nat),
    2 <= x -> 0 < q -> Nat.Coprime a q -> (q : Real) <= Real.sqrt x ->
      ‖twistedProgressionSum x t a q -
        (x : Complex) ^ (1 + (t : Complex) * Complex.I) /
          ((Nat.totient q : Complex) * (1 + (t : Complex) * Complex.I))‖ <=
          C * (1 + |t|) * Real.sqrt x * (Real.log x) ^ 2

/-- The Euler-product gain needed in AtHeightData, after choosing eta with slack.
This packages the Rankin truncation and prime-sum calculation; neither is proved. -/
def EulerGainObligation : Prop :=
  ForSmallPositive (fun epsilon =>
    ∃ eta : Real, 0 < eta ∧ eta < 1 / 10 ∧
    ∃ T0 : Real, 2 <= T0 ∧ ∀ T : Real, T0 <= T ->
      eulerMass (T ^ (1 / 5 - eta)) * Real.exp (growthRate epsilon T) <=
        resonatorGain (T ^ (1 / 5 - eta)))

end HardyNearZeros
