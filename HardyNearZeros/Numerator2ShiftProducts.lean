import HardyNearZeros.ResonatorExpansion
import HardyNearZeros.Numerator1Curvature
import HardySupport.SeriesInterchange

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2EulerFactors -/
section


/-! The two Euler-factor blocks in the author's revised Proposition 2.
Primes dividing k contribute a plus-only factor. Those not dividing k
contribute the mixed factor. No completed-sum identity is assumed here. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2EulerFactors
open ResonatorExpansion

def plus (N : ℝ) (p : ℕ) : ℝ := primeCoeff N p / Real.sqrt (p : ℝ)
def minus (N : ℝ) (p : ℕ) : ℝ := primeCoeff N p * Real.sqrt (p : ℝ) / ((p : ℝ) - 1)
def plusFactor (N : ℝ) (p : ℕ) (δ : ℝ) : ℂ := 1 + (plus N p : ℂ) * wave p δ
def mixedFactor (N : ℝ) (p : ℕ) (δ : ℝ) : ℂ :=
  plusFactor N p δ - (minus N p : ℂ) * wave p (-δ)
def factor (N : ℝ) (k p : ℕ) (δ : ℝ) : ℂ :=
  if p ∣ k then plusFactor N p δ else mixedFactor N p δ
def indices (N : ℝ) (Q : ℕ) : Finset ℕ := (resonatorPrimes N).filter (fun p => ¬p ∣ Q)
def value (N : ℝ) (Q k : ℕ) (δ : ℝ) : ℂ := ∏ p ∈ indices N Q, factor N k p δ

def plusFirst (N : ℝ) (p : ℕ) (δ : ℝ) : ℂ :=
  (Complex.I * (Real.log (p : ℝ) : ℂ)) * (plus N p : ℂ) * wave p δ
def mixedFirst (N : ℝ) (p : ℕ) (δ : ℝ) : ℂ :=
  (Complex.I * (Real.log (p : ℝ) : ℂ)) *
    ((plus N p : ℂ) * wave p δ + (minus N p : ℂ) * wave p (-δ))
def plusSecond (N : ℝ) (p : ℕ) (δ : ℝ) : ℂ :=
  -((Real.log (p : ℝ)) ^ 2 : ℂ) * (plus N p : ℂ) * wave p δ
def mixedSecond (N : ℝ) (p : ℕ) (δ : ℝ) : ℂ :=
  -((Real.log (p : ℝ)) ^ 2 : ℂ) *
    ((plus N p : ℂ) * wave p δ - (minus N p : ℂ) * wave p (-δ))
def factorFirst (N : ℝ) (k p : ℕ) (δ : ℝ) : ℂ :=
  if p ∣ k then plusFirst N p δ else mixedFirst N p δ
def factorSecond (N : ℝ) (k p : ℕ) (δ : ℝ) : ℂ :=
  if p ∣ k then plusSecond N p δ else mixedSecond N p δ

theorem value_split (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    value N Q k δ =
      (∏ p ∈ (resonatorPrimes N).filter (fun p => ¬p ∣ Q ∧ ¬p ∣ k), mixedFactor N p δ) *
      ∏ p ∈ (resonatorPrimes N).filter (fun p => ¬p ∣ Q ∧ p ∣ k), plusFactor N p δ := by
  classical
  simp only [value, indices, Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold factor
  split_ifs <;> simp_all

theorem hasDerivAt_wave (p : ℕ) (δ : ℝ) :
    HasDerivAt (wave p) ((Complex.I * (Real.log (p : ℝ) : ℂ)) * wave p δ) δ := by
  have h := (((hasDerivAt_id δ).ofReal_comp).const_mul
    (Complex.I * (Real.log (p : ℝ) : ℂ))).cexp
  have he : wave (p : ℝ) = fun t : ℝ =>
      Complex.exp ((Complex.I * (Real.log (p : ℝ) : ℂ)) * (t : ℂ)) := by
    funext t
    unfold wave
    congr 1
    ring
  rw [he]
  simpa only [id_eq, Complex.ofReal_one, mul_one, one_mul, mul_comm] using h

theorem hasDerivAt_wave_neg (p : ℕ) (δ : ℝ) :
    HasDerivAt (fun t : ℝ => wave p (-t))
      (-(Complex.I * (Real.log (p : ℝ) : ℂ)) * wave p (-δ)) δ := by
  have h := (hasDerivAt_wave p (-δ)).scomp δ (hasDerivAt_neg δ)
  simpa only [Function.comp_def, neg_one_smul, neg_mul] using h

theorem hasDerivAt_plus (N : ℝ) (p : ℕ) (δ : ℝ) :
    HasDerivAt (plusFactor N p) (plusFirst N p δ) δ := by
  have h := ((hasDerivAt_wave p δ).const_mul (plus N p : ℂ)).const_add 1
  convert h using 1 <;> dsimp only [plusFactor, plusFirst] <;> ring

theorem hasDerivAt_mixed (N : ℝ) (p : ℕ) (δ : ℝ) :
    HasDerivAt (mixedFactor N p) (mixedFirst N p δ) δ := by
  have h := (hasDerivAt_plus N p δ).sub ((hasDerivAt_wave_neg p δ).const_mul (minus N p : ℂ))
  convert h using 1 <;> dsimp only [mixedFactor, mixedFirst, plusFirst] <;> ring

theorem hasDerivAt_plusFirst (N : ℝ) (p : ℕ) (δ : ℝ) :
    HasDerivAt (plusFirst N p) (plusSecond N p δ) δ := by
  have h := (hasDerivAt_wave p δ).const_mul
    ((Complex.I * (Real.log (p : ℝ) : ℂ)) * (plus N p : ℂ))
  convert h using 1 <;> dsimp only [plusFirst, plusSecond] <;> push_cast <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem hasDerivAt_mixedFirst (N : ℝ) (p : ℕ) (δ : ℝ) :
    HasDerivAt (mixedFirst N p) (mixedSecond N p δ) δ := by
  have h := (((hasDerivAt_wave p δ).const_mul (plus N p : ℂ)).add
    ((hasDerivAt_wave_neg p δ).const_mul (minus N p : ℂ))).const_mul
      (Complex.I * (Real.log (p : ℝ) : ℂ))
  convert h using 1 <;> dsimp only [mixedFirst, mixedSecond] <;> push_cast <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem hasDerivAt_factor (N : ℝ) (k p : ℕ) (δ : ℝ) :
    HasDerivAt (factor N k p) (factorFirst N k p δ) δ := by
  classical
  by_cases h : p ∣ k
  · have hf : factor N k p = plusFactor N p := by funext t; exact if_pos h
    rw [hf, factorFirst, if_pos h]
    exact hasDerivAt_plus N p δ
  · have hf : factor N k p = mixedFactor N p := by funext t; exact if_neg h
    rw [hf, factorFirst, if_neg h]
    exact hasDerivAt_mixed N p δ

theorem hasDerivAt_factorFirst (N : ℝ) (k p : ℕ) (δ : ℝ) :
    HasDerivAt (factorFirst N k p) (factorSecond N k p δ) δ := by
  classical
  by_cases h : p ∣ k
  · have hf : factorFirst N k p = plusFirst N p := by funext t; exact if_pos h
    rw [hf, factorSecond, if_pos h]
    exact hasDerivAt_plusFirst N p δ
  · have hf : factorFirst N k p = mixedFirst N p := by funext t; exact if_neg h
    rw [hf, factorSecond, if_neg h]
    exact hasDerivAt_mixedFirst N p δ

end HardyNearZeros.Numerator2EulerFactors
end
end

/-! ## HardyNearZeros.Numerator2ArithmeticKernels -/
section



/-! Actual arithmetic kernels of P2's completed coprime sums. Multiplication
on ArithmeticFunction is Dirichlet convolution; the kernels below are proved
multiplicative from the existing resonator coefficient and Mathlib results. -/
noncomputable section
namespace HardyNearZeros.Numerator2ArithmeticKernels
open ResonatorExpansion Numerator2EulerFactors

def positive (N δ : ℝ) : ArithmeticFunction ℂ where
  toFun n := ((resonatorCoeff N n / Real.sqrt (n : ℝ) : ℝ) : ℂ) * wave n δ
  map_zero' := by simp

def negative (N δ : ℝ) : ArithmeticFunction ℂ where
  toFun n := ((resonatorCoeff N n * Real.sqrt (n : ℝ) : ℝ) : ℂ) *
    (ArithmeticFunction.moebius n : ℂ) / (Nat.totient n : ℂ) * wave n (-δ)
  map_zero' := by simp

def coprimePart (k : ℕ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ where
  toFun n := if Nat.Coprime n k then f n else 0
  map_zero' := by split_ifs <;> simp

theorem positive_apply (N δ : ℝ) (n : ℕ) : positive N δ n =
    ((resonatorCoeff N n / Real.sqrt (n : ℝ) : ℝ) : ℂ) * wave n δ := rfl

theorem negative_apply (N δ : ℝ) (n : ℕ) : negative N δ n =
    ((resonatorCoeff N n * Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (ArithmeticFunction.moebius n : ℂ) / (Nat.totient n : ℂ) * wave n (-δ) := rfl

theorem coprimePart_apply (k n : ℕ) (f : ArithmeticFunction ℂ) :
    coprimePart k f n = if Nat.Coprime n k then f n else 0 := rfl

theorem positive_multiplicative (N δ : ℝ) : (positive N δ).IsMultiplicative := by
  constructor
  · simp [positive_apply, wave]
  · intro m n hcop
    by_cases hm : m = 0
    · subst m; simp
    by_cases hn : n = 0
    · subst n; simp
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [positive_apply, Numerator1Coefficient.mul_of_coprime N hcop, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg m), wave_mul hm0 hn0]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem negative_multiplicative (N δ : ℝ) : (negative N δ).IsMultiplicative := by
  constructor
  · simp [negative_apply, wave]
  · intro m n hcop
    by_cases hm : m = 0
    · subst m; simp
    by_cases hn : n = 0
    · subst n; simp
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [negative_apply, Numerator1Coefficient.mul_of_coprime N hcop,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Nat.totient_mul hcop, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), wave_mul hm0 hn0]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem coprimePart_multiplicative (k : ℕ) {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (coprimePart k f).IsMultiplicative := by
  classical
  constructor
  · simp [coprimePart_apply, hf.1]
  · intro m n hcop
    simp only [coprimePart_apply, Nat.coprime_mul_iff_left, hf.map_mul_of_coprime hcop]
    split_ifs <;> simp_all

theorem resonatorCoeff_prime (N : ℝ) {p : ℕ} (hp : p.Prime) : resonatorCoeff N p = primeCoeff N p := by
  simp only [resonatorCoeff, if_neg hp.ne_zero, if_pos hp.squarefree, hp.primeFactors,
    Finset.prod_singleton]

theorem positive_prime (N δ : ℝ) {p : ℕ} (hp : p.Prime) :
    positive N δ p = (plus N p : ℂ) * wave p δ := by
  rw [positive_apply, resonatorCoeff_prime N hp]
  rfl

theorem negative_prime (N δ : ℝ) {p : ℕ} (hp : p.Prime) :
    negative N δ p = -(minus N p : ℂ) * wave p (-δ) := by
  rw [negative_apply, resonatorCoeff_prime N hp, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  simp only [Int.cast_neg, Int.cast_one, Nat.cast_sub hp1, Nat.cast_one]
  unfold minus
  push_cast
  ring

theorem factor_eq (N δ : ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    factor N k p δ = 1 + positive N δ p + coprimePart k (negative N δ) p := by
  classical
  simp only [coprimePart_apply, hp.coprime_iff_not_dvd, positive_prime N δ hp, negative_prime N δ hp]
  unfold factor mixedFactor plusFactor
  by_cases hpk : p ∣ k <;> simp [hpk, sub_eq_add_neg]

end HardyNearZeros.Numerator2ArithmeticKernels
end
end

/-! ## HardyNearZeros.Numerator2EulerCalculus -/
section


/-! Global finite-product calculus for the current Proposition 2 Euler
product, retaining the k-dependent plus-only factors. No division by a
factor is needed, including at a zero of an individual factor. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2EulerCalculus
open Numerator2EulerFactors

def firstOn (s : Finset ℕ) (N : ℝ) (k : ℕ) (δ : ℝ) : ℂ :=
  ∑ p ∈ s, (∏ q ∈ s.erase p, factor N k q δ) * factorFirst N k p δ
def secondOn (s : Finset ℕ) (N : ℝ) (k : ℕ) (δ : ℝ) : ℂ :=
  ∑ p ∈ s, (firstOn (s.erase p) N k δ * factorFirst N k p δ +
    (∏ q ∈ s.erase p, factor N k q δ) * factorSecond N k p δ)

theorem hasDerivAt_productOn (s : Finset ℕ) (N : ℝ) (k : ℕ) (δ : ℝ) :
    HasDerivAt (fun t => ∏ p ∈ s, factor N k p t) (firstOn s N k δ) δ := by
  simpa only [firstOn, smul_eq_mul] using
    HasDerivAt.fun_finset_prod (fun p hp => hasDerivAt_factor N k p δ)

theorem hasDerivAt_firstOn (s : Finset ℕ) (N : ℝ) (k : ℕ) (δ : ℝ) :
    HasDerivAt (firstOn s N k) (secondOn s N k δ) δ := by
  exact HasDerivAt.fun_sum (fun p hp =>
    (hasDerivAt_productOn (s.erase p) N k δ).mul (hasDerivAt_factorFirst N k p δ))

def model (N : ℝ) (Q k : ℕ) : TwiceDifferentiableModel where
  value := value N Q k
  first := firstOn (indices N Q) N k
  second := secondOn (indices N Q) N k
  derivative := fun δ => hasDerivAt_productOn (indices N Q) N k δ
  secondDerivative := fun δ => hasDerivAt_firstOn (indices N Q) N k δ

theorem deriv_value (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    deriv (value N Q k) δ = (model N Q k).first δ := ((model N Q k).derivative δ).deriv

theorem iterated_deriv_value (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    deriv (deriv (value N Q k)) δ = (model N Q k).second δ := by
  have he : deriv (value N Q k) = (model N Q k).first := by funext t; exact deriv_value N Q k t
  rw [he]
  exact ((model N Q k).secondDerivative δ).deriv

end HardyNearZeros.Numerator2EulerCalculus
end
end

/-! ## HardyNearZeros.Numerator2EulerAtZero -/
section


/-! Real value and imaginary slope of the actual k-dependent Euler product.
These are exact finite identities; positivity and asymptotic bounds are
separate estimates, not hypotheses hidden in a logarithmic derivative. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2EulerAtZero
open Numerator2EulerFactors Numerator2EulerCalculus

def weight (N : ℝ) (k p : ℕ) : ℝ :=
  if p ∣ k then 1 + plus N p else 1 + plus N p - minus N p
def localMoment (N : ℝ) (k p : ℕ) : ℝ :=
  Real.log (p : ℝ) * (if p ∣ k then plus N p else plus N p + minus N p)
def mass (N : ℝ) (Q k : ℕ) : ℝ := ∏ p ∈ indices N Q, weight N k p
def moment (N : ℝ) (Q k : ℕ) : ℝ :=
  ∑ p ∈ indices N Q, (∏ q ∈ (indices N Q).erase p, weight N k q) * localMoment N k p

theorem factor_zero (N : ℝ) (k p : ℕ) : factor N k p 0 = (weight N k p : ℂ) := by
  classical
  unfold factor weight
  split_ifs <;> simp [plusFactor, mixedFactor, ResonatorExpansion.wave]

theorem factorFirst_zero (N : ℝ) (k p : ℕ) :
    factorFirst N k p 0 = Complex.I * (localMoment N k p : ℂ) := by
  classical
  unfold factorFirst localMoment
  split_ifs <;> simp [plusFirst, mixedFirst, ResonatorExpansion.wave] <;> ring

theorem value_zero (N : ℝ) (Q k : ℕ) : value N Q k 0 = (mass N Q k : ℂ) := by
  simp only [value, mass, factor_zero, Complex.ofReal_prod]

theorem first_zero (N : ℝ) (Q k : ℕ) :
    firstOn (indices N Q) N k 0 = Complex.I * (moment N Q k : ℂ) := by
  simp only [firstOn, moment, factor_zero, factorFirst_zero, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

end HardyNearZeros.Numerator2EulerAtZero
end
end

/-! ## HardyNearZeros.Numerator2PrimeWeights -/
section



/-! Explicit arithmetic budgets for the current P2 Euler factors. The
bounds use actual resonator coefficients and all-integer harmonic/telescoping
majorants, with no prime number theorem or admitted analytic estimate. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PrimeWeights
open Numerator2EulerFactors

def activePrimes (N : ℝ) : Finset ℕ :=
  (resonatorPrimes N).filter (fun p => (resonatorL N) ^ 2 ≤ (p : ℝ))
def defect (N : ℝ) (p : ℕ) : ℝ := minus N p - plus N p
def defectBudget (N : ℝ) : ℝ := ∑ p ∈ activePrimes N, defect N p
def slopeBudget (N : ℝ) : ℝ :=
  ∑ p ∈ activePrimes N, Real.log (p : ℝ) * (plus N p + minus N p)
def envelope (N : ℝ) : ℝ := 3 * resonatorL N * (1 + (Real.log (resonatorL N)) ^ 2)

theorem prime_of_mem {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) : p.Prime :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

theorem upper_of_mem {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) : (p : ℝ) ≤ primeCutoff N := by
  have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  exact ((by exact_mod_cast (Finset.mem_Icc.mp hh).2) : (p : ℝ) ≤ ⌊primeCutoff N⌋₊).trans
    (Nat.floor_le (Real.exp_pos _).le)

theorem coefficient_on_active {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) :
    primeCoeff N p = resonatorL N / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) :=
  if_pos ⟨prime_of_mem hp, (Finset.mem_filter.mp hp).2, upper_of_mem hp⟩

theorem coefficient_zero_of_not_active {N : ℝ} {p : ℕ} (hp : p ∈ resonatorPrimes N)
    (hna : p ∉ activePrimes N) : primeCoeff N p = 0 := by
  classical
  have hlow : ¬(resonatorL N) ^ 2 ≤ (p : ℝ) := fun h => hna (Finset.mem_filter.mpr ⟨hp, h⟩)
  simp [primeCoeff, hlow]

theorem plus_nonneg (N : ℝ) (p : ℕ) : 0 ≤ plus N p :=
  div_nonneg (primeCoeff_nonneg N p) (Real.sqrt_nonneg _)

theorem minus_nonneg (N : ℝ) {p : ℕ} (hp : p.Prime) : 0 ≤ minus N p := by
  unfold minus
  exact div_nonneg (mul_nonneg (primeCoeff_nonneg N p) (Real.sqrt_nonneg _))
    (by
      have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      linarith)

theorem defect_eq (N : ℝ) {p : ℕ} (hp : p.Prime) :
    defect N p = primeCoeff N p / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := Real.sqrt_pos.mpr hp0
  unfold defect minus plus
  field_simp [hs.ne', (sub_pos.mpr hp1).ne']
  nlinarith [congrArg (fun x : ℝ => primeCoeff N p * x) (Real.sq_sqrt hp0.le)]

theorem defect_nonneg (N : ℝ) {p : ℕ} (hp : p.Prime) : 0 ≤ defect N p := by
  rw [defect_eq N hp]
  have hpm : 0 ≤ (p : ℝ) - 1 := by
    have hh : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    linarith
  exact div_nonneg (primeCoeff_nonneg N p) (mul_nonneg (Real.sqrt_nonneg _) hpm)

theorem defect_closed {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) :
    defect N p = resonatorL N / (Real.log (p : ℝ) * (p : ℝ) * ((p : ℝ) - 1)) := by
  have hpr := prime_of_mem hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  rw [defect_eq N hpr, coefficient_on_active hp]
  field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.log_pos hp1).ne', hp0.ne', (sub_pos.mpr hp1).ne']
  <;> simp only [Real.sq_sqrt hp0.le]
  <;> ring

theorem log_prime_half {p : ℕ} (hp : p.Prime) : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hi : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by nlinarith)
  have hh := Real.one_sub_inv_le_log_of_pos hp0
  rw [← one_div] at hh
  linarith

theorem defectBudget_le {N : ℝ} (hL : 2 ≤ resonatorL N) :
    defectBudget N ≤ 4 / resonatorL N := by
  let L := resonatorL N
  let m := ⌊L ^ 2⌋₊
  have hL2 : 2 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hm2 : 2 ≤ m := Nat.le_floor (show (2 : ℝ) ≤ L ^ 2 by nlinarith [sq_nonneg (L - 2)])
  have htail := HardySupport.reciprocal_quadratic_tail (activePrimes N) hm2
    (fun p hp => Nat.floor_le_of_le (Finset.mem_filter.mp hp).2)
  have hlocal (p : ℕ) (hp : p ∈ activePrimes N) :
      defect N p ≤ 2 * L * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hpr := prime_of_mem hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hlog := log_prime_half hpr
    have hd : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp0 (sub_pos.mpr hp1)
    rw [defect_closed hp]
    have hc : L / Real.log (p : ℝ) ≤ 2 * L :=
      (div_le_iff₀ (Real.log_pos hp1)).mpr (by nlinarith)
    convert div_le_div_of_nonneg_right hc hd.le using 1 <;> dsimp only [L] <;> field_simp <;> ring
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hf := Nat.lt_floor_add_one (L ^ 2)
  change L ^ 2 < (m : ℝ) + 1 at hf
  have hden : L ^ 2 / 2 ≤ (m : ℝ) - 1 := by nlinarith [sq_nonneg (L - 2)]
  calc
    _ ≤ 2 * L * ∑ p ∈ activePrimes N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hlocal
    _ ≤ 2 * L * (1 / ((m : ℝ) - 1)) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ 4 / resonatorL N := by
      change 2 * L * (1 / ((m : ℝ) - 1)) ≤ 4 / L
      rw [mul_one_div]
      exact (div_le_div_iff₀ (by linarith) hL0).mpr (by nlinarith)

theorem slope_local_closed {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) :
    Real.log (p : ℝ) * (plus N p + minus N p) =
      resonatorL N * (1 / (p : ℝ) + 1 / ((p : ℝ) - 1)) := by
  have hpr := prime_of_mem hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  unfold plus minus
  rw [coefficient_on_active hp]
  field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.log_pos hp1).ne', hp0.ne', (sub_pos.mpr hp1).ne']
  <;> simp only [Real.sq_sqrt hp0.le]
  <;> ring

theorem slopeBudget_le (N : ℝ) : slopeBudget N ≤ envelope N := by
  have hL0 : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  have hU : 1 ≤ primeCutoff N := Real.one_le_exp (sq_nonneg _)
  have hsub : activePrimes N ⊆ Finset.Icc 1 ⌊primeCutoff N⌋₊ := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hrec := HardySupport.reciprocal_sum_le_log (activePrimes N) hU hsub
  have hlocal (p : ℕ) (hp : p ∈ activePrimes N) :
      Real.log (p : ℝ) * (plus N p + minus N p) ≤ 3 * resonatorL N * (1 / (p : ℝ)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem hp).two_le
    have hi : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) :=
      (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
    rw [slope_local_closed hp]
    have hh := add_le_add_left (mul_le_mul_of_nonneg_left hi hL0) (resonatorL N / (p : ℝ))
    convert hh using 1 <;> ring
  calc
    _ ≤ 3 * resonatorL N * ∑ p ∈ activePrimes N, 1 / (p : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hlocal
    _ ≤ 3 * resonatorL N * (1 + Real.log (primeCutoff N)) :=
      mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = envelope N := by simp [primeCutoff, envelope]

end HardyNearZeros.Numerator2PrimeWeights
end
end

/-! ## HardyNearZeros.Numerator2EulerBounds -/
section


/-! Uniform positivity and a relative zero-shift derivative bound for the
actual k-dependent Euler product. The arithmetic budgets are bounded in
PrimeWeights, rather than postulated as analytic inputs. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2EulerBounds
open Numerator2EulerFactors Numerator2EulerAtZero Numerator2PrimeWeights

theorem prime_of_index {N : ℝ} {Q p : ℕ} (hp : p ∈ indices N Q) : p.Prime :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

theorem supported_sum (N : ℝ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ resonatorPrimes N, p ∉ activePrimes N → f p = 0) :
    (∑ p ∈ resonatorPrimes N, f p) = ∑ p ∈ activePrimes N, f p :=
  (Finset.sum_subset (Finset.filter_subset _ _) hf).symm

theorem defect_sum_le (N : ℝ) (Q : ℕ) :
    (∑ p ∈ indices N Q, defect N p) ≤ defectBudget N := by
  have he := supported_sum N (defect N) (fun p hp hna => by
    simp [defect, minus, plus, coefficient_zero_of_not_active hp hna])
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p hp hn => defect_nonneg N (Finset.mem_filter.mp hp).2)).trans_eq he

theorem slope_sum_le (N : ℝ) (Q : ℕ) :
    (∑ p ∈ indices N Q, Real.log (p : ℝ) * (plus N p + minus N p)) ≤ slopeBudget N := by
  have he := supported_sum N (fun p => Real.log (p : ℝ) * (plus N p + minus N p))
    (fun p hp hna => by simp [minus, plus, coefficient_zero_of_not_active hp hna])
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p hp hn => mul_nonneg (Real.log_natCast_nonneg p)
      (add_nonneg (plus_nonneg N p) (minus_nonneg N (Finset.mem_filter.mp hp).2)))).trans_eq he

theorem defect_le_half {N : ℝ} (hL : 8 ≤ resonatorL N) {Q p : ℕ} (hp : p ∈ indices N Q) :
    defect N p ≤ 1 / 2 := by
  have hs := Finset.single_le_sum (fun q hq => defect_nonneg N (prime_of_index hq)) hp
  have hsum := (defect_sum_le N Q).trans (defectBudget_le (by linarith : 2 ≤ resonatorL N))
  have hlast : 4 / resonatorL N ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact hs.trans (hsum.trans hlast)

theorem weight_lower (N : ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    1 - defect N p ≤ weight N k p := by
  classical
  unfold weight defect
  split_ifs <;> nlinarith [minus_nonneg N hp]

theorem weight_ge_half {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) {p : ℕ}
    (hp : p ∈ indices N Q) : 1 / 2 ≤ weight N k p := by
  linarith [weight_lower N k (prime_of_index hp), defect_le_half hL hp]

theorem one_sub_sum_le_prod (s : Finset ℕ) (d w : ℕ → ℝ)
    (hd : ∀ p ∈ s, 0 ≤ d p ∧ d p ≤ 1) (hw : ∀ p ∈ s, 1 - d p ≤ w p) :
    1 - (∑ p ∈ s, d p) ≤ ∏ p ∈ s, w p := by
  classical
  revert hd hw
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert i s hi ih =>
    intro hd hw
    have hdi := hd i (Finset.mem_insert_self _ _)
    have hwi := hw i (Finset.mem_insert_self _ _)
    have hds := fun p hp => hd p (Finset.mem_insert_of_mem hp)
    have hws := fun p hp => hw p (Finset.mem_insert_of_mem hp)
    have hsum : 0 ≤ ∑ p ∈ s, d p := Finset.sum_nonneg (fun p hp => (hds p hp).1)
    have hprod : 0 ≤ ∏ p ∈ s, w p := Finset.prod_nonneg (fun p hp => by
      have := hws p hp; have := hds p hp; linarith)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1 - d i) * (1 - ∑ p ∈ s, d p) := by nlinarith [mul_nonneg hdi.1 hsum]
      _ ≤ (1 - d i) * ∏ p ∈ s, w p := mul_le_mul_of_nonneg_left (ih hds hws) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hwi hprod

theorem mass_ge_half {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) : 1 / 2 ≤ mass N Q k := by
  have hprod := one_sub_sum_le_prod (indices N Q) (defect N) (weight N k)
    (fun p hp => ⟨defect_nonneg N (prime_of_index hp), (defect_le_half hL hp).trans (by norm_num)⟩)
    (fun p hp => weight_lower N k (prime_of_index hp))
  have hsum := (defect_sum_le N Q).trans (defectBudget_le (by linarith : 2 ≤ resonatorL N))
  have hlast : 4 / resonatorL N ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  change 1 / 2 ≤ ∏ p ∈ indices N Q, weight N k p
  linarith

theorem localMoment_bounds (N : ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ localMoment N k p ∧ localMoment N k p ≤ Real.log (p : ℝ) * (plus N p + minus N p) := by
  classical
  unfold localMoment
  split_ifs
  · constructor
    · exact mul_nonneg (Real.log_natCast_nonneg p) (plus_nonneg N p)
    · nlinarith [mul_nonneg (Real.log_natCast_nonneg p) (minus_nonneg N hp)]
  · exact ⟨mul_nonneg (Real.log_natCast_nonneg p) (add_nonneg (plus_nonneg N p) (minus_nonneg N hp)), le_rfl⟩

theorem moment_nonneg {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) : 0 ≤ moment N Q k := by
  apply Finset.sum_nonneg
  intro p hp
  apply mul_nonneg _ (localMoment_bounds N k (prime_of_index hp)).1
  apply Finset.prod_nonneg
  intro q hq
  exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (weight_ge_half hL Q k (Finset.mem_of_mem_erase hq))

theorem moment_le {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) :
    moment N Q k ≤ 2 * mass N Q k * envelope N := by
  have hmass : 0 ≤ mass N Q k := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_ge_half hL Q k)
  have hlocal (p : ℕ) (hp : p ∈ indices N Q) :
      (∏ q ∈ (indices N Q).erase p, weight N k q) * localMoment N k p ≤
        2 * mass N Q k * (Real.log (p : ℝ) * (plus N p + minus N p)) := by
    have hprod : 0 ≤ ∏ q ∈ (indices N Q).erase p, weight N k q :=
      Finset.prod_nonneg (fun q hq => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
        (weight_ge_half hL Q k (Finset.mem_of_mem_erase hq)))
    have he : weight N k p * (∏ q ∈ (indices N Q).erase p, weight N k q) = mass N Q k := by
      exact Finset.mul_prod_erase (indices N Q) (weight N k) hp
    have hP : (∏ q ∈ (indices N Q).erase p, weight N k q) ≤ 2 * mass N Q k := by
      nlinarith [mul_le_mul_of_nonneg_right (weight_ge_half hL Q k hp) hprod]
    have hloc := localMoment_bounds N k (prime_of_index hp)
    exact (mul_le_mul_of_nonneg_left hloc.2 hprod).trans
      (mul_le_mul_of_nonneg_right hP (mul_nonneg (Real.log_natCast_nonneg p)
        (add_nonneg (plus_nonneg N p) (minus_nonneg N (prime_of_index hp)))))
  calc
    _ ≤ ∑ p ∈ indices N Q, 2 * mass N Q k * (Real.log (p : ℝ) * (plus N p + minus N p)) :=
      Finset.sum_le_sum hlocal
    _ = 2 * mass N Q k * ∑ p ∈ indices N Q, Real.log (p : ℝ) * (plus N p + minus N p) := by rw [Finset.mul_sum]
    _ ≤ 2 * mass N Q k * envelope N :=
      mul_le_mul_of_nonneg_left ((slope_sum_le N Q).trans (slopeBudget_le N)) (by positivity)

end HardyNearZeros.Numerator2EulerBounds
end
end

/-! ## HardyNearZeros.Numerator2ShiftFactors -/
section


/-! Shift-uniform estimates for individual P2 Euler factors. The plus-only
factors at primes dividing k are retained in the majorant. -/
noncomputable section
namespace HardyNearZeros.Numerator2ShiftFactors
open Numerator2EulerFactors Numerator2EulerAtZero Numerator2PrimeWeights
open Numerator2EulerBounds ResonatorExpansion

def baseFactor (N : ℝ) (k p : ℕ) : ℝ := if p ∣ k then 1 + plus N p else 1

def localSlope (N : ℝ) (p : ℕ) : ℝ :=
  Real.log (p : ℝ) * (plus N p + minus N p)

theorem baseFactor_ge_one (N : ℝ) (k p : ℕ) : 1 ≤ baseFactor N k p := by
  classical
  unfold baseFactor
  split_ifs <;> linarith [plus_nonneg N p]

theorem localSlope_nonneg (N : ℝ) {p : ℕ} (hp : p.Prime) : 0 ≤ localSlope N p :=
  mul_nonneg (Real.log_natCast_nonneg p) (add_nonneg (plus_nonneg N p) (minus_nonneg N hp))

theorem factorFirst_norm (N : ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) (δ : ℝ) :
    ‖factorFirst N k p δ‖ ≤ localSlope N p := by
  classical
  have ha := plus_nonneg N p
  have hb := minus_nonneg N hp
  have hl := Real.log_natCast_nonneg p
  have hsum := norm_add_le ((plus N p : ℂ) * wave p δ) ((minus N p : ℂ) * wave p (-δ))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb, wave_norm, mul_one] at hsum
  unfold factorFirst plusFirst mixedFirst localSlope
  split_ifs
  · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl, abs_of_nonneg ha, wave_norm, mul_one]
    nlinarith
  · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hsum hl

theorem factorSecond_norm (N : ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) (δ : ℝ) :
    ‖factorSecond N k p δ‖ ≤ Real.log (p : ℝ) * localSlope N p := by
  classical
  have ha := plus_nonneg N p
  have hb := minus_nonneg N hp
  have hl := Real.log_natCast_nonneg p
  have hsum := norm_sub_le ((plus N p : ℂ) * wave p δ) ((minus N p : ℂ) * wave p (-δ))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb, wave_norm, mul_one] at hsum
  unfold factorSecond plusSecond mixedSecond localSlope
  split_ifs
  · simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl, abs_of_nonneg ha, wave_norm, mul_one]
    nlinarith [mul_nonneg (sq_nonneg (Real.log (p : ℝ))) hb]
  · simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl]
    convert mul_le_mul_of_nonneg_left hsum (sq_nonneg (Real.log (p : ℝ))) using 1; ring

theorem factor_sub_zero_norm (N : ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) (δ : ℝ) :
    ‖factor N k p δ - factor N k p 0‖ ≤ |δ| * localSlope N p := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := factor N k p) (f' := factorFirst N k p)
    (fun x _ => (hasDerivAt_factor N k p x).hasDerivWithinAt)
    (fun x _ => factorFirst_norm N k hp x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ)
  simpa only [sub_zero, Real.norm_eq_abs, mul_comm] using hh

theorem factor_zero_norm_le {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) {p : ℕ}
    (hp : p ∈ indices N Q) : ‖factor N k p 0‖ ≤ baseFactor N k p := by
  classical
  have hw : 0 ≤ weight N k p := by linarith [weight_ge_half hL Q k hp]
  rw [factor_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have hd : plus N p ≤ minus N p := by
    have hh := defect_nonneg N (prime_of_index hp)
    unfold defect at hh
    linarith
  unfold weight baseFactor
  split_ifs <;> linarith [minus_nonneg N (prime_of_index hp)]

theorem factor_norm_le {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) {p : ℕ}
    (hp : p ∈ indices N Q) (δ : ℝ) :
    ‖factor N k p δ‖ ≤ baseFactor N k p + |δ| * localSlope N p := by
  have hh := norm_add_le (factor N k p δ - factor N k p 0) (factor N k p 0)
  rw [sub_add_cancel] at hh
  linarith [factor_sub_zero_norm N k (prime_of_index hp) δ, factor_zero_norm_le hL Q k hp]

theorem factor_norm_le_exp {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ) {p : ℕ}
    (hp : p ∈ indices N Q) (δ : ℝ) :
    ‖factor N k p δ‖ ≤ baseFactor N k p * Real.exp (|δ| * localSlope N p) := by
  have hb := baseFactor_ge_one N k p
  have hs := mul_nonneg (abs_nonneg δ) (localSlope_nonneg N (prime_of_index hp))
  have hexp := Real.add_one_le_exp (|δ| * localSlope N p)
  have hh := mul_le_mul_of_nonneg_left hexp (show 0 ≤ baseFactor N k p by linarith)
  have hcross := mul_nonneg (show 0 ≤ baseFactor N k p - 1 by linarith) hs
  have hf := factor_norm_le hL Q k hp δ
  nlinarith

theorem localSlope_sum_le (N : ℝ) (Q : ℕ) :
    (∑ p ∈ indices N Q, localSlope N p) ≤ envelope N :=
  (slope_sum_le N Q).trans (slopeBudget_le N)

theorem log_index_le_cap {N : ℝ} {Q p : ℕ} (hp : p ∈ indices N Q) :
    Real.log (p : ℝ) ≤ (Real.log (resonatorL N)) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_index hp).pos
  have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hp_le : (p : ℝ) ≤ primeCutoff N :=
    (by exact_mod_cast (Finset.mem_Icc.mp hmem).2 : (p : ℝ) ≤ ⌊primeCutoff N⌋₊).trans
      (Nat.floor_le (Real.exp_pos _).le)
  simpa only [primeCutoff, Real.log_exp] using Real.log_le_log hp0 hp_le

end HardyNearZeros.Numerator2ShiftFactors
end
end

/-! ## HardyNearZeros.Numerator2ShiftProducts -/
section


/-! Absolute derivative estimates for actual finite Euler products. Every
erased subproduct is controlled by the same k-dependent majorant, so no
division by an Euler factor or nonvanishing assumption is needed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2ShiftProducts
open Numerator2EulerFactors Numerator2EulerCalculus Numerator2PrimeWeights
open Numerator2EulerBounds Numerator2ShiftFactors

def baseProduct (N : ℝ) (Q k : ℕ) : ℝ := ∏ p ∈ indices N Q, baseFactor N k p

def majorant (N : ℝ) (Q k : ℕ) (δ : ℝ) : ℝ :=
  baseProduct N Q k * Real.exp (|δ| * envelope N)

theorem baseProduct_eq (N : ℝ) (Q k : ℕ) :
    baseProduct N Q k = ∏ p ∈ (indices N Q).filter (fun p => p ∣ k), (1 + plus N p) := by
  classical
  simp only [baseProduct, baseFactor, Finset.prod_filter]

theorem envelope_nonneg (N : ℝ) : 0 ≤ envelope N := by
  have hL : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  unfold envelope
  positivity

theorem baseProduct_nonneg (N : ℝ) (Q k : ℕ) : 0 ≤ baseProduct N Q k :=
  Finset.prod_nonneg (fun p _ => (by norm_num : (0 : ℝ) ≤ 1).trans (baseFactor_ge_one N k p))

theorem majorant_nonneg (N : ℝ) (Q k : ℕ) (δ : ℝ) : 0 ≤ majorant N Q k δ :=
  mul_nonneg (baseProduct_nonneg N Q k) (Real.exp_pos _).le

theorem prod_subset_le {s t : Finset ℕ} (h : t ⊆ s) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) (h1 : ∀ p ∈ s, 1 ≤ f p) :
    (∏ p ∈ t, f p) ≤ ∏ p ∈ s, f p := by
  let g (p : ℕ) : NNReal := ⟨f p, hf p⟩
  have hh : (∏ p ∈ t, g p) ≤ ∏ p ∈ s, g p :=
    Finset.prod_le_prod_of_subset_of_one_le' h (fun p hp _ => by exact_mod_cast h1 p hp)
  have hhR : ((∏ p ∈ t, g p : NNReal) : ℝ) ≤ ((∏ p ∈ s, g p : NNReal) : ℝ) := by exact_mod_cast hh
  simpa only [NNReal.coe_prod, g] using hhR

theorem localSlope_sum_subset (N : ℝ) (Q : ℕ) {t : Finset ℕ} (ht : t ⊆ indices N Q) :
    (∑ p ∈ t, localSlope N p) ≤ envelope N :=
  (Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun _ hp _ => localSlope_nonneg N (prime_of_index hp))).trans (localSlope_sum_le N Q)

theorem norm_product_subset {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ)
    {t : Finset ℕ} (ht : t ⊆ indices N Q) (δ : ℝ) :
    ‖∏ p ∈ t, factor N k p δ‖ ≤ majorant N Q k δ := by
  let f := fun p => baseFactor N k p * Real.exp (|δ| * localSlope N p)
  have hf0 (p : ℕ) : 0 ≤ f p :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (baseFactor_ge_one N k p)) (Real.exp_pos _).le
  have hf1 (p : ℕ) (hp : p ∈ indices N Q) : 1 ≤ f p := by
    have he := Real.one_le_exp (mul_nonneg (abs_nonneg δ) (localSlope_nonneg N (prime_of_index hp)))
    have hb := baseFactor_ge_one N k p
    dsimp [f]
    nlinarith
  calc
    _ = ∏ p ∈ t, ‖factor N k p δ‖ := norm_prod _ _
    _ ≤ ∏ p ∈ t, f p := Finset.prod_le_prod (fun p _ => norm_nonneg _)
      (fun p hp => factor_norm_le_exp hL Q k (ht hp) δ)
    _ ≤ ∏ p ∈ indices N Q, f p := prod_subset_le ht f hf0 hf1
    _ ≤ _ := by
      dsimp [f]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (localSlope_sum_le N Q) (abs_nonneg δ)))
        (baseProduct_nonneg N Q k)

theorem firstOn_norm_subset {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ)
    {t : Finset ℕ} (ht : t ⊆ indices N Q) (δ : ℝ) :
    ‖firstOn t N k δ‖ ≤ majorant N Q k δ * envelope N := by
  have hM := majorant_nonneg N Q k δ
  calc
    _ ≤ ∑ p ∈ t, ‖(∏ q ∈ t.erase p, factor N k q δ) * factorFirst N k p δ‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ t, majorant N Q k δ * localSlope N p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul]
      exact mul_le_mul (norm_product_subset hL Q k (t := t.erase p) (fun q hq => ht (Finset.mem_of_mem_erase hq)) δ)
        (factorFirst_norm N k (prime_of_index (ht hp)) δ) (norm_nonneg _) hM
    _ = majorant N Q k δ * ∑ p ∈ t, localSlope N p := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (localSlope_sum_subset N Q ht) hM

theorem secondOn_norm_subset {N : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ)
    {t : Finset ℕ} (ht : t ⊆ indices N Q) (δ : ℝ) :
    ‖secondOn t N k δ‖ ≤ majorant N Q k δ *
      ((envelope N) ^ 2 + (Real.log (resonatorL N)) ^ 2 * envelope N) := by
  have hM := majorant_nonneg N Q k δ
  have hE := envelope_nonneg N
  have hcap := sq_nonneg (Real.log (resonatorL N))
  have hlocal (p : ℕ) (hp : p ∈ t) :
      ‖firstOn (t.erase p) N k δ * factorFirst N k p δ +
        (∏ q ∈ t.erase p, factor N k q δ) * factorSecond N k p δ‖ ≤
      majorant N Q k δ * (envelope N + (Real.log (resonatorL N)) ^ 2) * localSlope N p := by
    have hpr := prime_of_index (ht hp)
    have hs := localSlope_nonneg N hpr
    have hsecond := (factorSecond_norm N k hpr δ).trans
      (mul_le_mul_of_nonneg_right (log_index_le_cap (ht hp)) hs)
    have h1 := mul_le_mul (firstOn_norm_subset hL Q k (t := t.erase p) (fun q hq => ht (Finset.mem_of_mem_erase hq)) δ)
      (factorFirst_norm N k hpr δ) (norm_nonneg _) (mul_nonneg hM hE)
    have h2 := mul_le_mul (norm_product_subset hL Q k (t := t.erase p) (fun q hq => ht (Finset.mem_of_mem_erase hq)) δ)
      hsecond (norm_nonneg _) hM
    rw [← norm_mul] at h1 h2
    exact (norm_add_le _ _).trans (by nlinarith only [h1, h2])
  calc
    _ ≤ ∑ p ∈ t, ‖firstOn (t.erase p) N k δ * factorFirst N k p δ +
        (∏ q ∈ t.erase p, factor N k q δ) * factorSecond N k p δ‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ t, majorant N Q k δ *
        (envelope N + (Real.log (resonatorL N)) ^ 2) * localSlope N p := Finset.sum_le_sum hlocal
    _ = majorant N Q k δ * (envelope N + (Real.log (resonatorL N)) ^ 2) *
        ∑ p ∈ t, localSlope N p := (Finset.mul_sum _ _ _).symm
    _ ≤ majorant N Q k δ * (envelope N + (Real.log (resonatorL N)) ^ 2) * envelope N :=
      mul_le_mul_of_nonneg_left (localSlope_sum_subset N Q ht) (by positivity)
    _ = _ := by ring

theorem majorant_le {N H : ℝ} (hH : 0 < H) (hE : envelope N ≤ H)
    (Q k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1 / H) :
    majorant N Q k δ ≤ baseProduct N Q k * Real.exp 1 := by
  have hh := mul_le_mul hδ hE (envelope_nonneg N) (by positivity : 0 ≤ 1 / H)
  have hs : |δ| * envelope N ≤ 1 := by simpa only [one_div_mul_cancel hH.ne'] using hh
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (baseProduct_nonneg N Q k)

end HardyNearZeros.Numerator2ShiftProducts
end
end
