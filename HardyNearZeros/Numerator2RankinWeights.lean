import HardyNearZeros.ResonatorExpansion
import HardyNearZeros.TwistedZerosXiFactor
import HardyNearZeros.Numerator2ShiftProducts
import HardyNearZeros.Numerator1Curvature

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2Prefactor -/
section



/-! The difference-of-powers prefactor shared by g1 and g2. The derivative
formulas are global in the real shift, including coincident endpoints. -/
noncomputable section
namespace HardyNearZeros.Numerator2Prefactor

def power (x δ : ℝ) : ℂ :=
  (x : ℂ) * Complex.exp ((-Complex.I * (Real.log x : ℂ)) * (δ : ℂ))
def powerFirst (x δ : ℝ) : ℂ := (-Complex.I * (Real.log x : ℂ)) * power x δ
def powerSecond (x δ : ℝ) : ℂ := -((Real.log x : ℂ) ^ 2) * power x δ
def pole (δ : ℝ) : ℂ := (1 - Complex.I * (δ : ℂ))⁻¹
def poleFirst (δ : ℝ) : ℂ := Complex.I * pole δ ^ 2
def poleSecond (δ : ℝ) : ℂ := -2 * pole δ ^ 3
def value (A B δ : ℝ) : ℂ := (power A δ - power B δ) * pole δ
def first (A B δ : ℝ) : ℂ :=
  (powerFirst A δ - powerFirst B δ) * pole δ + (power A δ - power B δ) * poleFirst δ
def second (A B δ : ℝ) : ℂ :=
  (powerSecond A δ - powerSecond B δ) * pole δ +
    2 * (powerFirst A δ - powerFirst B δ) * poleFirst δ + (power A δ - power B δ) * poleSecond δ
def logMoment (A B : ℝ) : ℝ := A * Real.log A - B * Real.log B - (A - B)

theorem pole_ne_zero (δ : ℝ) : 1 - Complex.I * (δ : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr

theorem hasDerivAt_power (x δ : ℝ) : HasDerivAt (power x) (powerFirst x δ) δ := by
  have h := ((((hasDerivAt_id δ).ofReal_comp).const_mul
    (-Complex.I * (Real.log x : ℂ))).cexp).const_mul (x : ℂ)
  convert h using 1 <;> dsimp only [power, powerFirst, id_eq] <;>
    simp only [Complex.ofReal_one, mul_one] <;> ring

theorem hasDerivAt_powerFirst (x δ : ℝ) : HasDerivAt (powerFirst x) (powerSecond x δ) δ := by
  have h := (hasDerivAt_power x δ).const_mul (-Complex.I * (Real.log x : ℂ))
  convert h using 1 <;> dsimp only [powerFirst, powerSecond] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem hasDerivAt_pole (δ : ℝ) : HasDerivAt pole (poleFirst δ) δ := by
  have h : HasDerivAt (fun z : ℂ => 1 - Complex.I * z) (-Complex.I) (δ : ℂ) := by
    simpa using ((hasDerivAt_id (δ : ℂ)).const_mul Complex.I).const_sub 1
  have hi := (h.inv (pole_ne_zero δ)).comp_ofReal
  convert hi using 1 <;> simp [poleFirst, pole, div_eq_mul_inv] <;> ring

theorem hasDerivAt_poleFirst (δ : ℝ) : HasDerivAt poleFirst (poleSecond δ) δ := by
  have h := ((hasDerivAt_pole δ).pow 2).const_mul Complex.I
  convert h using 1 <;> dsimp only [poleFirst, poleSecond] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem hasDerivAt_value (A B δ : ℝ) : HasDerivAt (value A B) (first A B δ) δ :=
  ((hasDerivAt_power A δ).sub (hasDerivAt_power B δ)).mul (hasDerivAt_pole δ)

theorem hasDerivAt_first (A B δ : ℝ) : HasDerivAt (first A B) (second A B δ) δ := by
  have h := (((hasDerivAt_powerFirst A δ).sub (hasDerivAt_powerFirst B δ)).mul
    (hasDerivAt_pole δ)).add (((hasDerivAt_power A δ).sub (hasDerivAt_power B δ)).mul
      (hasDerivAt_poleFirst δ))
  convert h using 1 <;> dsimp only [first, second, Pi.sub_apply] <;> ring

def model (A B : ℝ) : TwiceDifferentiableModel where
  value := value A B
  first := first A B
  second := second A B
  derivative := hasDerivAt_value A B
  secondDerivative := hasDerivAt_first A B

theorem power_eq_cpow {x : ℝ} (hx : 0 < x) (δ : ℝ) :
    power x δ = (x : ℂ) ^ (1 - Complex.I * (δ : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le]
  have he : (Real.log x : ℂ) * (1 - Complex.I * (δ : ℂ)) =
      (Real.log x : ℂ) + (-Complex.I * (Real.log x : ℂ)) * (δ : ℂ) := by ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx]
  rfl

theorem value_eq_cpow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (δ : ℝ) :
    value A B δ = ((A : ℂ) ^ (1 - Complex.I * (δ : ℂ)) -
      (B : ℂ) ^ (1 - Complex.I * (δ : ℂ))) / (1 - Complex.I * (δ : ℂ)) := by
  simp only [value, power_eq_cpow hA, power_eq_cpow hB, pole, div_eq_mul_inv]

theorem value_zero (A B : ℝ) : value A B 0 = ((A - B : ℝ) : ℂ) := by
  simp [value, power, pole]

theorem first_zero (A B : ℝ) : first A B 0 = -Complex.I * (logMoment A B : ℂ) := by
  simp only [first, powerFirst, power, poleFirst, pole, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, sub_zero, inv_one, one_pow]
  unfold logMoment
  push_cast
  ring

theorem value_self (A δ : ℝ) : value A A δ = 0 := by simp [value]
theorem first_self (A δ : ℝ) : first A A δ = 0 := by simp [first]
theorem second_self (A δ : ℝ) : second A A δ = 0 := by simp [second]

end HardyNearZeros.Numerator2Prefactor
end
end

/-! ## HardyNearZeros.Numerator2Candidate -/
section




/-! The complete finite M2 candidate with both k blocks and the current
Euler product. This constructs derivatives, not the analytic approximation.
The high block is strictly above the bulk cutoff, as in the original
moving-cutoff split; a repeated inclusive endpoint would double-count it. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2Candidate

def factorModel (N : ℝ) (Q k : ℕ) (A B : ℝ) : TwiceDifferentiableModel :=
  (Numerator2Prefactor.model A B).mul (Numerator2EulerCalculus.model N Q k)

theorem factorModel_value (N : ℝ) (Q k : ℕ) (A B δ : ℝ) :
    (factorModel N Q k A B).value δ =
      Numerator2Prefactor.value A B δ * Numerator2EulerFactors.value N Q k δ := rfl

theorem factorModel_first_zero (N : ℝ) (Q k : ℕ) (A B : ℝ) :
    ((factorModel N Q k A B).first 0).im =
      -Numerator2Prefactor.logMoment A B * Numerator2EulerAtZero.mass N Q k +
        (A - B) * Numerator2EulerAtZero.moment N Q k := by
  change (Numerator2Prefactor.first A B 0 * Numerator2EulerFactors.value N Q k 0 +
    Numerator2Prefactor.value A B 0 * Numerator2EulerCalculus.firstOn
      (Numerator2EulerFactors.indices N Q) N k 0).im = _
  rw [Numerator2Prefactor.first_zero, Numerator2Prefactor.value_zero,
    Numerator2EulerAtZero.value_zero, Numerator2EulerAtZero.first_zero]
  simp

def upperEndpoint (T : ℝ) (k : ℕ) : ℝ := T / (Real.pi * (k : ℝ))
def lowerEndpoint (c : ℝ) (e k : ℕ) : ℝ :=
  (k : ℝ) ^ (c / (1 - c)) * (e : ℝ) ^ (1 / (1 - c))
def bulkCutoff (T c : ℝ) (e : ℕ) : ℝ := (T / (2 * Real.pi)) ^ (1 - c) / (e : ℝ)
def upperCutoff (T c : ℝ) (e : ℕ) : ℝ := (T / Real.pi) ^ (1 - c) / (e : ℝ)
def highIndices (T c : ℝ) (e : ℕ) : Finset ℕ :=
  (positiveIntegersUpTo (upperCutoff T c e)).filter (fun k => bulkCutoff T c e < (k : ℝ))

def g1 (N T : ℝ) (Q k : ℕ) : TwiceDifferentiableModel :=
  factorModel N Q k (upperEndpoint T k) (upperEndpoint T k / 2)
def g2 (N T c : ℝ) (Q e k : ℕ) : TwiceDifferentiableModel :=
  factorModel N Q k (upperEndpoint T k) (lowerEndpoint c e k)
def block (N T c : ℝ) (d e : ℕ) : TwiceDifferentiableModel :=
  (TwiceDifferentiableModel.finiteSum (positiveIntegersUpTo (bulkCutoff T c e))
    (fun k => g1 N T (d * e) k)).add
      (TwiceDifferentiableModel.finiteSum (highIndices T c e) (fun k => g2 N T c (d * e) e k))
def model (N T c : ℝ) : TwiceDifferentiableModel :=
  (TwiceDifferentiableModel.finiteSum (positiveIntegersUpTo N) (fun d =>
    TwiceDifferentiableModel.scale (((resonatorCoeff N d) ^ 2 : ℝ) : ℂ)
      (TwiceDifferentiableModel.finiteSum (Numerator1PositiveSlice.coprimeIndices N d) (fun e =>
        TwiceDifferentiableModel.scale ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ)
          (block N T c d e))))).neg

theorem model_value (N T c δ : ℝ) :
    (model N T c).value δ =
      -(∑ d ∈ positiveIntegersUpTo N, (((resonatorCoeff N d) ^ 2 : ℝ) : ℂ) *
        ∑ e ∈ Numerator1PositiveSlice.coprimeIndices N d,
          ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
            ((∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e), (g1 N T (d * e) k).value δ) +
             ∑ k ∈ highIndices T c e, (g2 N T c (d * e) e k).value δ)) := rfl

theorem model_derivatives (N T c δ : ℝ) :
    HasDerivAt (model N T c).value ((model N T c).first δ) δ ∧
      HasDerivAt (model N T c).first ((model N T c).second δ) δ :=
  ⟨(model N T c).derivative δ, (model N T c).secondDerivative δ⟩

theorem iterated_deriv_model (N T c δ : ℝ) :
    deriv (deriv (model N T c).value) δ = (model N T c).second δ := by
  have he : deriv (model N T c).value = (model N T c).first := by
    funext t
    exact ((model N T c).derivative t).deriv
  rw [he]
  exact ((model N T c).secondDerivative δ).deriv

end HardyNearZeros.Numerator2Candidate
end
end

/-! ## HardyNearZeros.Numerator2CompletedEuler -/
section




/-! Exact completed Euler identity for actual resonator/Mobius/totient
kernels. The common prime support is finite and squarefree. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2CompletedEuler
open Numerator2ArithmeticKernels Numerator2EulerFactors Numerator2EulerBounds

def supportProduct (N : ℝ) (Q : ℕ) : ℕ := ∏ p ∈ indices N Q, p

def completed (N : ℝ) (Q k : ℕ) (δ : ℝ) : ℂ :=
  ∑ a ∈ (supportProduct N Q).divisors,
    ∑ b ∈ (supportProduct N Q / a).divisors,
      positive N δ a * coprimePart k (negative N δ) b

theorem support_squarefree (N : ℝ) (Q : ℕ) : Squarefree (supportProduct N Q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime_of_index hp) (prime_of_index hq)).mpr hne)
  · intro p hp
    exact (prime_of_index hp).squarefree

theorem support_primeFactors (N : ℝ) (Q : ℕ) :
    (supportProduct N Q).primeFactors = indices N Q :=
  Nat.primeFactors_prod (fun _ hp => prime_of_index hp)

theorem convolution_prime {f g : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (hp : p.Prime) : (f * g) p = f p + g p := by
  have hh := hf.prodPrimeFactors_add_of_squarefree hg hp.squarefree
  simpa only [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    ArithmeticFunction.add_apply, hp.primeFactors, Finset.prod_singleton] using hh.symm

theorem completed_product {f g : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {D : ℕ} (hD : Squarefree D) :
    (∏ p ∈ D.primeFactors, (1 + f p + g p)) =
      ∑ a ∈ D.divisors, ∑ b ∈ (D / a).divisors, f a * g b := by
  have hh := (hf.mul hg).prodPrimeFactors_one_add_of_squarefree hD
  have hprod : (∏ p ∈ D.primeFactors, (1 + f p + g p)) =
      ∏ p ∈ D.primeFactors, (1 + (f * g) p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [convolution_prime hf hg (Nat.prime_of_mem_primeFactors hp)]
    ring
  rw [hprod, hh, ← ArithmeticFunction.coe_zeta_mul_apply]
  have he : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (f * g)) =
      f * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * g) := by ac_rfl
  rw [he, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => f a * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * g) b)]
  simp only [ArithmeticFunction.coe_zeta_mul_apply, Finset.mul_sum]

theorem value_eq_completed (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    value N Q k δ = completed N Q k δ := by
  have hh := completed_product (positive_multiplicative N δ)
    (coprimePart_multiplicative k (negative_multiplicative N δ)) (support_squarefree N Q)
  rw [support_primeFactors] at hh
  unfold value completed
  rw [← hh]
  apply Finset.prod_congr rfl
  intro p hp
  exact factor_eq N δ k (prime_of_index hp)

theorem completed_explicit (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    completed N Q k δ =
      ∑ a ∈ (supportProduct N Q).divisors,
        ∑ b ∈ (supportProduct N Q / a).divisors,
          if Nat.Coprime b k then
            (((resonatorCoeff N a / Real.sqrt (a : ℝ) : ℝ) : ℂ) * ResonatorExpansion.wave a δ) *
              (((resonatorCoeff N b * Real.sqrt (b : ℝ) : ℝ) : ℂ) *
                (ArithmeticFunction.moebius b : ℂ) / (Nat.totient b : ℂ) *
                  ResonatorExpansion.wave b (-δ))
          else 0 := by
  classical
  simp only [completed, coprimePart_apply, positive_apply, negative_apply, mul_ite, mul_zero]

theorem factor_value_completed (N A B : ℝ) (Q k : ℕ) (δ : ℝ) :
    (Numerator2Candidate.factorModel N Q k A B).value δ =
      Numerator2Prefactor.value A B δ * completed N Q k δ := by
  rw [Numerator2Candidate.factorModel_value, value_eq_completed]

theorem model_value_completed (N T c δ : ℝ) :
    (Numerator2Candidate.model N T c).value δ =
      -(∑ d ∈ positiveIntegersUpTo N, (((resonatorCoeff N d) ^ 2 : ℝ) : ℂ) *
        ∑ e ∈ Numerator1PositiveSlice.coprimeIndices N d,
          ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
            ((∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.bulkCutoff T c e),
                Numerator2Prefactor.value (Numerator2Candidate.upperEndpoint T k)
                  (Numerator2Candidate.upperEndpoint T k / 2) δ * completed N (d * e) k δ) +
              ∑ k ∈ Numerator2Candidate.highIndices T c e,
                Numerator2Prefactor.value (Numerator2Candidate.upperEndpoint T k)
                  (Numerator2Candidate.lowerEndpoint c e k) δ * completed N (d * e) k δ)) := by
  simp only [Numerator2Candidate.model_value, Numerator2Candidate.g1, Numerator2Candidate.g2,
    factor_value_completed]

end HardyNearZeros.Numerator2CompletedEuler
end
end

/-! ## HardyNearZeros.Numerator2CompletedSupport -/
section


/-! Support and convergence of the actual completed coprime double sum.
The infinite notation is justified by exact finite support, not by an
assumed summability or an approximation to the numerator. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2CompletedSupport
open Numerator2ArithmeticKernels Numerator2EulerFactors Numerator2EulerBounds
open Numerator2CompletedEuler

def pairTerm (N : ℝ) (Q k : ℕ) (δ : ℝ) (a b : ℕ) : ℂ :=
  if Nat.Coprime a b ∧ Nat.Coprime a Q ∧ Nat.Coprime b Q ∧ Nat.Coprime b k then
    positive N δ a * negative N δ b else 0

theorem support_coprime (N : ℝ) (Q : ℕ) : Nat.Coprime (supportProduct N Q) Q := by
  apply Nat.Coprime.prod_left
  intro p hp
  exact (prime_of_index hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2

theorem prime_mem_indices {N : ℝ} {Q n p : ℕ} (hr : resonatorCoeff N n ≠ 0)
    (hc : Nat.Coprime n Q) (hp : p ∈ n.primeFactors) : p ∈ indices N Q := by
  classical
  have hpc := Numerator1Correction.primeCoeff_ne_zero_of_resonatorCoeff_ne_zero hr hp
  have hs : p.Prime ∧ (resonatorL N) ^ 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ primeCutoff N := by
    by_contra hh
    simp [primeCoeff, hh] at hpc
  have hpQ : ¬p ∣ Q := hs.1.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  change p ∈ (resonatorPrimes N).filter (fun p => ¬p ∣ Q)
  refine Finset.mem_filter.mpr ⟨?_, hpQ⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.1.one_lt.le, Nat.le_floor hs.2.2⟩, hs.1⟩

theorem nonzero_support {N : ℝ} {Q n : ℕ} (hr : resonatorCoeff N n ≠ 0)
    (hc : Nat.Coprime n Q) : n ∈ (supportProduct N Q).divisors := by
  have hs := Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr
  have hh : (∏ p ∈ n.primeFactors, p) ∣ supportProduct N Q :=
    Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => Finset.dvd_prod_of_mem id (prime_mem_indices hr hc hp))
  rw [Nat.prod_primeFactors_of_squarefree hs] at hh
  exact Nat.mem_divisors.mpr ⟨hh, (support_squarefree N Q).ne_zero⟩

theorem coefficient_zero {N : ℝ} {Q n : ℕ} (hc : Nat.Coprime n Q)
    (hn : n ∉ (supportProduct N Q).divisors) : resonatorCoeff N n = 0 := by
  by_contra hr
  exact hn (nonzero_support hr hc)

theorem pairTerm_zero_left {N : ℝ} {Q k a : ℕ} (δ : ℝ)
    (ha : a ∉ (supportProduct N Q).divisors) (b : ℕ) : pairTerm N Q k δ a b = 0 := by
  classical
  unfold pairTerm
  split_ifs with hh
  · rw [positive_apply, coefficient_zero hh.2.1 ha]
    simp
  · rfl

theorem pairTerm_zero_right {N : ℝ} {Q k b : ℕ} (δ : ℝ)
    (hb : b ∉ (supportProduct N Q).divisors) (a : ℕ) : pairTerm N Q k δ a b = 0 := by
  classical
  unfold pairTerm
  split_ifs with hh
  · rw [negative_apply, coefficient_zero hh.2.2.1 hb]
    simp
  · rfl

theorem divisors_quotient {D a : ℕ} (hD : Squarefree D) (ha : a ∣ D) :
    (D / a).divisors = D.divisors.filter (fun b => Nat.Coprime a b) := by
  classical
  have hquot : D / a ≠ 0 := (hD.squarefree_of_dvd (Nat.div_dvd_of_dvd ha)).ne_zero
  ext b
  constructor
  · intro hb
    have hmul : a * b ∣ D := (Nat.dvd_div_iff_mul_dvd ha).mp (Nat.dvd_of_mem_divisors hb)
    have hbD : b ∣ D := (dvd_mul_left b a).trans hmul
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hbD, hD.ne_zero⟩,
      Nat.coprime_of_squarefree_mul (hD.squarefree_of_dvd hmul)⟩
  · intro hb
    obtain ⟨hb, hcop⟩ := Finset.mem_filter.mp hb
    have hmul := hcop.mul_dvd_of_dvd_of_dvd ha (Nat.dvd_of_mem_divisors hb)
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd ha).mpr hmul, hquot⟩

theorem completed_eq_pairSum (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    completed N Q k δ = ∑ a ∈ (supportProduct N Q).divisors,
      ∑ b ∈ (supportProduct N Q).divisors, pairTerm N Q k δ a b := by
  classical
  unfold completed
  apply Finset.sum_congr rfl
  intro a ha
  rw [divisors_quotient (support_squarefree N Q) (Nat.dvd_of_mem_divisors ha), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  have hAQ := (support_coprime N Q).of_dvd_left (Nat.dvd_of_mem_divisors ha)
  have hBQ := (support_coprime N Q).of_dvd_left (Nat.dvd_of_mem_divisors hb)
  simp only [pairTerm, coprimePart_apply]
  split_ifs <;> simp_all

theorem tsum_eq_completed (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    (∑' a : ℕ, ∑' b : ℕ, pairTerm N Q k δ a b) = completed N Q k δ := by
  rw [completed_eq_pairSum]
  rw [tsum_eq_sum (s := (supportProduct N Q).divisors) (fun a ha => by
    simp only [pairTerm_zero_left δ ha, tsum_zero])]
  apply Finset.sum_congr rfl
  intro a ha
  exact tsum_eq_sum (fun b hb => pairTerm_zero_right δ hb a)

theorem completed_euler_identity (N : ℝ) (Q k : ℕ) (δ : ℝ) :
    (∑' a : ℕ, ∑' b : ℕ,
      if Nat.Coprime a b ∧ Nat.Coprime a Q ∧ Nat.Coprime b Q ∧ Nat.Coprime b k then
        positive N δ a * negative N δ b else 0) = value N Q k δ := by
  exact (tsum_eq_completed N Q k δ).trans (value_eq_completed N Q k δ).symm

end HardyNearZeros.Numerator2CompletedSupport
end
end

/-! ## HardyNearZeros.Numerator2PrefactorBounds -/
section


/-! The negative g1 prefactor slope, before multiplication by the Euler
product. This is an explicit finite inequality, not an asymptotic input. -/
noncomputable section
namespace HardyNearZeros.Numerator2PrefactorBounds
open Numerator2Prefactor

theorem logMoment_half {A : ℝ} (hA : 0 < A) :
    logMoment A (A / 2) = A / 2 * (Real.log A + Real.log 2 - 1) := by
  unfold logMoment
  rw [Real.log_div hA.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem logMoment_half_lower {A : ℝ} (hA : 0 < A) (hlog : 2 ≤ Real.log A) :
    A * Real.log A / 4 ≤ logMoment A (A / 2) := by
  rw [logMoment_half hA]
  have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg hA.le h2, mul_nonneg hA.le (sub_nonneg.mpr hlog)]

theorem first_half_im_le {A : ℝ} (hA : 0 < A) (hlog : 2 ≤ Real.log A) :
    (first A (A / 2) 0).im ≤ -(A * Real.log A / 4) := by
  have h := logMoment_half_lower hA hlog
  rw [first_zero]
  simpa using neg_le_neg h

end HardyNearZeros.Numerator2PrefactorBounds
end
end

/-! ## HardyNearZeros.Numerator2FactorSlopes -/
section




/-! Quantitative zero-shift slopes for the actual g1/g2 factors. The
explicit logarithmic buffers will be discharged from the paper's height
and index ranges; no asymptotic estimate is assumed in these finite lemmas. -/
noncomputable section
namespace HardyNearZeros.Numerator2FactorSlopes
open Numerator2PrimeWeights Numerator2EulerAtZero Numerator2EulerBounds
open Numerator2Prefactor Numerator2Candidate

theorem logMoment_lower {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A - B) * Real.log B ≤ logMoment A B := by
  have hh := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos hA hB)) hA.le
  rw [Real.log_div hA.ne' hB.ne', inv_div] at hh
  have he : A * (1 - B / A) = A - B := by field_simp <;> ring
  rw [he] at hh
  unfold logMoment
  nlinarith

theorem half_slope {N A : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ)
    (hA : 0 < A) (hlog : 2 ≤ Real.log A) (hE : envelope N ≤ Real.log A / 8) :
    ((factorModel N Q k A (A / 2)).first 0).im ≤ -(A * Real.log A / 16) := by
  have hmass := mass_ge_half hL Q k
  have hm0 : 0 ≤ mass N Q k := by linarith
  have hV := moment_le hL Q k
  have hLM := Numerator2PrefactorBounds.logMoment_half_lower hA hlog
  have h1 := mul_le_mul_of_nonneg_right hLM hm0
  have h2 := mul_le_mul_of_nonneg_left hV (show 0 ≤ A / 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hE (mul_nonneg hA.le hm0)
  have h4 := mul_le_mul_of_nonneg_left hmass (show 0 ≤ A * Real.log A by positivity)
  rw [factorModel_first_zero]
  nlinarith

theorem interval_slope_nonpos {N A B : ℝ} (hL : 8 ≤ resonatorL N) (Q k : ℕ)
    (hB : 1 ≤ B) (hBA : B ≤ A) (hE : envelope N ≤ Real.log B / 2) :
    ((factorModel N Q k A B).first 0).im ≤ 0 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hm0 : 0 ≤ mass N Q k := by linarith [mass_ge_half hL Q k]
  have hV := moment_le hL Q k
  have hE' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * mass N Q k by positivity)
  have hVm : moment N Q k ≤ mass N Q k * Real.log B := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right (logMoment_lower hA0 hB0) hm0
  have h2 := mul_le_mul_of_nonneg_left hVm (sub_nonneg.mpr hBA)
  rw [factorModel_first_zero]
  nlinarith

end HardyNearZeros.Numerator2FactorSlopes
end
end

/-! ## HardyNearZeros.Numerator2HeightBounds -/
section


/-! Elementary large-height bounds for P2. All thresholds precede N and the
finite Euler indices. These discharge the small Euler-derivative budget;
the endpoint ranges and global numerator estimates are separate steps. -/
noncomputable section
namespace HardyNearZeros.Numerator2HeightBounds
open Filter Numerator2PrimeWeights
open scoped Topology

theorem log_bounds {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    1 ≤ Real.log N ∧ 1 ≤ Real.log (Real.log N) := by
  have hh : Real.exp 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN
  refine ⟨?_, ?_⟩
  · linarith [Real.add_one_le_exp (1 : ℝ)]
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hh

theorem resonatorL_bounds {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    1 ≤ resonatorL N ∧ resonatorL N ≤ Real.log N := by
  obtain ⟨hx, hu⟩ := log_bounds hN
  have hs : (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) :=
    Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  have hmul := mul_le_mul hx hu (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log N)) (by linarith : 0 ≤ Real.log N)
  constructor <;> nlinarith

theorem resonatorL_mono {M N : ℝ} (hM : Real.exp (Real.exp 1) ≤ M) (hMN : M ≤ N) :
    resonatorL M ≤ resonatorL N := by
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  have hx := Real.log_le_log hM0 hMN
  have hh := log_bounds hM
  exact Real.sqrt_le_sqrt (mul_le_mul hx
    (Real.log_le_log (by linarith : 0 < Real.log M) hx)
    (by linarith) (by linarith))

theorem envelope_mono {M N : ℝ} (hM : Real.exp (Real.exp 1) ≤ M) (hMN : M ≤ N) :
    envelope M ≤ envelope N := by
  have hLM := (resonatorL_bounds hM).1
  have hLN := resonatorL_mono hM hMN
  have hlog := Real.log_le_log (by linarith : 0 < resonatorL M) hLN
  have hlog0 := Real.log_nonneg hLM
  have hLN0 : 0 ≤ resonatorL N := by linarith
  unfold envelope
  gcongr

theorem envelope_le_majorant {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    envelope N ≤ 6 * Real.sqrt (Real.log N * (Real.log (Real.log N)) ^ 5) := by
  obtain ⟨hx, hu⟩ := log_bounds hN
  obtain ⟨hL1, hLx⟩ := resonatorL_bounds hN
  have hL0 : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  have hlog0 := Real.log_nonneg hL1
  have hlog := Real.log_le_log (by linarith : 0 < resonatorL N) hLx
  have hs : (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) :=
    Real.sq_sqrt (by positivity)
  have hcoef : 1 + (Real.log (resonatorL N)) ^ 2 ≤
      2 * (Real.log (Real.log N)) ^ 2 := by nlinarith
  have he : (resonatorL N * (Real.log (Real.log N)) ^ 2) ^ 2 =
      Real.log N * (Real.log (Real.log N)) ^ 5 := by
    calc
      _ = (resonatorL N) ^ 2 * (Real.log (Real.log N)) ^ 4 := by ring
      _ = _ := by rw [hs]; ring
  have hroot : resonatorL N * (Real.log (Real.log N)) ^ 2 =
      Real.sqrt (Real.log N * (Real.log (Real.log N)) ^ 5) := by
    rw [← he, Real.sqrt_sq (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hcoef hL0
  unfold envelope
  nlinarith [hroot]

theorem envelope_div_le {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    envelope N / Real.log N ≤
      6 * Real.sqrt ((Real.log (Real.log N)) ^ 5 / Real.log N) := by
  obtain ⟨hx, hu⟩ := log_bounds hN
  have hx0 : 0 < Real.log N := by linarith
  have he : Real.sqrt (Real.log N * (Real.log (Real.log N)) ^ 5) / Real.log N =
      Real.sqrt ((Real.log (Real.log N)) ^ 5 / Real.log N) := by
    calc
      _ = Real.sqrt (Real.log N * (Real.log (Real.log N)) ^ 5) /
          Real.sqrt ((Real.log N) ^ 2) := by rw [Real.sqrt_sq hx0.le]
      _ = Real.sqrt ((Real.log N * (Real.log (Real.log N)) ^ 5) /
          (Real.log N) ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = _ := by congr 1; field_simp
  have hh := div_le_div_of_nonneg_right (envelope_le_majorant hN) hx0.le
  simpa only [mul_div_assoc, he] using hh

theorem envelope_ratio_tendsto_zero :
    Tendsto (fun T : ℝ => envelope T / Real.log T) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℝ => (Real.log (Real.log T)) ^ 5 / Real.log T)
      atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, Function.comp_apply] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 (by norm_num)).comp Real.tendsto_log_atTop
  have hmajor : Tendsto (fun T : ℝ =>
      6 * Real.sqrt ((Real.log (Real.log T)) ^ 5 / Real.log T)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hpow.sqrt.const_mul 6
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with T hT
    have hh := log_bounds hT
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity))
      (by linarith)
  · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with T hT
    exact envelope_div_le hT

theorem eventually_envelope_small {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, Real.exp (Real.exp 1) ≤ N → N ≤ T →
      envelope N ≤ eta * Real.log T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    envelope_ratio_tendsto_zero.eventually (gt_mem_nhds heta)] with T hT hh
  intro N hN hNT
  exact (envelope_mono hN hNT).trans
    (((div_lt_iff₀ (Real.log_pos hT)).mp hh).le)

theorem resonatorL_ge_eight {N : ℝ}
    (hN : Real.exp (Real.exp 1) ≤ N) (h64 : Real.exp 64 ≤ N) :
    8 ≤ resonatorL N := by
  obtain ⟨hx, hu⟩ := log_bounds hN
  have hx64 : 64 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h64
  have hs : (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) :=
    Real.sq_sqrt (by positivity)
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ Real.log N by linarith)
  have h0 : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  nlinarith

theorem eventually_uniform_budgets {epsilon eta : ℝ} (he : 0 < epsilon) (heta : 0 < eta) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      8 ≤ resonatorL N ∧ envelope N ≤ eta * Real.log T := by
  filter_upwards [eventually_envelope_small heta,
    (tendsto_rpow_atTop he).eventually_ge_atTop (max (Real.exp (Real.exp 1)) (Real.exp 64))]
    with T hsmall hlarge
  intro N hN hNT
  have hlargeN := hlarge.trans hN
  have hbase := (le_max_left _ _).trans hlargeN
  exact ⟨resonatorL_ge_eight hbase ((le_max_right _ _).trans hlargeN), hsmall N hbase hNT⟩

theorem uniform_budgets {epsilon eta : ℝ} (he : 0 < epsilon) (heta : 0 < eta) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → T ^ epsilon ≤ N → N ≤ T →
      8 ≤ resonatorL N ∧ envelope N ≤ eta * Real.log T := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_uniform_budgets he heta)
  exact ⟨max 2 T1, le_max_left _ _, fun T N hT hN hNT =>
    hT1 T ((le_max_right _ _).trans hT) N hN hNT⟩

end HardyNearZeros.Numerator2HeightBounds
end
end

/-! ## HardyNearZeros.Numerator2EndpointBounds -/
section


/-! Endpoint geometry of the two disjoint k blocks in P2. In particular,
the high block has 1 <= B <= A and no division by A-B is required. -/
noncomputable section
namespace HardyNearZeros.Numerator2EndpointBounds
open Filter Numerator2Candidate Numerator2PrimeWeights Numerator2HeightBounds
open scoped Topology

theorem log_index_upper {T b c e k : ℝ} (hT : 0 < T) (hb : 0 < b)
    (he : 0 < e) (hk : 0 < k) (hcut : k ≤ (T / b) ^ (1 - c) / e) :
    Real.log k + Real.log e ≤ (1 - c) * (Real.log T - Real.log b) := by
  have hh := Real.log_le_log (mul_pos hk he) ((le_div_iff₀ he).mp hcut)
  simpa only [Real.log_mul hk.ne' he.ne', Real.log_rpow (div_pos hT hb),
    Real.log_div hT.ne' hb.ne'] using hh

theorem log_index_lower {T b c e k : ℝ} (hT : 0 < T) (hb : 0 < b)
    (he : 0 < e) (hk : 0 < k) (hcut : (T / b) ^ (1 - c) / e ≤ k) :
    (1 - c) * (Real.log T - Real.log b) ≤ Real.log k + Real.log e := by
  have hh := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hT hb) _)
    ((div_le_iff₀ he).mp hcut)
  simpa only [Real.log_mul hk.ne' he.ne', Real.log_rpow (div_pos hT hb),
    Real.log_div hT.ne' hb.ne'] using hh

theorem upperEndpoint_pos {T : ℝ} {k : ℕ} (hT : 0 < T) (hk : 0 < (k : ℝ)) :
    0 < upperEndpoint T k := div_pos hT (mul_pos Real.pi_pos hk)

theorem lowerEndpoint_pos {c : ℝ} {e k : ℕ} (he : 0 < (e : ℝ)) (hk : 0 < (k : ℝ)) :
    0 < lowerEndpoint c e k :=
  mul_pos (Real.rpow_pos_of_pos hk _) (Real.rpow_pos_of_pos he _)

theorem log_upperEndpoint {T : ℝ} {k : ℕ} (hT : 0 < T) (hk : 0 < (k : ℝ)) :
    Real.log (upperEndpoint T k) = Real.log T - Real.log Real.pi - Real.log (k : ℝ) := by
  unfold upperEndpoint
  rw [Real.log_div hT.ne' (mul_pos Real.pi_pos hk).ne', Real.log_mul Real.pi_ne_zero hk.ne']
  ring

theorem log_lowerEndpoint {c : ℝ} {e k : ℕ} (hc : c < 1)
    (he : 0 < (e : ℝ)) (hk : 0 < (k : ℝ)) :
    (1 - c) * Real.log (lowerEndpoint c e k) = c * Real.log (k : ℝ) + Real.log (e : ℝ) := by
  unfold lowerEndpoint
  rw [Real.log_mul (Real.rpow_pos_of_pos hk _).ne' (Real.rpow_pos_of_pos he _).ne',
    Real.log_rpow hk, Real.log_rpow he]
  field_simp [(sub_pos.mpr hc).ne']

theorem endpoint_order {T c : ℝ} {e k : ℕ} (hT : 0 < T) (hc : c < 1)
    (he : 0 < (e : ℝ)) (hk : 0 < (k : ℝ))
    (hcut : (k : ℝ) ≤ upperCutoff T c e) :
    lowerEndpoint c e k ≤ upperEndpoint T k := by
  have hidx := log_index_upper hT Real.pi_pos he hk hcut
  have hA := log_upperEndpoint hT hk
  have hB := log_lowerEndpoint hc he hk
  apply (Real.log_le_log_iff (lowerEndpoint_pos he hk) (upperEndpoint_pos hT hk)).mp
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hc)).mp
  nlinarith

theorem upperEndpoint_log_lower {T c : ℝ} {e k : ℕ} (hT : 0 < T) (hc : 0 < c)
    (he : 1 ≤ (e : ℝ)) (hk : 0 < (k : ℝ))
    (hcut : (k : ℝ) ≤ upperCutoff T c e) (hpi : Real.log Real.pi ≤ Real.log T / 2) :
    c / 2 * Real.log T ≤ Real.log (upperEndpoint T k) := by
  have hidx := log_index_upper hT Real.pi_pos (by linarith : 0 < (e : ℝ)) hk hcut
  have hA := log_upperEndpoint hT hk
  have he0 := Real.log_nonneg he
  have hh := mul_le_mul_of_nonneg_left hpi hc.le
  nlinarith

theorem lowerEndpoint_log_lower {T c : ℝ} {e k : ℕ} (hT : 0 < T)
    (hc : 0 < c) (hc1 : c < 1) (he : 1 ≤ (e : ℝ)) (hk : 0 < (k : ℝ))
    (hcut : bulkCutoff T c e ≤ (k : ℝ))
    (hpi : Real.log (2 * Real.pi) ≤ Real.log T / 2) :
    c / 2 * Real.log T ≤ Real.log (lowerEndpoint c e k) := by
  have hidx := log_index_lower hT (by positivity : 0 < 2 * Real.pi)
    (by linarith : 0 < (e : ℝ)) hk hcut
  have hB := log_lowerEndpoint hc1 (by linarith : 0 < (e : ℝ)) hk
  have hs := mul_le_mul_of_nonneg_left hidx hc.le
  have hlogB : c * (Real.log T - Real.log (2 * Real.pi)) ≤
      Real.log (lowerEndpoint c e k) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hc1)).mp
    nlinarith [mul_nonneg (sub_pos.mpr hc1).le (Real.log_nonneg he)]
  have hh := mul_le_mul_of_nonneg_left hpi hc.le
  nlinarith

theorem bulkCutoff_le_upperCutoff {T c : ℝ} (hT : 0 ≤ T) (hc : c ≤ 1) (e : ℕ) :
    bulkCutoff T c e ≤ upperCutoff T c e := by
  unfold bulkCutoff upperCutoff
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg e)
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.pi) Real.pi_pos).mpr
  nlinarith [Real.pi_pos]

end HardyNearZeros.Numerator2EndpointBounds
end
end

/-! ## HardyNearZeros.Numerator2PrefactorNorms -/
section


/-! Absolute bounds for the interval prefactor and its two derivatives.
All estimates are uniform for every real shift and include A=B. -/
noncomputable section
namespace HardyNearZeros.Numerator2PrefactorNorms
open Numerator2Prefactor

theorem power_norm (x δ : ℝ) : ‖power x δ‖ = |x| := by
  simp [power, Complex.norm_exp]

theorem powerFirst_norm (x δ : ℝ) : ‖powerFirst x δ‖ = |Real.log x| * |x| := by
  simp [powerFirst, power_norm]

theorem powerSecond_norm (x δ : ℝ) : ‖powerSecond x δ‖ = (Real.log x) ^ 2 * |x| := by
  simp [powerSecond, norm_pow, power_norm, sq_abs]

theorem pole_norm_le (δ : ℝ) : ‖pole δ‖ ≤ 1 := by
  have hh := Complex.abs_re_le_norm (1 - Complex.I * (δ : ℂ))
  have h1 : 1 ≤ ‖1 - Complex.I * (δ : ℂ)‖ := by simpa using hh
  unfold pole
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h1

theorem poleFirst_norm_le (δ : ℝ) : ‖poleFirst δ‖ ≤ 1 := by
  have hh := pow_le_pow_left₀ (norm_nonneg (pole δ)) (pole_norm_le δ) 2
  simpa only [poleFirst, norm_mul, Complex.norm_I, norm_pow, one_mul, one_pow] using hh

theorem poleSecond_norm_le (δ : ℝ) : ‖poleSecond δ‖ ≤ 2 := by
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg (pole δ)) (pole_norm_le δ) 3) (by norm_num : (0 : ℝ) ≤ 2)
  norm_num only [poleSecond, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, one_pow, mul_one]
  simpa only [one_pow, mul_one] using hh

theorem powerFirst_norm_le {x A H : ℝ} (hx : 1 ≤ x) (hxA : x ≤ A)
    (hlog : Real.log A ≤ H) (δ : ℝ) : ‖powerFirst x δ‖ ≤ A * H := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := hx0.trans_le hxA
  have hlogx := (Real.log_le_log hx0 hxA).trans hlog
  have hlog0 := Real.log_nonneg hx
  rw [powerFirst_norm, abs_of_nonneg hlog0, abs_of_pos hx0, mul_comm]
  exact mul_le_mul hxA hlogx hlog0 hA0.le

theorem powerSecond_norm_le {x A H : ℝ} (hx : 1 ≤ x) (hxA : x ≤ A)
    (hlog : Real.log A ≤ H) (δ : ℝ) : ‖powerSecond x δ‖ ≤ A * H ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := hx0.trans_le hxA
  have hlogx := (Real.log_le_log hx0 hxA).trans hlog
  have hlog0 := Real.log_nonneg hx
  rw [powerSecond_norm, abs_of_pos hx0, mul_comm]
  exact mul_le_mul hxA (by nlinarith : (Real.log x) ^ 2 ≤ H ^ 2) (sq_nonneg _) hA0.le

theorem power_sub_norm_le {A B : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A) (δ : ℝ) :
    ‖power A δ - power B δ‖ ≤ 2 * A := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hh := norm_sub_le (power A δ) (power B δ)
  rw [power_norm, power_norm, abs_of_pos hA0, abs_of_pos hB0] at hh
  linarith

theorem powerFirst_sub_norm_le {A B H : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A)
    (hlog : Real.log A ≤ H) (δ : ℝ) :
    ‖powerFirst A δ - powerFirst B δ‖ ≤ 2 * A * H := by
  have h1 := powerFirst_norm_le (hB.trans hBA) le_rfl hlog δ
  have h2 := powerFirst_norm_le hB hBA hlog δ
  exact (norm_sub_le _ _).trans (by linarith)

theorem powerSecond_sub_norm_le {A B H : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A)
    (hlog : Real.log A ≤ H) (δ : ℝ) :
    ‖powerSecond A δ - powerSecond B δ‖ ≤ 2 * A * H ^ 2 := by
  have h1 := powerSecond_norm_le (hB.trans hBA) le_rfl hlog δ
  have h2 := powerSecond_norm_le hB hBA hlog δ
  exact (norm_sub_le _ _).trans (by linarith)

theorem value_norm_le {A B : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A) (δ : ℝ) :
    ‖value A B δ‖ ≤ 2 * A := by
  unfold value
  rw [norm_mul]
  have hh := mul_le_mul (power_sub_norm_le hB hBA δ) (pole_norm_le δ)
    (norm_nonneg _) (show 0 ≤ 2 * A by linarith)
  simpa only [mul_one] using hh

theorem first_norm_le {A B H : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A)
    (hH : 1 ≤ H) (hlog : Real.log A ≤ H) (δ : ℝ) :
    ‖first A B δ‖ ≤ 4 * A * H := by
  have hA : 0 ≤ A := by linarith
  have h1 := mul_le_mul (powerFirst_sub_norm_le hB hBA hlog δ) (pole_norm_le δ)
    (norm_nonneg _) (by positivity : 0 ≤ 2 * A * H)
  have h2 := mul_le_mul (power_sub_norm_le hB hBA δ) (poleFirst_norm_le δ)
    (norm_nonneg _) (by positivity : 0 ≤ 2 * A)
  have hh := norm_add_le ((powerFirst A δ - powerFirst B δ) * pole δ)
    ((power A δ - power B δ) * poleFirst δ)
  simp only [norm_mul, mul_one] at hh h1 h2
  unfold first
  nlinarith [mul_nonneg hA (show 0 ≤ H - 1 by linarith)]

theorem second_norm_le {A B H : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A)
    (hH : 1 ≤ H) (hlog : Real.log A ≤ H) (δ : ℝ) :
    ‖second A B δ‖ ≤ 10 * A * H ^ 2 := by
  have hA : 0 ≤ A := by linarith
  have h1 := mul_le_mul (powerSecond_sub_norm_le hB hBA hlog δ) (pole_norm_le δ)
    (norm_nonneg _) (by positivity : 0 ≤ 2 * A * H ^ 2)
  have h2 := mul_le_mul (powerFirst_sub_norm_le hB hBA hlog δ) (poleFirst_norm_le δ)
    (norm_nonneg _) (by positivity : 0 ≤ 2 * A * H)
  have h3 := mul_le_mul (power_sub_norm_le hB hBA δ) (poleSecond_norm_le δ)
    (norm_nonneg _) (by positivity : 0 ≤ 2 * A)
  have hh := (norm_add_le
    ((powerSecond A δ - powerSecond B δ) * pole δ +
      2 * (powerFirst A δ - powerFirst B δ) * poleFirst δ)
    ((power A δ - power B δ) * poleSecond δ)).trans
      (add_le_add_right (norm_add_le _ _) _)
  norm_num only [norm_mul, Complex.norm_ofNat, mul_one] at hh h1 h2 h3
  unfold second
  nlinarith [mul_nonneg hA (show 0 ≤ H ^ 2 - H by nlinarith),
    mul_nonneg hA (show 0 ≤ H ^ 2 - 1 by nlinarith)]

end HardyNearZeros.Numerator2PrefactorNorms
end
end

/-! ## HardyNearZeros.Numerator2RankinWeights -/
section


/-! Exact absolute weights of the actual positive/Mobius kernels.
Nonzero resonator support supplies squarefreeness, so no absolute Mobius
factor is lost in the norm identity. All statements are uniform in delta. -/
noncomputable section
namespace HardyNearZeros.Numerator2RankinWeights
open Numerator2ArithmeticKernels Numerator2CompletedSupport ResonatorExpansion

def plusWeight (N : ℝ) (n : ℕ) : ℝ := resonatorCoeff N n / Real.sqrt (n : ℝ)
def minusWeight (N : ℝ) (n : ℕ) : ℝ := resonatorCoeff N n * Real.sqrt (n : ℝ) / (n.totient : ℝ)
def pairWeight (N : ℝ) (Q k a b : ℕ) : ℝ :=
  if Nat.Coprime a b ∧ Nat.Coprime a Q ∧ Nat.Coprime b Q ∧ Nat.Coprime b k then
    plusWeight N a * minusWeight N b else 0

theorem plusWeight_nonneg (N : ℝ) (n : ℕ) : 0 ≤ plusWeight N n :=
  div_nonneg (resonatorCoeff_nonneg N n) (Real.sqrt_nonneg _)

theorem minusWeight_nonneg (N : ℝ) (n : ℕ) : 0 ≤ minusWeight N n :=
  div_nonneg (mul_nonneg (resonatorCoeff_nonneg N n) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

theorem pairWeight_nonneg (N : ℝ) (Q k a b : ℕ) : 0 ≤ pairWeight N Q k a b := by
  unfold pairWeight
  split_ifs
  · exact mul_nonneg (plusWeight_nonneg N a) (minusWeight_nonneg N b)
  · exact le_rfl

theorem positive_norm (N δ : ℝ) (n : ℕ) : ‖positive N δ n‖ = plusWeight N n := by
  rw [positive_apply, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (plusWeight_nonneg N n)

theorem negative_norm (N δ : ℝ) (n : ℕ) : ‖negative N δ n‖ = minusWeight N n := by
  by_cases hr : resonatorCoeff N n = 0
  · simp [negative_apply, minusWeight, hr]
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr)
  rw [negative_apply, norm_mul, wave_norm, mul_one, norm_div, norm_mul,
    hm, mul_one, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (resonatorCoeff_nonneg N n) (Real.sqrt_nonneg _))]
  rfl

theorem pairTerm_norm (N δ : ℝ) (Q k a b : ℕ) :
    ‖pairTerm N Q k δ a b‖ = pairWeight N Q k a b := by
  unfold pairTerm pairWeight
  split_ifs
  · rw [norm_mul, positive_norm, negative_norm]
  · exact norm_zero

end HardyNearZeros.Numerator2RankinWeights
end
end
