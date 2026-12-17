import Mathlib
import HardySupport.Rankin

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.Squarefree -/
section


/-!
# Squarefree-supported multiplicative coefficients

Elementary finite support identities. This module has no project-specific
analytic hypotheses; its declarations are included in the Milestone A audit.

The support is a finite set of primes; weights need not be strictly positive.
-/

noncomputable section
namespace HardySupport

/-- Squarefree multiplicative extension of arbitrary real prime weights. -/
def sfCoeff (a : Nat -> Real) (n : Nat) : Real :=
  if Squarefree n then n.primeFactors.prod a else 0

@[simp] theorem sfCoeff_zero (a : Nat -> Real) : sfCoeff a 0 = 0 := by
  simp [sfCoeff]

@[simp] theorem sfCoeff_one (a : Nat -> Real) : sfCoeff a 1 = 1 := by
  simp [sfCoeff]

theorem sfCoeff_of_squarefree (a : Nat -> Real) {n : Nat}
    (hn : Squarefree n) : sfCoeff a n = n.primeFactors.prod a := by
  simp [sfCoeff, hn]

theorem sfCoeff_of_not_squarefree (a : Nat -> Real) {n : Nat}
    (hn : ¬ Squarefree n) : sfCoeff a n = 0 := by
  simp [sfCoeff, hn]

@[simp] theorem sfCoeff_prime (a : Nat -> Real) {p : Nat} (hp : p.Prime) :
    sfCoeff a p = a p := by
  simp [sfCoeff, hp.squarefree, hp.primeFactors]

theorem sfCoeff_prime_pow (a : Nat -> Real) {p k : Nat}
    (hp : p.Prime) (hk : 2 <= k) : sfCoeff a (p ^ k) = 0 := by
  apply sfCoeff_of_not_squarefree
  intro h
  have he := (Nat.squarefree_pow_iff hp.ne_one (by omega : k ≠ 0)).mp h
  omega

theorem sfCoeff_nonneg (a : Nat -> Real) (ha : ∀ p, 0 <= a p)
    (n : Nat) : 0 <= sfCoeff a n := by
  unfold sfCoeff
  split_ifs
  · exact Finset.prod_nonneg (fun p _ => ha p)
  · exact le_rfl

theorem sfCoeff_mul_of_coprime (a : Nat -> Real) {m n : Nat}
    (hmn : m.Coprime n) : sfCoeff a (m * n) = sfCoeff a m * sfCoeff a n := by
  classical
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · rw [sfCoeff_of_squarefree a ((Nat.squarefree_mul hmn).mpr ⟨hm, hn⟩),
        sfCoeff_of_squarefree a hm, sfCoeff_of_squarefree a hn,
        hmn.primeFactors_mul, Finset.prod_union hmn.disjoint_primeFactors]
    · have hmn' : ¬ Squarefree (m * n) := fun h => hn h.of_mul_right
      simp [sfCoeff, hm, hn, hmn']
  · have hmn' : ¬ Squarefree (m * n) := fun h => hm h.of_mul_left
    simp [sfCoeff, hm, hmn']

/-- Pointwise multiplication, not Dirichlet convolution. -/
theorem sfCoeff_mul_weights (a b : Nat -> Real) (n : Nat) :
    sfCoeff (fun p => a p * b p) n = sfCoeff a n * sfCoeff b n := by
  classical
  by_cases hn : Squarefree n
  · simp [sfCoeff, hn, Finset.prod_mul_distrib]
  · simp [sfCoeff, hn]

theorem sfCoeff_sq (a : Nat -> Real) (n : Nat) :
    sfCoeff (fun p => (a p) ^ 2) n = (sfCoeff a n) ^ 2 := by
  simpa only [pow_two] using sfCoeff_mul_weights a a n

/-- The same extension packaged for Mathlib's arithmetic-function API. -/
def sfFunction (a : Nat -> Real) : ArithmeticFunction Real where
  toFun := sfCoeff a
  map_zero' := sfCoeff_zero a

@[simp] theorem sfFunction_apply (a : Nat -> Real) (n : Nat) :
    sfFunction a n = sfCoeff a n := rfl

theorem sfFunction_isMultiplicative (a : Nat -> Real) :
    (sfFunction a).IsMultiplicative := by
  constructor
  · exact sfCoeff_one a
  · intro m n hmn
    exact sfCoeff_mul_of_coprime a hmn

/-- Product of the distinct primes in a finite set. -/
def primeProduct (s : Finset Nat) : Nat := s.prod id

theorem primeProduct_ne_zero (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime) : primeProduct s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (hs p hp).ne_zero

theorem primeProduct_squarefree (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime) : Squarefree (primeProduct s) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty => intro hs; simp [primeProduct]
  | @insert p s hp ih =>
    intro hs
    have hpp : p.Prime := hs p (Finset.mem_insert_self _ _)
    have hsp : ∀ q ∈ s, q.Prime :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (primeProduct s) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.coprime_primes hpp (hsp q hq)).mpr
      intro heq
      subst q
      exact hp hq
    simpa [primeProduct, Finset.prod_insert hp] using
      (Nat.squarefree_mul hc).mpr ⟨hpp.squarefree, ih hsp⟩

theorem primeFactors_primeProduct (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime) : (primeProduct s).primeFactors = s :=
  Nat.primeFactors_prod hs

/-- Nonzero coefficients cannot introduce primes outside the declared support. -/
theorem sfCoeff_support_subset (a : Nat -> Real) (s : Finset Nat)
    (ha : ∀ p, p ∉ s -> a p = 0) {n : Nat} (hn : sfCoeff a n ≠ 0) :
    n.primeFactors ⊆ s := by
  classical
  have hsq : Squarefree n := by
    by_contra h
    exact hn (sfCoeff_of_not_squarefree a h)
  have hprod : n.primeFactors.prod a ≠ 0 := by
    simpa only [sfCoeff_of_squarefree a hsq] using hn
  intro p hp
  by_contra hps
  exact (Finset.prod_ne_zero_iff.mp hprod p hp) (ha p hps)

/-- Every nonzero coefficient is a divisor of the finite prime product. -/
theorem sfCoeff_support_dvd (a : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime)
    (ha : ∀ p, p ∉ s -> a p = 0) {n : Nat} (hn : sfCoeff a n ≠ 0) :
    n ∣ primeProduct s := by
  have hsq : Squarefree n := by
    by_contra h
    exact hn (sfCoeff_of_not_squarefree a h)
  have hsub := sfCoeff_support_subset a s ha hn
  have hd : n.primeFactors.prod id ∣ primeProduct s :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  change (∏ p ∈ n.primeFactors, p) ∣ primeProduct s at hd
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hd

theorem sfCoeff_eq_zero_of_not_dvd (a : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime)
    (ha : ∀ p, p ∉ s -> a p = 0) {n : Nat}
    (hn : ¬ n ∣ primeProduct s) : sfCoeff a n = 0 := by
  by_contra h
  exact hn (sfCoeff_support_dvd a s hs ha h)

end HardySupport
end
end

/-! ## HardySupport.EulerProducts -/
section



/-!
# Exact finite Euler products and Rankin bounds

No infinite-product convergence result is assumed. Products are finite because
only finitely many primes support the coefficients. The identities are included
in the Milestone A audit.
-/

noncomputable section
namespace HardySupport

/-- Multiplicative coefficients weighted by a real power of the integer. -/
def weightedSF (a : Nat -> Real) (sigma : Real) : ArithmeticFunction Real where
  toFun n := sfCoeff a n * (n : Real) ^ sigma
  map_zero' := by simp

@[simp] theorem weightedSF_apply (a : Nat -> Real) (sigma : Real) (n : Nat) :
    weightedSF a sigma n = sfCoeff a n * (n : Real) ^ sigma := rfl

theorem weightedSF_isMultiplicative (a : Nat -> Real) (sigma : Real) :
    (weightedSF a sigma).IsMultiplicative := by
  constructor
  · simp
  · intro m n hmn
    simp only [weightedSF_apply, sfCoeff_mul_of_coprime a hmn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Complete divisor sum equals the Euler product, derived from Mathlib's
squarefree divisor expansion. -/
theorem sfCoeff_divisor_sum (a : Nat -> Real) {P : Nat} (hP : Squarefree P) :
    P.divisors.sum (sfCoeff a) = P.primeFactors.prod (fun p => 1 + a p) := by
  calc
    P.divisors.sum (sfCoeff a) =
        P.primeFactors.prod (fun p => 1 + sfFunction a p) :=
      ((sfFunction_isMultiplicative a).prodPrimeFactors_one_add_of_squarefree hP).symm
    _ = P.primeFactors.prod (fun p => 1 + a p) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [sfFunction_apply, sfCoeff_prime a (Nat.prime_of_mem_primeFactors hp)]

theorem weightedSF_divisor_sum (a : Nat -> Real) (sigma : Real)
    {P : Nat} (hP : Squarefree P) :
    P.divisors.sum (fun n => sfCoeff a n * (n : Real) ^ sigma) =
      P.primeFactors.prod (fun p => 1 + a p * (p : Real) ^ sigma) := by
  calc
    P.divisors.sum (fun n => sfCoeff a n * (n : Real) ^ sigma) =
        P.primeFactors.prod (fun p => 1 + weightedSF a sigma p) :=
      ((weightedSF_isMultiplicative a sigma).prodPrimeFactors_one_add_of_squarefree hP).symm
    _ = P.primeFactors.prod (fun p => 1 + a p * (p : Real) ^ sigma) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [weightedSF_apply, sfCoeff_prime a (Nat.prime_of_mem_primeFactors hp)]

theorem sfCoeff_complete_sum (a : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime) :
    (primeProduct s).divisors.sum (sfCoeff a) = s.prod (fun p => 1 + a p) := by
  simpa only [primeFactors_primeProduct s hs] using
    sfCoeff_divisor_sum a (primeProduct_squarefree s hs)

theorem sfCoeff_complete_weighted_sum (a : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime) (sigma : Real) :
    (primeProduct s).divisors.sum (fun n => sfCoeff a n * (n : Real) ^ sigma) =
      s.prod (fun p => 1 + a p * (p : Real) ^ sigma) := by
  simpa only [primeFactors_primeProduct s hs] using
    weightedSF_divisor_sum a sigma (primeProduct_squarefree s hs)

/-- Rankin's trick in exactly the finite Euler-product form used by the paper.
The only hypotheses are elementary sign/support conditions on the coefficients.
No prime-number theorem, RH, asymptotic estimate, or analytic package occurs. -/
theorem sfCoeff_rankin (a : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime)
    (hasupport : ∀ p, p ∉ s -> a p = 0)
    (ha : ∀ p, 0 <= a p) {X sigma : Real}
    (hX : 0 < X) (hsigma : 0 <= sigma) :
    0 <= s.prod (fun p => 1 + a p) -
      (Finset.Icc 1 (Nat.floor X)).sum (sfCoeff a) ∧
    s.prod (fun p => 1 + a p) -
      (Finset.Icc 1 (Nat.floor X)).sum (sfCoeff a) <=
      X ^ (-sigma) * s.prod (fun p => 1 + a p * (p : Real) ^ sigma) := by
  have hcut := cutoff_eq_filtered_divisors (sfCoeff a) (primeProduct_ne_zero s hs)
    (fun n hn => sfCoeff_support_dvd a s hs hasupport hn) hX.le
  have hr := finite_rankin_truncation (primeProduct s).divisors (sfCoeff a)
    (fun n _ => sfCoeff_nonneg a ha n) hX hsigma
  rw [sfCoeff_complete_sum a s hs, sfCoeff_complete_weighted_sum a s hs sigma,
    <- hcut] at hr
  exact hr

/-- The squared-coefficient specialization of the preceding result. -/
theorem sfCoeff_square_rankin (a : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime)
    (hasupport : ∀ p, p ∉ s -> a p = 0)
    {X sigma : Real} (hX : 0 < X) (hsigma : 0 <= sigma) :
    0 <= s.prod (fun p => 1 + (a p) ^ 2) -
      (Finset.Icc 1 (Nat.floor X)).sum (fun n => (sfCoeff a n) ^ 2) ∧
    s.prod (fun p => 1 + (a p) ^ 2) -
      (Finset.Icc 1 (Nat.floor X)).sum (fun n => (sfCoeff a n) ^ 2) <=
      X ^ (-sigma) * s.prod (fun p => 1 + (a p) ^ 2 * (p : Real) ^ sigma) := by
  simpa only [sfCoeff_sq] using
    sfCoeff_rankin (fun p => (a p) ^ 2) s hs
      (fun p hp => by simp [hasupport p hp]) (fun p => sq_nonneg (a p)) hX hsigma

end HardySupport
end
end
