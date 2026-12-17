import HardyNearZeros.Numerator2RankinWeights
import HardySupport.DoubleRankin
import HardySupport.MultiplicativeMoments
import HardySupport.LogarithmicWeights
import HardyNearZeros.Numerator2ShiftProducts
import HardyNearZeros.Numerator1Curvature

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2PairCompletion -/
section



/-! Complete both actual coprime kernel cutoffs with an explicit finite
Rankin error. The support is proved from the resonator, not assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PairCompletion
open Numerator2CompletedEuler Numerator2CompletedSupport Numerator2RankinWeights

def truncated (N : ℝ) (Q k : ℕ) (X Y δ : ℝ) : ℂ :=
  ∑ a ∈ positiveIntegersUpTo X, ∑ b ∈ positiveIntegersUpTo Y, pairTerm N Q k δ a b

def moment (N : ℝ) (Q k : ℕ) (σ τ : ℝ) : ℝ :=
  ∑ a ∈ (supportProduct N Q).divisors, ∑ b ∈ (supportProduct N Q).divisors,
    pairWeight N Q k a b * (a : ℝ) ^ σ * (b : ℝ) ^ τ

def rankinError (N : ℝ) (Q k : ℕ) (X Y σ : ℝ) : ℝ :=
  X ^ (-σ) * moment N Q k σ 0 + Y ^ (-σ) * moment N Q k 0 σ

theorem moment_nonneg (N : ℝ) (Q k : ℕ) (σ τ : ℝ) : 0 ≤ moment N Q k σ τ := by
  exact Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
    mul_nonneg (mul_nonneg (pairWeight_nonneg N Q k a b)
      (Real.rpow_nonneg (Nat.cast_nonneg a) σ)) (Real.rpow_nonneg (Nat.cast_nonneg b) τ)))

theorem rankinError_nonneg (N : ℝ) (Q k : ℕ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (σ : ℝ) :
    0 ≤ rankinError N Q k X Y σ := by
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg hX _) (moment_nonneg N Q k σ 0))
    (mul_nonneg (Real.rpow_nonneg hY _) (moment_nonneg N Q k 0 σ))

theorem truncated_eq_support (N : ℝ) (Q k : ℕ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (δ : ℝ) :
    truncated N Q k X Y δ =
      ∑ a ∈ (supportProduct N Q).divisors.filter (fun a : ℕ => (a : ℝ) ≤ X),
        ∑ b ∈ (supportProduct N Q).divisors.filter (fun b : ℕ => (b : ℝ) ≤ Y), pairTerm N Q k δ a b := by
  classical
  have hD := (support_squarefree N Q).ne_zero
  have hb (a : ℕ) : (∑ b ∈ positiveIntegersUpTo Y, pairTerm N Q k δ a b) =
      ∑ b ∈ (supportProduct N Q).divisors.filter (fun b : ℕ => (b : ℝ) ≤ Y), pairTerm N Q k δ a b := by
    have hsupp (b : ℕ) (hb : pairTerm N Q k δ a b ≠ 0) : b ∣ supportProduct N Q := by
      by_contra hh
      exact hb (pairTerm_zero_right δ (fun hmem => hh (Nat.dvd_of_mem_divisors hmem)) a)
    simpa only [positiveIntegersUpTo, Finset.filter_true] using
      HardySupport.complex_cutoff_eq_filtered_divisors (pairTerm N Q k δ a) hD hsupp hY (fun _ => True)
  unfold truncated
  simp_rw [hb]
  have hsupp (a : ℕ) (ha :
      (∑ b ∈ (supportProduct N Q).divisors.filter (fun b : ℕ => (b : ℝ) ≤ Y), pairTerm N Q k δ a b) ≠ 0) :
      a ∣ supportProduct N Q := by
    by_contra hh
    apply ha
    apply Finset.sum_eq_zero
    intro b hb
    exact pairTerm_zero_left δ (fun hmem => hh (Nat.dvd_of_mem_divisors hmem)) b
  simpa only [positiveIntegersUpTo, Finset.filter_true] using
    HardySupport.complex_cutoff_eq_filtered_divisors
      (fun a => ∑ b ∈ (supportProduct N Q).divisors.filter (fun b : ℕ => (b : ℝ) ≤ Y), pairTerm N Q k δ a b)
      hD hsupp hX (fun _ => True)

theorem norm_completed_sub_truncated (N : ℝ) (Q k : ℕ) {X Y σ : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hσ : 0 ≤ σ) (δ : ℝ) :
    ‖Numerator2EulerFactors.value N Q k δ - truncated N Q k X Y δ‖ ≤ rankinError N Q k X Y σ := by
  rw [value_eq_completed, completed_eq_pairSum, truncated_eq_support N Q k hX.le hY.le δ]
  have hh := HardySupport.complex_rectangle_rankin (supportProduct N Q).divisors
    (supportProduct N Q).divisors (pairTerm N Q k δ) (pairWeight N Q k)
    (fun a ha b hb => (pairTerm_norm N δ Q k a b).le) hX hY hσ
  simpa only [rankinError, moment, Real.rpow_zero, mul_one, one_mul] using hh

end HardyNearZeros.Numerator2PairCompletion
end
end

/-! ## HardyNearZeros.Numerator2MomentProducts -/
section



/-! Exact Euler products for the actual finite Rankin moments. No estimate
on primes or smallness of a Rankin error is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2MomentProducts
open Numerator2ArithmeticKernels Numerator2RankinWeights Numerator2PairCompletion
open Numerator2CompletedEuler Numerator2CompletedSupport Numerator2EulerFactors Numerator2EulerBounds

def product (N : ℝ) (Q k : ℕ) (σ τ : ℝ) : ℝ :=
  ∏ p ∈ indices N Q, (1 + plus N p * (p : ℝ) ^ σ +
    if p ∣ k then 0 else minus N p * (p : ℝ) ^ τ)

def majorant (N : ℝ) (Q : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ indices N Q, (1 + (plus N p + minus N p) * (p : ℝ) ^ σ)

theorem moment_eq_product (N : ℝ) (Q k : ℕ) (σ τ : ℝ) :
    moment N Q k σ τ = product N Q k σ τ := by
  classical
  have hh := HardySupport.multiplicative_pair_product
    (HardySupport.normTwist_multiplicative (positive_multiplicative N 0) σ)
    (HardySupport.normTwist_multiplicative
      (coprimePart_multiplicative k (negative_multiplicative N 0)) τ) (support_squarefree N Q)
  rw [support_primeFactors] at hh
  have hsum : moment N Q k σ τ =
      ∑ a ∈ (supportProduct N Q).divisors,
        ∑ b ∈ (supportProduct N Q / a).divisors,
          HardySupport.normTwist (positive N 0) σ a *
            HardySupport.normTwist (coprimePart k (negative N 0)) τ b := by
    unfold moment
    apply Finset.sum_congr rfl
    intro a ha
    rw [divisors_quotient (support_squarefree N Q) (Nat.dvd_of_mem_divisors ha), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    have hAQ := (support_coprime N Q).of_dvd_left (Nat.dvd_of_mem_divisors ha)
    have hBQ := (support_coprime N Q).of_dvd_left (Nat.dvd_of_mem_divisors hb)
    simp only [pairWeight, HardySupport.normTwist_apply, coprimePart_apply, positive_norm, negative_norm]
    split_ifs <;> simp_all [norm_zero, negative_norm] <;> ring
  rw [hsum, ← hh]
  unfold product
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := prime_of_index hp
  have hplus : ‖positive N 0 p‖ = plus N p := by
    rw [positive_norm]; unfold plusWeight plus; rw [resonatorCoeff_prime N hpr]
  have hminus : ‖negative N 0 p‖ = minus N p := by
    rw [negative_norm]; unfold minusWeight minus
    rw [resonatorCoeff_prime N hpr, Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
  simp only [HardySupport.normTwist_apply, coprimePart_apply, hpr.coprime_iff_not_dvd, hplus]
  by_cases hpk : p ∣ k <;> simp [hpk, hminus]

theorem product_nonneg (N : ℝ) (Q k : ℕ) (σ τ : ℝ) : 0 ≤ product N Q k σ τ := by
  rw [← moment_eq_product]
  exact moment_nonneg N Q k σ τ

theorem majorant_nonneg (N : ℝ) (Q : ℕ) (σ : ℝ) : 0 ≤ majorant N Q σ := by
  apply Finset.prod_nonneg
  intro p hp
  have hp' := prime_of_index hp
  exact add_nonneg (by norm_num) (mul_nonneg
    (add_nonneg (Numerator2PrimeWeights.plus_nonneg N p) (Numerator2PrimeWeights.minus_nonneg N hp'))
    (Real.rpow_nonneg (Nat.cast_nonneg p) _))

theorem moment_le_majorant {N σ τ υ : ℝ} (Q k : ℕ) (hσ : σ ≤ υ) (hτ : τ ≤ υ) :
    moment N Q k σ τ ≤ majorant N Q υ := by
  classical
  rw [moment_eq_product]
  apply Finset.prod_le_prod
  · intro p hp
    have hpr := prime_of_index hp
    have hpw := mul_nonneg (Numerator2PrimeWeights.plus_nonneg N p) (Real.rpow_nonneg (Nat.cast_nonneg p) σ)
    have hmw := mul_nonneg (Numerator2PrimeWeights.minus_nonneg N hpr) (Real.rpow_nonneg (Nat.cast_nonneg p) τ)
    split_ifs <;> positivity
  · intro p hp
    have hpr := prime_of_index hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 hσ)
      (Numerator2PrimeWeights.plus_nonneg N p)
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 hτ)
      (Numerator2PrimeWeights.minus_nonneg N hpr)
    have h0 := mul_nonneg (Numerator2PrimeWeights.minus_nonneg N hpr) (Real.rpow_nonneg (Nat.cast_nonneg p) υ)
    split_ifs <;> nlinarith

theorem rankinError_le_majorant (N : ℝ) (Q k : ℕ) {X Y σ : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hσ : 0 ≤ σ) :
    rankinError N Q k X Y σ ≤ (X ^ (-σ) + Y ^ (-σ)) * majorant N Q σ := by
  unfold rankinError
  calc
    _ ≤ X ^ (-σ) * majorant N Q σ + Y ^ (-σ) * majorant N Q σ :=
      add_le_add (mul_le_mul_of_nonneg_left (moment_le_majorant Q k le_rfl hσ) (Real.rpow_nonneg hX _))
        (mul_le_mul_of_nonneg_left (moment_le_majorant Q k hσ le_rfl) (Real.rpow_nonneg hY _))
    _ = _ := by ring

end HardyNearZeros.Numerator2MomentProducts
end
end

/-! ## HardyNearZeros.Numerator2RankinEuler -/
section


/-! The finite four-colour Euler product controlling P2 completion.
The passage from the actual outer cutoffs is a nonnegative support argument. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2RankinEuler
open Numerator2ArithmeticKernels Numerator2RankinWeights Numerator2MomentProducts
open Numerator2CompletedEuler Numerator2CompletedSupport Numerator2EulerFactors Numerator2EulerBounds

def plusTwist (N σ : ℝ) := HardySupport.normTwist (positive N 0) σ
def minusTwist (N σ : ℝ) := HardySupport.normTwist (negative N 0) σ
def squareTwist (N σ : ℝ) : ArithmeticFunction ℝ where
  toFun n := (resonatorCoeff N n) ^ 2 * (n : ℝ) ^ σ
  map_zero' := by simp

def pairSum (N : ℝ) (H : ℕ) (σ : ℝ) : ℝ :=
  ∑ a ∈ H.divisors, plusTwist N σ a * ∑ b ∈ (H / a).divisors, minusTwist N σ b

def globalSum (N σ : ℝ) : ℝ :=
  ∑ d ∈ (supportProduct N 1).divisors, squareTwist N σ d *
    ∑ e ∈ (supportProduct N 1 / d).divisors, plusTwist N σ e *
      pairSum N (supportProduct N 1 / d / e) σ

def globalProduct (N σ : ℝ) : ℝ :=
  ∏ p ∈ resonatorPrimes N,
    (1 + ((primeCoeff N p) ^ 2 + 2 * plus N p + minus N p) * (p : ℝ) ^ σ)

def outerMoment (N σ : ℝ) : ℝ :=
  ∑ d ∈ positiveIntegersUpTo N, squareTwist N σ d *
    ∑ e ∈ Numerator1PositiveSlice.coprimeIndices N d, plusTwist N σ e * majorant N (d * e) σ

theorem plusTwist_prime (N σ : ℝ) {p : ℕ} (hp : p.Prime) :
    plusTwist N σ p = plus N p * (p : ℝ) ^ σ := by
  rw [plusTwist, HardySupport.normTwist_apply, positive_norm]
  unfold plusWeight plus
  rw [resonatorCoeff_prime N hp]

theorem minusTwist_prime (N σ : ℝ) {p : ℕ} (hp : p.Prime) :
    minusTwist N σ p = minus N p * (p : ℝ) ^ σ := by
  rw [minusTwist, HardySupport.normTwist_apply, negative_norm]
  unfold minusWeight minus
  rw [resonatorCoeff_prime N hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

theorem squareTwist_multiplicative (N σ : ℝ) : (squareTwist N σ).IsMultiplicative := by
  constructor
  · simp [squareTwist]
  · intro a b hcop
    simp only [squareTwist, ArithmeticFunction.coe_mk, Numerator1Coefficient.mul_of_coprime N hcop,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), mul_pow]
    ring

theorem pairSum_nonneg (N σ : ℝ) (H : ℕ) : 0 ≤ pairSum N H σ := by
  apply Finset.sum_nonneg
  intro a ha
  exact mul_nonneg (HardySupport.normTwist_nonneg _ _ _)
    (Finset.sum_nonneg (fun b hb => HardySupport.normTwist_nonneg _ _ _))

theorem pairSum_eq_product (N σ : ℝ) {H : ℕ} (hH : Squarefree H) :
    pairSum N H σ = ∏ p ∈ H.primeFactors, (1 + plusTwist N σ p + minusTwist N σ p) := by
  simpa only [pairSum, Finset.mul_sum] using (HardySupport.multiplicative_pair_product
    (HardySupport.normTwist_multiplicative (positive_multiplicative N 0) σ)
    (HardySupport.normTwist_multiplicative (negative_multiplicative N 0) σ) hH).symm

theorem majorant_eq_pairSum (N σ : ℝ) (Q : ℕ) :
    majorant N Q σ = pairSum N (supportProduct N Q) σ := by
  rw [pairSum_eq_product N σ (support_squarefree N Q), support_primeFactors]
  unfold majorant
  apply Finset.prod_congr rfl
  intro p hp
  rw [plusTwist_prime N σ (prime_of_index hp), minusTwist_prime N σ (prime_of_index hp)]
  ring

theorem pairSum_mono (N σ : ℝ) {H K : ℕ} (hK : Squarefree K) (hHK : H ∣ K) :
    pairSum N H σ ≤ pairSum N K σ := by
  rw [pairSum_eq_product N σ (hK.squarefree_of_dvd hHK), pairSum_eq_product N σ hK]
  have hsub := Nat.primeFactors_mono hHK hK.ne_zero
  have he : K.primeFactors.filter (fun p => p ∈ H.primeFactors) = H.primeFactors := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
  conv_lhs => rw [← he, Finset.prod_filter]
  apply Finset.prod_le_prod
  · intro p hp
    have h1 : 0 ≤ plusTwist N σ p := HardySupport.normTwist_nonneg _ _ _
    have h2 : 0 ≤ minusTwist N σ p := HardySupport.normTwist_nonneg _ _ _
    split_ifs <;> positivity
  intro p hp
  have h1 : 0 ≤ plusTwist N σ p := HardySupport.normTwist_nonneg _ _ _
  have h2 : 0 ≤ minusTwist N σ p := HardySupport.normTwist_nonneg _ _ _
  split_ifs <;> linarith

theorem support_dvd_full (N : ℝ) (Q : ℕ) : supportProduct N Q ∣ supportProduct N 1 := by
  apply Finset.prod_primes_dvd _ (fun p hp => (prime_of_index hp).prime)
  intro p hp
  apply Finset.dvd_prod_of_mem id
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (prime_of_index hp).not_dvd_one⟩

theorem support_dvd_quotient {N : ℝ} {q : ℕ} (hq : q ∣ supportProduct N 1) :
    supportProduct N q ∣ supportProduct N 1 / q := by
  apply (Nat.dvd_div_iff_mul_dvd hq).mpr
  exact (support_coprime N q).symm.mul_dvd_of_dvd_of_dvd hq (support_dvd_full N q)

theorem globalSum_eq_product (N σ : ℝ) : globalSum N σ = globalProduct N σ := by
  have hh := HardySupport.multiplicative_quad_product (squareTwist_multiplicative N σ)
    (HardySupport.normTwist_multiplicative (positive_multiplicative N 0) σ)
    (HardySupport.normTwist_multiplicative (positive_multiplicative N 0) σ)
    (HardySupport.normTwist_multiplicative (negative_multiplicative N 0) σ) (support_squarefree N 1)
  change (∏ p ∈ (supportProduct N 1).primeFactors, _ ) = globalSum N σ at hh
  rw [← hh, support_primeFactors]
  have hindices : indices N 1 = resonatorPrimes N := by
    ext p
    simp only [indices, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (Finset.mem_filter.mp h).2.not_dvd_one⟩⟩
  rw [hindices]
  unfold globalProduct
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := (Finset.mem_filter.mp hp).2
  change 1 + squareTwist N σ p + plusTwist N σ p + plusTwist N σ p + minusTwist N σ p = _
  rw [plusTwist_prime N σ hpr, minusTwist_prime N σ hpr]
  change 1 + (resonatorCoeff N p) ^ 2 * (p : ℝ) ^ σ + _ + _ + _ = _
  rw [resonatorCoeff_prime N hpr]
  ring

theorem sum_le_supported {α : Type*} [DecidableEq α] (s t : Finset α) (f g : α → ℝ)
    (hs : ∀ a ∈ s, a ∉ t → f a = 0) (hfg : ∀ a ∈ s, a ∈ t → f a ≤ g a)
    (hg : ∀ a ∈ t, 0 ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ t, g a := by
  have he : ∑ a ∈ s, f a = ∑ a ∈ s ∩ t, f a := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro a ha hnot
    exact hs a ha (fun ht => hnot (Finset.mem_inter.mpr ⟨ha, ht⟩))
  rw [he]
  exact (Finset.sum_le_sum (fun a ha => hfg a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun a ha hn => hg a ha))

theorem outerMoment_le_product (N σ : ℝ) : outerMoment N σ ≤ globalProduct N σ := by
  classical
  rw [← globalSum_eq_product]
  unfold outerMoment globalSum
  apply sum_le_supported
  · intro d hd hnot
    have hr : resonatorCoeff N d = 0 := by
      by_contra hh
      exact hnot (nonzero_support hh (Nat.coprime_one_right d))
    simp [squareTwist, hr]
  · intro d hd hdD
    have hdvd := Nat.dvd_of_mem_divisors hdD
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) σ))
    apply sum_le_supported
    · intro e he hnot
      have hr : resonatorCoeff N e = 0 := by
        by_contra hh
        have heD := nonzero_support hh (Nat.coprime_one_right e)
        have hcop := (Finset.mem_filter.mp he).2
        have hde : d * e ∣ supportProduct N 1 :=
          hcop.symm.mul_dvd_of_dvd_of_dvd hdvd (Nat.dvd_of_mem_divisors heD)
        exact hnot (Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hdvd).mpr hde,
          ((support_squarefree N 1).squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)).ne_zero⟩)
      simp [plusTwist, HardySupport.normTwist_apply, positive_norm, plusWeight, hr]
    · intro e he heD
      apply mul_le_mul_of_nonneg_left _ (HardySupport.normTwist_nonneg _ _ _)
      rw [majorant_eq_pairSum]
      have hde : d * e ∣ supportProduct N 1 :=
        (Nat.dvd_div_iff_mul_dvd hdvd).mp (Nat.dvd_of_mem_divisors heD)
      have hquot := (support_squarefree N 1).squarefree_of_dvd (Nat.div_dvd_of_dvd hde)
      rw [Nat.div_div_eq_div_mul]
      exact pairSum_mono N σ hquot (support_dvd_quotient hde)
    · intro e he
      exact mul_nonneg (HardySupport.normTwist_nonneg _ _ _) (pairSum_nonneg N σ _)
  · intro d hd
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) σ))
      (Finset.sum_nonneg (fun e he => mul_nonneg (HardySupport.normTwist_nonneg _ _ _) (pairSum_nonneg N σ _)))

end HardyNearZeros.Numerator2RankinEuler
end
end

/-! ## HardyNearZeros.Numerator2CoefficientProduct -/
section



/-! A proved product bound for Q(N), and its exact normalisation by P(N).
The prime-sum estimate making the resulting exponent small is separate. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2CoefficientProduct
open Numerator2RankinEuler Numerator2ArithmeticKernels Numerator2RankinWeights
open Numerator2CompletedEuler Numerator2CompletedSupport Numerator2EulerFactors

def plusProduct (N : ℝ) : ℝ := ∏ p ∈ resonatorPrimes N, (1 + plus N p)
def exponent (N : ℝ) : ℝ := 2 * (∑ p ∈ resonatorPrimes N, plus N p) - Real.log (eulerMass N)

theorem plusProduct_eq_sum (N : ℝ) :
    plusProduct N = ∑ n ∈ (supportProduct N 1).divisors, plusTwist N 0 n := by
  have hh := (HardySupport.normTwist_multiplicative (positive_multiplicative N 0) 0).prodPrimeFactors_one_add_of_squarefree
    (support_squarefree N 1)
  rw [support_primeFactors] at hh
  change (∏ p ∈ indices N 1, (1 + plusTwist N 0 p)) =
    ∑ n ∈ (supportProduct N 1).divisors, plusTwist N 0 n at hh
  rw [← hh]
  have hi : indices N 1 = resonatorPrimes N := by
    ext p
    simp only [indices, Finset.mem_filter]
    exact ⟨And.left, fun h => ⟨h, (Finset.mem_filter.mp h).2.not_dvd_one⟩⟩
  rw [hi]
  apply Finset.prod_congr rfl
  intro p hp
  rw [plusTwist_prime N 0 (Finset.mem_filter.mp hp).2, Real.rpow_zero, mul_one]

theorem coefficientSum_le_product (N : ℝ) : coefficientSum N ≤ plusProduct N := by
  rw [plusProduct_eq_sum]
  apply sum_le_supported
  · intro n hn hnot
    have hr : resonatorCoeff N n = 0 := by
      by_contra hh
      exact hnot (nonzero_support hh (Nat.coprime_one_right n))
    simp [hr]
  · intro n hn hnD
    simp [plusTwist, HardySupport.normTwist_apply, positive_norm, plusWeight]
  · intro n hn
    exact HardySupport.normTwist_nonneg _ _ _

theorem plusProduct_le_exp (N : ℝ) :
    plusProduct N ≤ Real.exp (∑ p ∈ resonatorPrimes N, plus N p) := by
  have hh := HardySupport.gain_product_ratio_le_exp (resonatorPrimes N) (fun _ => 0) (plus N)
    (fun _ _ => le_rfl) (fun p hp => Numerator2PrimeWeights.plus_nonneg N p)
  simpa [plusProduct] using hh

theorem coefficientSum_ratio_le_exp (N : ℝ) :
    (coefficientSum N) ^ 2 / eulerMass N ≤ Real.exp (exponent N) := by
  have hQ : 0 ≤ coefficientSum N := Finset.sum_nonneg (fun n hn =>
    div_nonneg (resonatorCoeff_nonneg N n) (Real.sqrt_nonneg _))
  have hb := (coefficientSum_le_product N).trans (plusProduct_le_exp N)
  have hsq := mul_self_le_mul_self hQ hb
  have he : (Real.exp (∑ p ∈ resonatorPrimes N, plus N p)) ^ 2 =
      Real.exp (2 * ∑ p ∈ resonatorPrimes N, plus N p) := by
    rw [two_mul, Real.exp_add, pow_two]
  calc
    _ ≤ (Real.exp (∑ p ∈ resonatorPrimes N, plus N p)) ^ 2 / eulerMass N := by
      exact div_le_div_of_nonneg_right (by simpa only [pow_two] using hsq) (eulerMass_pos N).le
    _ = Real.exp (exponent N) := by
      rw [he, exponent, Real.exp_sub, Real.exp_log (eulerMass_pos N)]

end HardyNearZeros.Numerator2CoefficientProduct
end
end

/-! ## HardyNearZeros.Numerator2UniformFactors -/
section


/-! Uniform local slope estimates on the actual P2 index ranges. The height
threshold depends on c and epsilon and precedes N,Q,e,k. No GRH or classical
analytic input is used. -/
noncomputable section
namespace HardyNearZeros.Numerator2UniformFactors
open Filter Numerator2Candidate Numerator2PrimeWeights
open Numerator2HeightBounds Numerator2EndpointBounds Numerator2FactorSlopes
open scoped Topology

theorem eventually_buffers {epsilon c : ℝ} (he : 0 < epsilon) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧ 4 / c ≤ Real.log T ∧
      Real.log Real.pi ≤ Real.log T / 2 ∧
      Real.log (2 * Real.pi) ≤ Real.log T / 2 ∧
      ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
        8 ≤ resonatorL N ∧ envelope N ≤ c / 16 * Real.log T := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 / c),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log Real.pi),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log (2 * Real.pi)),
    eventually_uniform_budgets he (show 0 < c / 16 by positivity)]
    with T hT hlog hpi h2pi hbudget
  exact ⟨hT, hlog, by linarith, by linarith, hbudget⟩

theorem eventually_g1_slope {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      ∀ Q e k : ℕ, 1 ≤ (e : ℝ) → 0 < (k : ℝ) →
        (k : ℝ) ≤ bulkCutoff T c e →
        ((g1 N T Q k).first 0).im ≤
          -(c / (32 * Real.pi) * T * Real.log T / (k : ℝ)) := by
  filter_upwards [eventually_buffers he hc] with T hbuf
  intro N hN hNT Q e k he1 hk hcut
  obtain ⟨hT, hlogT, hpi, h2pi, hbudget⟩ := hbuf
  obtain ⟨hL, hE⟩ := hbudget N hN hNT
  have hA := upperEndpoint_pos hT hk
  have hlogA := upperEndpoint_log_lower hT hc he1 hk
    (hcut.trans (bulkCutoff_le_upperCutoff hT.le hc1.le e)) hpi
  have hlogT' : 4 ≤ c * Real.log T := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hlogT
  have hlog2 : 2 ≤ Real.log (upperEndpoint T k) := by nlinarith
  have hEA : envelope N ≤ Real.log (upperEndpoint T k) / 8 := by nlinarith
  have hs := half_slope hL Q k hA hlog2 hEA
  have hh := mul_le_mul_of_nonneg_left hlogA (show 0 ≤ upperEndpoint T k / 16 by positivity)
  have heq : upperEndpoint T k / 16 * (c / 2 * Real.log T) =
      c / (32 * Real.pi) * T * Real.log T / (k : ℝ) := by
    unfold upperEndpoint
    ring
  change ((factorModel N Q k (upperEndpoint T k) (upperEndpoint T k / 2)).first 0).im ≤ _
  rw [heq] at hh
  nlinarith

theorem eventually_g2_nonpos {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      ∀ Q e k : ℕ, 1 ≤ (e : ℝ) → 0 < (k : ℝ) →
        bulkCutoff T c e ≤ (k : ℝ) → (k : ℝ) ≤ upperCutoff T c e →
        ((g2 N T c Q e k).first 0).im ≤ 0 := by
  filter_upwards [eventually_buffers he hc] with T hbuf
  intro N hN hNT Q e k he1 hk hlow hupp
  obtain ⟨hT, hlogT, hpi, h2pi, hbudget⟩ := hbuf
  obtain ⟨hL, hE⟩ := hbudget N hN hNT
  have he0 : 0 < (e : ℝ) := by linarith
  have hlogB := lowerEndpoint_log_lower hT hc hc1 he1 hk hlow h2pi
  have hlogT' : 4 ≤ c * Real.log T := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hlogT
  have hlogB0 : 0 ≤ Real.log (lowerEndpoint c e k) := by nlinarith
  have hB1 := (Real.log_nonneg_iff (lowerEndpoint_pos he0 hk)).mp hlogB0
  have hEB : envelope N ≤ Real.log (lowerEndpoint c e k) / 2 := by nlinarith
  exact interval_slope_nonpos hL Q k hB1 (endpoint_order hT hc1 he0 hk hupp) hEB

end HardyNearZeros.Numerator2UniformFactors
end
end

/-! ## HardyNearZeros.Numerator2CandidateSlope -/
section


/-! The global log-squared lower slope of the complete finite P2 candidate.
This follows the manuscript's bulk harmonic sum and nonpositive high block.
It is not an approximation theorem for the actual zeta numerator. -/
noncomputable section
namespace HardyNearZeros.Numerator2CandidateSlope
open Filter Numerator2Candidate Numerator2UniformFactors
open Numerator1PositiveSlice (coprimeIndices)
open scoped BigOperators Topology

theorem reciprocal_lower {X : ℝ} (hX : 0 ≤ X) :
    Real.log X ≤ ∑ k ∈ positiveIntegersUpTo X, 1 / (k : ℝ) := by
  have hh := log_le_harmonic_floor X hX
  rw [harmonic_eq_sum_Icc] at hh
  simpa only [positiveIntegersUpTo, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hh

theorem positive_index_bounds {X : ℝ} {k : ℕ} (hX : 0 ≤ X)
    (hk : k ∈ positiveIntegersUpTo X) : 0 < (k : ℝ) ∧ (k : ℝ) ≤ X := by
  have hh := Finset.mem_Icc.mp hk
  constructor
  · exact_mod_cast (show 0 < k by omega)
  · exact (by exact_mod_cast hh.2 : (k : ℝ) ≤ ⌊X⌋₊).trans (Nat.floor_le hX)

theorem log_bulkCutoff {T c : ℝ} {e : ℕ} (hT : 0 < T) (he : 0 < (e : ℝ)) :
    Real.log (bulkCutoff T c e) =
      (1 - c) * (Real.log T - Real.log (2 * Real.pi)) - Real.log (e : ℝ) := by
  unfold bulkCutoff
  rw [Real.log_div (Real.rpow_pos_of_pos (by positivity : 0 < T / (2 * Real.pi)) _).ne' he.ne',
    Real.log_rpow (by positivity : 0 < T / (2 * Real.pi)),
    Real.log_div hT.ne' (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

theorem eventually_bulk_log_lower {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, N ≤ T ^ (1 - c - epsilon) →
      ∀ e : ℕ, 1 ≤ (e : ℝ) → (e : ℝ) ≤ N →
        epsilon / 2 * Real.log T ≤ Real.log (bulkCutoff T c e) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log (2 * Real.pi) / epsilon)]
    with T hT hlog
  intro N hN e he1 heN
  have he0 : 0 < (e : ℝ) := by linarith
  have hloge := Real.log_le_log he0 (heN.trans hN)
  rw [Real.log_rpow (by linarith : 0 < T)] at hloge
  have hpi0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hpi := (div_le_iff₀ he).mp hlog
  rw [log_bulkCutoff (by linarith : 0 < T) he0]
  nlinarith [mul_nonneg hc.le hpi0]

theorem eventually_block_slope {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T ^ (1 - c - epsilon) →
      ∀ d e : ℕ, 1 ≤ (e : ℝ) → (e : ℝ) ≤ N →
        ((block N T c d e).first 0).im ≤
          -(c * epsilon / (64 * Real.pi) * T * (Real.log T) ^ 2) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_g1_slope he hc hc1,
    eventually_g2_nonpos he hc hc1, eventually_bulk_log_lower he hc hc1]
    with T hT hg1 hg2 hbulk
  intro N hN hNR d e he1 heN
  have hT0 : 0 < T := by linarith
  have hNT : N ≤ T := hNR.trans (Real.rpow_le_self_of_one_le hT.le (by linarith))
  have hC0 : 0 ≤ c / (32 * Real.pi) * T * Real.log T := by
    exact mul_nonneg (mul_nonneg (div_nonneg hc.le (by positivity)) hT0.le) (Real.log_pos hT).le
  have he0 : 0 < (e : ℝ) := by linarith
  have hX0 : 0 ≤ bulkCutoff T c e := by
    exact (div_pos (Real.rpow_pos_of_pos (by positivity : 0 < T / (2 * Real.pi)) _) he0).le
  have hY0 : 0 ≤ upperCutoff T c e := by
    exact (div_pos (Real.rpow_pos_of_pos (div_pos hT0 Real.pi_pos) _) he0).le
  have hsum1 := Finset.sum_le_sum (s := positiveIntegersUpTo (bulkCutoff T c e))
    (fun k hk => hg1 N hN hNT (d * e) e k he1
      (positive_index_bounds hX0 hk).1 (positive_index_bounds hX0 hk).2)
  have hsum2 : (∑ k ∈ highIndices T c e, ((g2 N T c (d * e) e k).first 0).im) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    obtain ⟨hk, hlow⟩ := Finset.mem_filter.mp hk
    exact hg2 N hN hNT (d * e) e k he1 (positive_index_bounds hY0 hk).1
      hlow.le (positive_index_bounds hY0 hk).2
  have hhar := (hbulk N hNR e he1 heN).trans (reciprocal_lower hX0)
  have hh := mul_le_mul_of_nonneg_left hhar hC0
  have hsum_eq : (∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e),
      -(c / (32 * Real.pi) * T * Real.log T / (k : ℝ))) =
      -(c / (32 * Real.pi) * T * Real.log T) *
        ∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e), 1 / (k : ℝ) := by
    simp only [Finset.mul_sum, div_eq_mul_inv, neg_mul, one_mul]
  rw [hsum_eq] at hsum1
  have hh' : c * epsilon / (64 * Real.pi) * T * (Real.log T) ^ 2 ≤
      c / (32 * Real.pi) * T * Real.log T *
        ∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e), 1 / (k : ℝ) := by
    convert hh using 1; ring
  change ((∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e), (g1 N T (d * e) k).first 0) +
    ∑ k ∈ highIndices T c e, (g2 N T c (d * e) e k).first 0).im ≤ _
  simp only [Complex.add_im, Complex.im_sum]
  nlinarith only [hsum1, hsum2, hh']

theorem model_first_zero (N T c : ℝ) :
    ((model N T c).first 0).im =
      -(∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
        ∑ e ∈ coprimeIndices N d, resonatorCoeff N e / Real.sqrt (e : ℝ) *
          ((block N T c d e).first 0).im) := by
  change (-(∑ d ∈ positiveIntegersUpTo N, (((resonatorCoeff N d) ^ 2 : ℝ) : ℂ) *
    ∑ e ∈ coprimeIndices N d, ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
      (block N T c d e).first 0)).im = _
  simp only [Complex.neg_im, Complex.im_sum, Complex.im_ofReal_mul]

theorem model_slope_of_block {N T c K : ℝ}
    (hblock : ∀ d ∈ positiveIntegersUpTo N, ∀ e ∈ coprimeIndices N d,
      ((block N T c d e).first 0).im ≤ -K) :
    K * resonatorGain N ≤ ((model N T c).first 0).im := by
  rw [model_first_zero]
  have hh : (∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
      ∑ e ∈ coprimeIndices N d, resonatorCoeff N e / Real.sqrt (e : ℝ) *
        ((block N T c d e).first 0).im) ≤ -K * resonatorGain N := by
    calc
      _ ≤ ∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
          ∑ e ∈ coprimeIndices N d, resonatorCoeff N e / Real.sqrt (e : ℝ) * (-K) := by
        apply Finset.sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_left (hblock d hd e he)
          (div_nonneg (resonatorCoeff_nonneg N e) (Real.sqrt_nonneg _))
      _ = _ := by
        simp only [resonatorGain, coprimeIndices, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_congr rfl
        intro e he
        ring
  linarith

theorem eventually_model_slope {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T ^ (1 - c - epsilon) →
      (c * epsilon / (64 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        ((model N T c).first 0).im := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_block_slope he hc hc1] with T hT hblock
  intro N hN hNR
  have hN0 : 0 ≤ N := (Real.rpow_pos_of_pos hT _).le.trans hN
  apply model_slope_of_block
  intro d hd e he
  have heb := Numerator1PositiveSlice.inner_bounds hN0 hd he
  have he1 : 1 ≤ (e : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  exact hblock N hN hNR d e he1 heb.2

theorem uniform_model_slope {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → T ^ epsilon ≤ N → N ≤ T ^ (1 - c - epsilon) →
      (c * epsilon / (64 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        (deriv (model N T c).value 0).im := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_model_slope he hc hc1)
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hNR
  rw [((model N T c).derivative 0).deriv]
  exact hT1 T ((le_max_right _ _).trans hT) N hN hNR

end HardyNearZeros.Numerator2CandidateSlope
end
end

/-! ## HardyNearZeros.Numerator2LocalCurvature -/
section





/-! P2's g1/g2 curvature estimates on the theorem's shift range. The
k-dependent plus-only product is retained; its harmonic average remains
to be bounded before obtaining the full candidate curvature estimate. -/
noncomputable section
namespace HardyNearZeros.Numerator2LocalCurvature
open Filter Numerator2EulerFactors Numerator2EulerCalculus Numerator2PrimeWeights
open Numerator2ShiftFactors Numerator2ShiftProducts Numerator2Candidate
open Numerator2HeightBounds Numerator2EndpointBounds
open scoped Topology

theorem euler_norms {N H : ℝ} (hL : 8 ≤ resonatorL N) (hH : 1 ≤ H)
    (hE : envelope N ≤ H) (hcap : (Real.log (resonatorL N)) ^ 2 ≤ H)
    (Q k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1 / H) :
    ‖Numerator2EulerFactors.value N Q k δ‖ ≤ baseProduct N Q k * Real.exp 1 ∧
    ‖firstOn (indices N Q) N k δ‖ ≤ baseProduct N Q k * Real.exp 1 * H ∧
    ‖secondOn (indices N Q) N k δ‖ ≤ 2 * (baseProduct N Q k * Real.exp 1) * H ^ 2 := by
  have hM := majorant_nonneg N Q k δ
  have hD := mul_nonneg (baseProduct_nonneg N Q k) (Real.exp_pos 1).le
  have hE0 := envelope_nonneg N
  have hm := majorant_le (by linarith : 0 < H) hE Q k hδ
  have hpoly : (envelope N) ^ 2 + (Real.log (resonatorL N)) ^ 2 * envelope N ≤ 2 * H ^ 2 := by
    nlinarith [mul_le_mul hcap hE hE0 (show 0 ≤ H by linarith)]
  refine ⟨(norm_product_subset hL Q k (Finset.Subset.refl _) δ).trans hm, ?_, ?_⟩
  · exact (firstOn_norm_subset hL Q k (Finset.Subset.refl _) δ).trans (mul_le_mul hm hE hE0 hD)
  · have hh := mul_le_mul hm hpoly
      (by positivity : 0 ≤ (envelope N) ^ 2 + (Real.log (resonatorL N)) ^ 2 * envelope N) hD
    exact (secondOn_norm_subset hL Q k (Finset.Subset.refl _) δ).trans (by nlinarith only [hh])

theorem factor_second_norm_le {N A B H : ℝ} (hL : 8 ≤ resonatorL N)
    (hB : 1 ≤ B) (hBA : B ≤ A) (hH : 1 ≤ H) (hlog : Real.log A ≤ H)
    (hE : envelope N ≤ H) (hcap : (Real.log (resonatorL N)) ^ 2 ≤ H)
    (Q k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1 / H) :
    ‖(factorModel N Q k A B).second δ‖ ≤
      22 * Real.exp 1 * A * H ^ 2 * baseProduct N Q k := by
  obtain ⟨hv, hf, hs⟩ := euler_norms hL hH hE hcap Q k hδ
  have hA : 0 ≤ A := by linarith
  have h1 := mul_le_mul (Numerator2PrefactorNorms.second_norm_le hB hBA hH hlog δ) hv
    (norm_nonneg _) (by positivity : 0 ≤ 10 * A * H ^ 2)
  have h2 := mul_le_mul (Numerator2PrefactorNorms.first_norm_le hB hBA hH hlog δ) hf
    (norm_nonneg _) (by positivity : 0 ≤ 4 * A * H)
  have h3 := mul_le_mul (Numerator2PrefactorNorms.value_norm_le hB hBA δ) hs
    (norm_nonneg _) (by positivity : 0 ≤ 2 * A)
  have hh := (norm_add_le
    (Numerator2Prefactor.second A B δ * Numerator2EulerFactors.value N Q k δ +
      2 * Numerator2Prefactor.first A B δ * firstOn (indices N Q) N k δ)
    (Numerator2Prefactor.value A B δ * secondOn (indices N Q) N k δ)).trans
      (add_le_add_right (norm_add_le _ _) _)
  norm_num only [norm_mul, Complex.norm_ofNat] at hh
  change ‖Numerator2Prefactor.second A B δ * Numerator2EulerFactors.value N Q k δ +
    2 * Numerator2Prefactor.first A B δ * firstOn (indices N Q) N k δ +
    Numerator2Prefactor.value A B δ * secondOn (indices N Q) N k δ‖ ≤ _
  nlinarith only [hh, h1, h2, h3]

theorem cap_le_logPrimeEnvelope {N T : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) (hNT : N ≤ T) :
    (Real.log (resonatorL N)) ^ 2 ≤ Numerator1Absorption.logPrimeEnvelope T := by
  have hlog := Real.log_le_log ((Real.exp_pos _).trans_le hN) hNT
  obtain ⟨hx, hu⟩ := log_bounds hN
  have hll := Real.log_le_log (by linarith : 0 < Real.log N) hlog
  have hcap := Numerator1Absorption.primeLogCap_le_loglog_sq hN
  have hs : (Real.log (Real.log N)) ^ 2 ≤ (Real.log (Real.log T)) ^ 2 := by nlinarith
  exact hcap.trans (hs.trans (le_add_of_nonneg_left (Real.exp_pos _).le))

theorem eventually_euler_buffers {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log T ∧
      ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
        8 ≤ resonatorL N ∧ envelope N ≤ Real.log T ∧
          (Real.log (resonatorL N)) ^ 2 ≤ Real.log T := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_uniform_budgets he (by norm_num : (0 : ℝ) < 1),
    (tendsto_rpow_atTop he).eventually_ge_atTop (Real.exp (Real.exp 1)),
    Numerator1Absorption.eventually_logPrimeEnvelope_small (by norm_num : (0 : ℝ) < 1)]
    with T hlog hbudget hlarge hcap
  refine ⟨hlog, ?_⟩
  intro N hN hNT
  obtain ⟨hL, hE⟩ := hbudget N hN hNT
  refine ⟨hL, by simpa only [one_mul] using hE, ?_⟩
  exact (cap_le_logPrimeEnvelope (hlarge.trans hN) hNT).trans (by simpa only [one_mul] using hcap.2)

theorem endpoint_log_upper {T : ℝ} {k : ℕ} (hT : 0 < T) (hk : 1 ≤ (k : ℝ)) :
    Real.log (upperEndpoint T k) ≤ Real.log T := by
  have hk0 : 0 < (k : ℝ) := by linarith
  apply Real.log_le_log (upperEndpoint_pos hT hk0)
  apply div_le_self hT.le
  nlinarith [Real.pi_gt_three]

theorem eventually_g1_second {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      ∀ Q e k : ℕ, 1 ≤ (e : ℝ) → 1 ≤ (k : ℝ) →
        (k : ℝ) ≤ bulkCutoff T c e → ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
        ‖(g1 N T Q k).second δ‖ ≤
          22 * Real.exp 1 * upperEndpoint T k * (Real.log T) ^ 2 * baseProduct N Q k := by
  filter_upwards [eventually_euler_buffers he, Numerator2UniformFactors.eventually_buffers he hc]
    with T hEuler hbuf
  intro N hN hNT Q e k he1 hk1 hcut δ hδ
  obtain ⟨hH, hbounds⟩ := hEuler
  obtain ⟨hL, hE, hcap⟩ := hbounds N hN hNT
  obtain ⟨hT, hlogT, hpi, h2pi, hbudget⟩ := hbuf
  have hk : 0 < (k : ℝ) := by linarith
  have hA := upperEndpoint_pos hT hk
  have hlogA := upperEndpoint_log_lower hT hc he1 hk
    (hcut.trans (bulkCutoff_le_upperCutoff hT.le hc1.le e)) hpi
  have hlogT' := (div_le_iff₀ hc).mp hlogT
  have hA2 : 1 ≤ upperEndpoint T k / 2 := by
    have hh := Real.log_le_sub_one_of_pos hA
    nlinarith
  exact factor_second_norm_le hL hA2 (by linarith) hH (endpoint_log_upper hT hk1)
    hE hcap Q k hδ

theorem eventually_g2_second {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      ∀ Q e k : ℕ, 1 ≤ (e : ℝ) → 1 ≤ (k : ℝ) →
        bulkCutoff T c e ≤ (k : ℝ) → (k : ℝ) ≤ upperCutoff T c e →
        ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
        ‖(g2 N T c Q e k).second δ‖ ≤
          22 * Real.exp 1 * upperEndpoint T k * (Real.log T) ^ 2 * baseProduct N Q k := by
  filter_upwards [eventually_euler_buffers he, Numerator2UniformFactors.eventually_buffers he hc]
    with T hEuler hbuf
  intro N hN hNT Q e k he1 hk1 hlow hupp δ hδ
  obtain ⟨hH, hbounds⟩ := hEuler
  obtain ⟨hL, hE, hcap⟩ := hbounds N hN hNT
  obtain ⟨hT, hlogT, hpi, h2pi, hbudget⟩ := hbuf
  have hk : 0 < (k : ℝ) := by linarith
  have he0 : 0 < (e : ℝ) := by linarith
  have hlogB := lowerEndpoint_log_lower hT hc hc1 he1 hk hlow h2pi
  have hlogT' := (div_le_iff₀ hc).mp hlogT
  have hB : 1 ≤ lowerEndpoint c e k :=
    (Real.log_nonneg_iff (lowerEndpoint_pos he0 hk)).mp (by nlinarith)
  exact factor_second_norm_le hL hB (endpoint_order hT hc1 he0 hk hupp) hH
    (endpoint_log_upper hT hk1) hE hcap Q k hδ

theorem uniform_local_curvature {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → T ^ epsilon ≤ N → N ≤ T →
      ∀ Q e k : ℕ, 1 ≤ (e : ℝ) → 1 ≤ (k : ℝ) → ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
        ((k : ℝ) ≤ bulkCutoff T c e →
          ‖(g1 N T Q k).second δ‖ ≤
            22 * Real.exp 1 * upperEndpoint T k * (Real.log T) ^ 2 * baseProduct N Q k) ∧
        (bulkCutoff T c e ≤ (k : ℝ) → (k : ℝ) ≤ upperCutoff T c e →
          ‖(g2 N T c Q e k).second δ‖ ≤
            22 * Real.exp 1 * upperEndpoint T k * (Real.log T) ^ 2 * baseProduct N Q k) := by
  have hh := (eventually_g1_second he hc hc1).and (eventually_g2_second he hc hc1)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp hh
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hNT Q e k he1 hk1 δ hδ
  obtain ⟨h1, h2⟩ := hT1 T ((le_max_right _ _).trans hT)
  exact ⟨fun hk => h1 N hN hNT Q e k he1 hk1 hk δ hδ,
    fun hlo hhi => h2 N hN hNT Q e k he1 hk1 hlo hhi δ hδ⟩

end HardyNearZeros.Numerator2LocalCurvature
end
end
