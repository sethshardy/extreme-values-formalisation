import HardyNearZeros.Numerator2SqrtSum
import HardyNearZeros.Numerator1Ranges
import HardyNearZeros.Numerator2CandidateCurvature
import HardyNearZeros.Numerator2LocalCurvature
import HardyNearZeros.Numerator2RankinWeights
import HardySupport.LogarithmicWeights

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2SecondErrorArithmetic -/
section


/-! Sum the local progression majorant to the manuscript's global E2 scale. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2SecondErrorArithmetic

def atom (T N : ℝ) (m n k : ℕ) : ℝ :=
  resonatorCoeff N m * resonatorCoeff N n * (n : ℝ) / Real.sqrt (k : ℝ) *
    Real.sqrt T * (Real.log T) ^ 2

def budget (T N c : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, atom T N m n k

def scale (T N c : ℝ) : ℝ := T ^ (1 - c / 2) * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2

theorem budget_factor (T N c : ℝ) :
    budget T N c = Real.sqrt T * (Real.log T) ^ 2 *
      (∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)), 1 / Real.sqrt (k : ℝ)) *
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          resonatorCoeff N m * resonatorCoeff N n * (n : ℝ) := by
  unfold budget
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  unfold atom
  ring

theorem cutoff_sqrt_le {T c : ℝ} (hT : 4 ≤ T) (hc1 : c < 1) :
    Real.sqrt T * Real.sqrt (Numerator1Expansion.upperCutoff T (1 - c)) ≤ T ^ (1 - c / 2) := by
  have hT0 : 0 < T := by linarith
  have hK : Numerator1Expansion.upperCutoff T (1 - c) ≤ T ^ (1 - c) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ Real.sqrt T * Real.sqrt (T ^ (1 - c)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg T)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
      congr 1
      ring

theorem budget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc1 : c < 1) :
    budget T N c ≤ 2 * scale T N c := by
  rw [budget_factor]
  have hK0 : 0 ≤ Numerator1Expansion.upperCutoff T (1 - c) := Real.rpow_nonneg (by positivity) _
  have hk := Numerator2SqrtSum.sum_le hK0
  have hp := Numerator2SqrtSum.weighted_pairs_le hN
  have hh := cutoff_sqrt_le hT hc1
  have hpair0 : 0 ≤ ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      resonatorCoeff N m * resonatorCoeff N n * (n : ℝ) := by
    exact Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun n hn =>
      mul_nonneg (mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n)) (Nat.cast_nonneg n)))
  calc
    _ ≤ Real.sqrt T * (Real.log T) ^ 2 *
        (2 * Real.sqrt (Numerator1Expansion.upperCutoff T (1 - c))) * (N ^ 2 * (coefficientSum N) ^ 2) := by
      gcongr
    _ = 2 * (Real.sqrt T * Real.sqrt (Numerator1Expansion.upperCutoff T (1 - c))) *
        N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by ring
    _ ≤ 2 * scale T N c := by
      have h1 := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg N)
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log T))
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (coefficientSum N))
      unfold scale
      convert h4 using 1
      ring

end HardyNearZeros.Numerator2SecondErrorArithmetic
end
end

/-! ## HardyNearZeros.Numerator2SecondErrorBound -/
section




/-! The global E2 estimate for the actual prime main sum. Gcd reduction
supplies the coprime parameters; squarefreeness follows from coefficient
support. No error estimate or candidate approximation is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2SecondErrorBound
open Filter Numerator2GCDReduction Numerator2ProgressionMain
open scoped Topology

def meanAtom (T N c δ : ℝ) (m n k : ℕ) : ℂ :=
  ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) *
    meanKernel T c δ (numerator m n) (denominator m n) k

def meanMain (T N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, meanAtom T N c δ m n k

theorem eventually_prime_mean (hGRH : GRH) : ∃ E : ℝ, 0 < E ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ N δ : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ‖Numerator2ZerosApplication.primeMain T N c δ - meanMain T N c δ‖ ≤
        E * Numerator2SecondErrorArithmetic.budget T N c := by
  obtain ⟨E, hE, hlocal⟩ := eventually_local_error hGRH
  refine ⟨E, hE, ?_⟩
  intro c hc hc1
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlocal c hc hc1] with T hT hatom
  intro N δ hN hNT hδ
  have hb (k : ℕ) (hk : k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)))
      (m : ℕ) (hm : m ∈ positiveIntegersUpTo N) (n : ℕ) (hn : n ∈ positiveIntegersUpTo N) :
      ‖Numerator2ZerosApplication.primeAtom T N c δ m n k - meanAtom T N c δ m n k‖ ≤
        E * Numerator2SecondErrorArithmetic.atom T N m n k := by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    have hmN : (m : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2
    have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
    have hkK : (k : ℝ) ≤ Numerator1Expansion.upperCutoff T (1 - c) :=
      (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).mp (Finset.mem_Icc.mp hk).2
    have hr0 := mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n)
    rw [Numerator2PrimeMainGCD.primeAtom_eq_kernel T N c δ hm0 hn0 hk0, meanAtom,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      kernel_reduced T c δ hm0 k]
    by_cases hr : resonatorCoeff N n = 0
    · simp [hr, Numerator2SecondErrorArithmetic.atom]
    obtain ⟨ha, hb, ham, hbn, hcop, _, _⟩ := data hm0 hn0
    have haN : (numerator m n : ℝ) ≤ N := (by exact_mod_cast ham : (numerator m n : ℝ) ≤ m).trans hmN
    have hbN : (denominator m n : ℝ) ≤ N := (by exact_mod_cast hbn : (denominator m n : ℝ) ≤ n).trans hnN
    have hh := hatom N δ hN hNT hδ (numerator m n) (denominator m n) k
      ha hb hk0 haN hbN hkK (denominator_squarefree hr) hcop
    calc
      _ ≤ (resonatorCoeff N m * resonatorCoeff N n) *
          (E * Real.sqrt T * (denominator m n : ℝ) / Real.sqrt (k : ℝ) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_left hh hr0
      _ ≤ (resonatorCoeff N m * resonatorCoeff N n) *
          (E * Real.sqrt T * (n : ℝ) / Real.sqrt (k : ℝ) * (Real.log T) ^ 2) := by
        gcongr
      _ = _ := by unfold Numerator2SecondErrorArithmetic.atom; ring
  have he : Numerator2ZerosApplication.primeMain T N c δ - meanMain T N c δ =
      ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          (Numerator2ZerosApplication.primeAtom T N c δ m n k - meanAtom T N c δ m n k) := by
    simp only [Numerator2ZerosApplication.primeMain, meanMain, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          ‖Numerator2ZerosApplication.primeAtom T N c δ m n k - meanAtom T N c δ m n k‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun m hm => norm_sum_le _ _)
    _ ≤ ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          E * Numerator2SecondErrorArithmetic.atom T N m n k := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => hb k hk m hm n hn)
    _ = _ := by simp only [Numerator2SecondErrorArithmetic.budget, Finset.mul_sum]

theorem eventually_prime_mean_scale (hGRH : GRH) : ∃ E : ℝ, 0 < E ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ N δ : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ‖Numerator2ZerosApplication.primeMain T N c δ - meanMain T N c δ‖ ≤
        E * Numerator2SecondErrorArithmetic.scale T N c := by
  obtain ⟨E, hE, hprime⟩ := eventually_prime_mean hGRH
  refine ⟨2 * E, by positivity, ?_⟩
  intro c hc hc1
  filter_upwards [eventually_ge_atTop (4 : ℝ), hprime c hc hc1] with T hT hbound
  intro N δ hN hNT hδ
  have hh := mul_le_mul_of_nonneg_left (Numerator2SecondErrorArithmetic.budget_le hT hN hc1) hE.le
  exact (hbound N δ hN hNT hδ).trans (by convert hh using 1; ring)

theorem uniform_actual_mean_approximation (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E1 E2 : ℝ, 0 < E1 ∧ 0 < E2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N δ : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - meanMain T N c δ‖ ≤
        E1 * Numerator2FirstErrorBound.scale T N c + E2 * Numerator2SecondErrorArithmetic.scale T N c := by
  obtain ⟨E1, hE1, hfirst⟩ := Numerator2FirstErrorBound.eventually_actual_prime_approximation hZ2 hGRH.1
  obtain ⟨E2, hE2, hsecond⟩ := eventually_prime_mean_scale hGRH
  refine ⟨E1, E2, hE1, hE2, ?_⟩
  intro c hc hc1
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp ((hfirst c hc hc1).and (hsecond c hc hc1))
  refine ⟨max 4 T1, le_max_left _ _, ?_⟩
  intro T N δ hT hN hNT hδ Z hZ
  obtain ⟨hf, hs⟩ := hT1 T ((le_max_right _ _).trans hT)
  exact (norm_sub_le_norm_sub_add_norm_sub (secondNumerator chiStandard Z N c δ)
    (Numerator2ZerosApplication.primeMain T N c δ) (meanMain T N c δ)).trans
      (add_le_add (hf N δ hN hNT hδ Z hZ) (hs N δ hN hNT hδ))

end HardyNearZeros.Numerator2SecondErrorBound
end
end

/-! ## HardyNearZeros.Numerator2MeanFirstGCD -/
section



/-! Put the already approximating finite Ramanujan mean into the paper's
first gcd coordinates, before reindexing k and n. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2MeanFirstGCD
open Numerator2GCDReduction Numerator2ProgressionMain Numerator2SecondErrorBound
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (nIndices)

theorem reduced_common_factor {d : ℕ} (hd : 0 < d) {m n : ℕ} (hcop : Nat.Coprime m n) :
    numerator (d * m) (d * n) = m ∧ denominator (d * m) (d * n) = n := by
  simp only [numerator, denominator, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hd, and_self]

theorem meanMain_gcd {T N c : ℝ} (hN : 0 ≤ N) (δ : ℝ) :
    meanMain T N c δ =
      ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
          ∑ m ∈ coprimeIndices N d, ∑ n ∈ nIndices N d m,
            ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * meanKernel T c δ m n k := by
  unfold meanMain meanAtom
  apply Finset.sum_congr rfl
  intro k hk
  rw [Numerator1GCDWeights.weighted_sum_gcd hN]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hcop : Nat.Coprime m n := (Finset.mem_filter.mp hn).2.symm
  obtain ⟨hmE, hnE⟩ := reduced_common_factor (Finset.mem_Icc.mp hd).1 hcop
  rw [hmE, hnE]

def inner (N T c δ : ℝ) (d m : ℕ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ n ∈ nIndices N d m, (resonatorCoeff N n : ℂ) * meanKernel T c δ m n k

theorem meanMain_eq_inner {T N c : ℝ} (hN : 0 ≤ N) (δ : ℝ) :
    meanMain T N c δ = ∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
      ∑ m ∈ coprimeIndices N d, (resonatorCoeff N m : ℂ) * inner N T c δ d m := by
  rw [meanMain_gcd hN]
  rw [Finset.sum_comm]
  unfold inner
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro n hn
  push_cast
  ring

end HardyNearZeros.Numerator2MeanFirstGCD
end
end

/-! ## HardyNearZeros.Numerator2SecondGCD -/
section




/-! The second finite gcd substitution, including coefficient support and
every coprimality condition of the truncated completion kernels. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2SecondGCD
open Numerator2ReindexedTerms Numerator2ArithmeticKernels Numerator2ProgressionMain
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (nIndices)

theorem coprime_conditions (d m e j b : ℕ) :
    (Nat.Coprime j b ∧ (Nat.Coprime (e * b) d ∧ Nat.Coprime (e * b) m) ∧ Nat.Coprime e b) ↔
      (Nat.Coprime e (d * m) ∧ Nat.Coprime b (d * e * m * j)) := by
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  have h1 : Nat.Coprime j b ↔ Nat.Coprime b j := Nat.coprime_comm
  have h2 : Nat.Coprime e b ↔ Nat.Coprime b e := Nat.coprime_comm
  tauto

theorem pointwise (N T c δ : ℝ) (hT : 0 < T) (hc : c < 1) (d : ℕ)
    {m e j b : ℕ} (hm : 0 < m) (he : 0 < e) (hj : 0 < j) (hb : 0 < b) :
    (if Nat.Coprime j b then
      if Nat.Coprime (e * b) d ∧ Nat.Coprime (e * b) m then
        ((resonatorCoeff N m * resonatorCoeff N (e * b) : ℝ) : ℂ) *
          meanKernel T c δ m (e * b) (e * j) else 0 else 0) =
    (if Nat.Coprime e (d * m) then if Nat.Coprime b (d * e * m * j) then
      -((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) * positive N δ m * negative N δ b *
        prefactor T c δ e j else 0 else 0) := by
  classical
  have hcond := coprime_conditions d m e j b
  by_cases heb : Nat.Coprime e b
  · by_cases hjb : Nat.Coprime j b
    · have ht := weighted_meanKernel N T c δ hT hc he hb hm hj heb hjb
      by_cases hdm : Nat.Coprime (e * b) d ∧ Nat.Coprime (e * b) m
      · obtain ⟨hE, hB⟩ := hcond.mp ⟨hjb, hdm, heb⟩
        simp only [if_pos hjb, if_pos hdm, if_pos hE, if_pos hB]
        exact ht
      · have hnot : ¬(Nat.Coprime e (d * m) ∧ Nat.Coprime b (d * e * m * j)) := by tauto
        by_cases hE : Nat.Coprime e (d * m)
        · have hB : ¬Nat.Coprime b (d * e * m * j) := fun hB => hnot ⟨hE, hB⟩
          simp only [if_pos hjb, if_neg hdm, if_pos hE, if_neg hB]
        · simp only [if_pos hjb, if_neg hdm, if_neg hE]
    · have hnot : ¬(Nat.Coprime e (d * m) ∧ Nat.Coprime b (d * e * m * j)) := by tauto
      by_cases hE : Nat.Coprime e (d * m)
      · have hB : ¬Nat.Coprime b (d * e * m * j) := fun hB => hnot ⟨hE, hB⟩
        simp only [if_neg hjb, if_pos hE, if_neg hB]
      · simp only [if_neg hjb, if_neg hE]
  · have hr : resonatorCoeff N (e * b) = 0 := by
      rw [Numerator2ReindexedKernel.coefficient_support, if_neg heb]
    have hnot : ¬(Nat.Coprime e (d * m) ∧ Nat.Coprime b (d * e * m * j)) := by tauto
    by_cases hE : Nat.Coprime e (d * m)
    · have hB : ¬Nat.Coprime b (d * e * m * j) := fun hB => hnot ⟨hE, hB⟩
      simp only [hr, mul_zero, Complex.ofReal_zero, zero_mul, ite_self, if_neg hB]
    · simp only [hr, mul_zero, Complex.ofReal_zero, zero_mul, ite_self, if_neg hE]

def reindexed (N T c δ : ℝ) (d m : ℕ) : ℂ :=
  -(∑ e ∈ (positiveIntegersUpTo (N / (d : ℝ))).filter (fun e => Nat.Coprime e (d * m)),
    ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
      ∑ j ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
        prefactor T c δ e j *
          ∑ b ∈ (positiveIntegersUpTo (N / (d * e : ℕ))).filter
              (fun b => Nat.Coprime b (d * e * m * j)), positive N δ m * negative N δ b)

theorem weighted_inner_reindexed {N T c : ℝ} (hN : 0 ≤ N) (hT : 0 < T) (hc : c < 1)
    (δ : ℝ) {d m : ℕ} (hm : 0 < m) :
    (resonatorCoeff N m : ℂ) * Numerator2MeanFirstGCD.inner N T c δ d m = reindexed N T c δ d m := by
  classical
  let X := Numerator1Expansion.upperCutoff T (1 - c)
  let Y := N / (d : ℝ)
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY : 0 ≤ Y := div_nonneg hN (Nat.cast_nonneg d)
  have heq : (resonatorCoeff N m : ℂ) * Numerator2MeanFirstGCD.inner N T c δ d m =
      ∑ k ∈ positiveIntegersUpTo X, ∑ n ∈ positiveIntegersUpTo Y,
        if Nat.Coprime n d ∧ Nat.Coprime n m then
          ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * meanKernel T c δ m n k else 0 := by
    unfold Numerator2MeanFirstGCD.inner nIndices coprimeIndices
    simp only [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnd : Nat.Coprime n d
    · by_cases hnm : Nat.Coprime n m
      · rw [if_pos hnd, if_pos hnm, if_pos (And.intro hnd hnm)]
        push_cast
        ring
      · rw [if_pos hnd, if_neg hnm, if_neg (fun h => hnm h.2), mul_zero]
    · rw [if_neg hnd, if_neg (fun h => hnd h.1), mul_zero]
  rw [heq, Numerator2RectangularGCD.sum_gcd hX hY]
  have hjcut (e : ℕ) : X / (e : ℝ) = Numerator2Candidate.upperCutoff T c e := rfl
  have hbcut (e : ℕ) : Y / (e : ℝ) = N / (d * e : ℕ) := by
    dsimp [Y]
    push_cast
    rw [div_div]
  simp_rw [hjcut, hbcut]
  unfold reindexed
  rw [← Finset.sum_neg_distrib]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  have he0 : 0 < e := (Finset.mem_Icc.mp he).1
  by_cases hE : Nat.Coprime e (d * m)
  · simp only [if_pos hE]
    rw [← neg_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
    rw [pointwise N T c δ hT hc d hm he0 hj0 hb0, if_pos hE]
    split_ifs <;> ring
  · simp only [if_neg hE]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro b hb
    rw [pointwise N T c δ hT hc d hm he0 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hb).1,
      if_neg hE]

end HardyNearZeros.Numerator2SecondGCD
end
end

/-! ## HardyNearZeros.Numerator2TruncatedMain -/
section


/-! The exact finite two-block main term before Rankin completion. The
inner positive/Mobius kernels retain both original resonator cutoffs. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2TruncatedMain
open Numerator2ArithmeticKernels Numerator2ReindexedTerms
open Numerator1PositiveSlice (coprimeIndices)

def pairSum (N δ : ℝ) (d e m j : ℕ) : ℂ :=
  ∑ b ∈ (positiveIntegersUpTo (N / (d * e : ℕ))).filter
    (fun b => Nat.Coprime b (d * e * m * j)), positive N δ m * negative N δ b

def block (N T c δ : ℝ) (d e m : ℕ) : ℂ :=
  (∑ j ∈ positiveIntegersUpTo (Numerator2Candidate.bulkCutoff T c e),
    Numerator2Prefactor.value (Numerator2Candidate.upperEndpoint T j)
      (Numerator2Candidate.upperEndpoint T j / 2) δ * pairSum N δ d e m j) +
  ∑ j ∈ Numerator2Candidate.highIndices T c e,
    Numerator2Prefactor.value (Numerator2Candidate.upperEndpoint T j)
      (Numerator2Candidate.lowerEndpoint c e j) δ * pairSum N δ d e m j

def value (T N c δ : ℝ) : ℂ :=
  -(∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
    ∑ m ∈ coprimeIndices N d,
      ∑ e ∈ (positiveIntegersUpTo (N / (d : ℝ))).filter (fun e => Nat.Coprime e (d * m)),
        ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) * block N T c δ d e m)

theorem sum_split {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (F G : ℕ → ℂ) :
    (∑ j ∈ positiveIntegersUpTo B, if (j : ℝ) ≤ A then F j else G j) =
      (∑ j ∈ positiveIntegersUpTo A, F j) +
        ∑ j ∈ (positiveIntegersUpTo B).filter (fun j : ℕ => A < (j : ℝ)), G j := by
  classical
  rw [← Numerator1Expansion.positive_indices_filter hA hAB,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hja : (j : ℝ) ≤ A
  · simp [hja, not_lt.mpr hja]
  · simp [hja, lt_of_not_ge hja]

theorem block_sum {T c : ℝ} (hT : 0 < T) (hc : c < 1) (N δ : ℝ)
    (d m : ℕ) {e : ℕ} (he : 0 < e) :
    (∑ j ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
      prefactor T c δ e j * pairSum N δ d e m j) = block N T c δ d e m := by
  unfold prefactor block Numerator2Candidate.highIndices
  simp only [ite_mul]
  apply sum_split
  · unfold Numerator2Candidate.bulkCutoff
    positivity
  · exact Numerator2EndpointBounds.bulkCutoff_le_upperCutoff hT.le hc.le e

theorem reindexed_eq_block {N T c : ℝ} (hT : 0 < T) (hc : c < 1)
    (δ : ℝ) (d m : ℕ) :
    Numerator2SecondGCD.reindexed N T c δ d m =
      -(∑ e ∈ (positiveIntegersUpTo (N / (d : ℝ))).filter (fun e => Nat.Coprime e (d * m)),
        ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) * block N T c δ d e m) := by
  unfold Numerator2SecondGCD.reindexed
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [← block_sum hT hc N δ d m (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1]
  rfl

theorem meanMain_eq_truncated {T N c : ℝ} (hT : 0 < T) (hN : 0 ≤ N) (hc : c < 1) (δ : ℝ) :
    Numerator2SecondErrorBound.meanMain T N c δ = value T N c δ := by
  rw [Numerator2MeanFirstGCD.meanMain_eq_inner hN]
  unfold value
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Numerator2SecondGCD.weighted_inner_reindexed hN hT hc δ
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
    reindexed_eq_block hT hc]

theorem uniform_actual_truncated_approximation (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E1 E2 : ℝ, 0 < E1 ∧ 0 < E2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N δ : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - value T N c δ‖ ≤
        E1 * Numerator2FirstErrorBound.scale T N c + E2 * Numerator2SecondErrorArithmetic.scale T N c := by
  obtain ⟨E1, E2, hE1, hE2, hb⟩ := Numerator2SecondErrorBound.uniform_actual_mean_approximation hZ2 hGRH
  refine ⟨E1, E2, hE1, hE2, ?_⟩
  intro c hc hc1
  obtain ⟨T0, hT0, happrox⟩ := hb c hc hc1
  refine ⟨T0, hT0, ?_⟩
  intro T N δ hT hN hNT hδ Z hZ
  have hTpos : 0 < T := by linarith
  rw [← meanMain_eq_truncated hTpos (by linarith : 0 ≤ N) hc1]
  exact happrox T N δ hT hN hNT hδ Z hZ

end HardyNearZeros.Numerator2TruncatedMain
end
end

/-! ## HardyNearZeros.Numerator2CompletionGrouping -/
section



/-! Group the exact truncated main by d,e,k, so both original resonator
cutoffs are compared with the already checked completed Euler candidate. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2CompletionGrouping
open Numerator1PositiveSlice (coprimeIndices)
open Numerator2ArithmeticKernels Numerator2CompletedSupport Numerator2ReindexedTerms

theorem coprime_swap (s : Finset ℕ) (d : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ s.filter (fun m => Nat.Coprime m d),
      ∑ e ∈ s.filter (fun e => Nat.Coprime e (d * m)), F m e) =
    ∑ e ∈ s.filter (fun e => Nat.Coprime e d),
      ∑ m ∈ s.filter (fun m => Nat.Coprime m (d * e)), F m e := by
  classical
  have hguard (p : Prop) [Decidable p] (f : ℕ → ℂ) :
      (if p then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if p then f i else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [Finset.sum_filter]
  simp_rw [hguard]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro m hm
  have hc : (Nat.Coprime m d ∧ Nat.Coprime e (d * m)) ↔
      (Nat.Coprime e d ∧ Nat.Coprime m (d * e)) := by
    simp only [Nat.coprime_mul_iff_right]
    have hcomm : Nat.Coprime e m ↔ Nat.Coprime m e := Nat.coprime_comm
    tauto
  by_cases hL : Nat.Coprime m d ∧ Nat.Coprime e (d * m)
  · obtain ⟨hE, hM⟩ := hc.mp hL
    rw [if_pos hL.1, if_pos hL.2, if_pos hE, if_pos hM]
  · have hR : ¬(Nat.Coprime e d ∧ Nat.Coprime m (d * e)) := fun h => hL (hc.mpr h)
    by_cases hmd : Nat.Coprime m d <;> by_cases hed : Nat.Coprime e d
    · rw [if_pos hmd, if_neg (fun h => hL ⟨hmd, h⟩), if_pos hed, if_neg (fun h => hR ⟨hed, h⟩)]
    · rw [if_pos hmd, if_neg (fun h => hL ⟨hmd, h⟩), if_neg hed]
    · rw [if_neg hmd, if_pos hed, if_neg (fun h => hR ⟨hed, h⟩)]
    · rw [if_neg hmd, if_neg hed]

theorem pair_condition (Q k a b : ℕ) :
    (Nat.Coprime a Q ∧ Nat.Coprime b (Q * a * k)) ↔
      (Nat.Coprime a b ∧ Nat.Coprime a Q ∧ Nat.Coprime b Q ∧ Nat.Coprime b k) := by
  simp only [Nat.coprime_mul_iff_right]
  have hc : Nat.Coprime b a ↔ Nat.Coprime a b := Nat.coprime_comm
  tauto

theorem pair_sum_eq_truncated (N δ X Y : ℝ) (Q k : ℕ) :
    (∑ a ∈ (positiveIntegersUpTo X).filter (fun a => Nat.Coprime a Q),
      ∑ b ∈ (positiveIntegersUpTo Y).filter (fun b => Nat.Coprime b (Q * a * k)),
        positive N δ a * negative N δ b) = Numerator2PairCompletion.truncated N Q k X Y δ := by
  classical
  have hguard (p : Prop) [Decidable p] (f : ℕ → ℂ) :
      (if p then ∑ i ∈ positiveIntegersUpTo Y, f i else 0) =
        ∑ i ∈ positiveIntegersUpTo Y, if p then f i else 0 := by
    by_cases hp : p <;> simp [hp]
  unfold Numerator2PairCompletion.truncated
  simp only [Finset.sum_filter]
  simp_rw [hguard]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  unfold pairTerm
  have hc := pair_condition Q k a b
  by_cases hL : Nat.Coprime a Q ∧ Nat.Coprime b (Q * a * k)
  · rw [if_pos hL.1, if_pos hL.2, if_pos (hc.mp hL)]
  · have hR := fun h => hL (hc.mpr h)
    rw [if_neg hR]
    by_cases haQ : Nat.Coprime a Q
    · rw [if_pos haQ, if_neg (fun h => hL ⟨haQ, h⟩)]
    · rw [if_neg haQ]

def grouped (T N c δ : ℝ) : ℂ :=
  -(∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
    ∑ e ∈ coprimeIndices N d, ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
      ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e), prefactor T c δ e k *
        Numerator2PairCompletion.truncated N (d * e) k (N / (d : ℝ)) (N / (d * e : ℕ)) δ)

theorem truncated_eq_grouped {T c : ℝ} (hT : 0 < T) (hc : c < 1) (N δ : ℝ) :
    Numerator2TruncatedMain.value T N c δ = grouped T N c δ := by
  unfold Numerator2TruncatedMain.value grouped
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  unfold coprimeIndices
  rw [coprime_swap]
  apply Finset.sum_congr rfl
  intro e he
  have he0 : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  have hb (m : ℕ) : Numerator2TruncatedMain.block N T c δ d e m =
      ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
        prefactor T c δ e k * Numerator2TruncatedMain.pairSum N δ d e m k :=
    (Numerator2TruncatedMain.block_sum hT hc N δ d m he0).symm
  simp_rw [hb]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold Numerator2TruncatedMain.pairSum
  rw [← Finset.mul_sum, ← Finset.mul_sum, pair_sum_eq_truncated]

theorem completed_block_sum {T c : ℝ} (hT : 0 < T) (hc : c < 1) (N δ : ℝ)
    (Q : ℕ) {e : ℕ} (he : 0 < e) :
    (∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
      prefactor T c δ e k * Numerator2EulerFactors.value N Q k δ) =
      (∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.bulkCutoff T c e),
        (Numerator2Candidate.g1 N T Q k).value δ) +
      ∑ k ∈ Numerator2Candidate.highIndices T c e, (Numerator2Candidate.g2 N T c Q e k).value δ := by
  simp only [Numerator2Candidate.g1, Numerator2Candidate.g2, Numerator2Candidate.factorModel_value]
  unfold prefactor Numerator2Candidate.highIndices
  simp only [ite_mul]
  apply Numerator2TruncatedMain.sum_split
  · unfold Numerator2Candidate.bulkCutoff
    positivity
  · exact Numerator2EndpointBounds.bulkCutoff_le_upperCutoff hT.le hc.le e

theorem candidate_eq_grouped {T c : ℝ} (hT : 0 < T) (hc : c < 1) (N δ : ℝ) :
    (Numerator2Candidate.model N T c).value δ =
      -(∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
        ∑ e ∈ coprimeIndices N d, ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
            prefactor T c δ e k * Numerator2EulerFactors.value N (d * e) k δ) := by
  rw [Numerator2Candidate.model_value]
  simp only [Complex.ofReal_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [completed_block_sum hT hc N δ (d * e) (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1]

end HardyNearZeros.Numerator2CompletionGrouping
end
end

/-! ## HardyNearZeros.Numerator2CompletionError -/
section



/-! A concrete shift-independent Rankin error for completing both cutoffs
in the actual truncated main. No asymptotic smallness is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2CompletionError
open Numerator1PositiveSlice (coprimeIndices)
open Numerator2ReindexedTerms Numerator2PairCompletion Numerator2CompletionGrouping

def budget (T N c δ σ : ℝ) : ℝ :=
  ∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
    ∑ e ∈ coprimeIndices N d, (resonatorCoeff N e / Real.sqrt (e : ℝ)) *
      ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
        ‖prefactor T c δ e k‖ * rankinError N (d * e) k (N / (d : ℝ)) (N / (d * e : ℕ)) σ

def rawBudget (T N c σ : ℝ) : ℝ :=
  ∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
    ∑ e ∈ coprimeIndices N d, (resonatorCoeff N e / Real.sqrt (e : ℝ)) *
      ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
        (2 * Numerator2Candidate.upperEndpoint T k) *
          rankinError N (d * e) k (N / (d : ℝ)) (N / (d * e : ℕ)) σ

theorem norm_candidate_sub_truncated {T N c σ : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hc : c < 1) (hσ : 0 ≤ σ) (δ : ℝ) :
    ‖(Numerator2Candidate.model N T c).value δ - Numerator2TruncatedMain.value T N c δ‖ ≤ budget T N c δ σ := by
  rw [candidate_eq_grouped hT hc, truncated_eq_grouped hT hc N δ]
  have he : -(∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
        ∑ e ∈ coprimeIndices N d, ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e),
            prefactor T c δ e k * Numerator2EulerFactors.value N (d * e) k δ) - grouped T N c δ =
      -(∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
        ∑ e ∈ coprimeIndices N d, ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ positiveIntegersUpTo (Numerator2Candidate.upperCutoff T c e), prefactor T c δ e k *
            (Numerator2EulerFactors.value N (d * e) k δ - truncated N (d * e) k (N / (d : ℝ)) (N / (d * e : ℕ)) δ)) := by
    unfold grouped
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he, norm_neg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (resonatorCoeff_nonneg N d)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  have he0 : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  have hw : 0 ≤ resonatorCoeff N e / Real.sqrt (e : ℝ) :=
    div_nonneg (resonatorCoeff_nonneg N e) (Real.sqrt_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_completed_sub_truncated N (d * e) k (by positivity) (by positivity) hσ δ

theorem value_norm_le {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (δ : ℝ) :
    ‖Numerator2Prefactor.value A B δ‖ ≤ 2 * A := by
  have hA : 0 ≤ A := hB.trans hBA
  have hh := norm_sub_le (Numerator2Prefactor.power A δ) (Numerator2Prefactor.power B δ)
  rw [Numerator2PrefactorNorms.power_norm, Numerator2PrefactorNorms.power_norm,
    abs_of_nonneg hA, abs_of_nonneg hB] at hh
  rw [Numerator2Prefactor.value, norm_mul]
  have hp := mul_le_mul (hh.trans (by linarith : A + B ≤ 2 * A))
    (Numerator2PrefactorNorms.pole_norm_le δ) (norm_nonneg _) (by positivity : 0 ≤ 2 * A)
  simpa only [mul_one] using hp

theorem prefactor_norm_le {T c : ℝ} (hT : 0 < T) (hc : c < 1) {e k : ℕ}
    (he : 0 < e) (hk : 0 < k) (hcut : (k : ℝ) ≤ Numerator2Candidate.upperCutoff T c e) (δ : ℝ) :
    ‖prefactor T c δ e k‖ ≤ 2 * Numerator2Candidate.upperEndpoint T k := by
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold prefactor
  split_ifs
  · apply value_norm_le
    · unfold Numerator2Candidate.upperEndpoint; positivity
    · have hh := Numerator2EndpointBounds.upperEndpoint_pos hT hkR
      linarith
  · exact value_norm_le (Numerator2EndpointBounds.lowerEndpoint_pos heR hkR).le
      (Numerator2EndpointBounds.endpoint_order hT hc heR hkR hcut) δ

theorem budget_le_raw {T N c : ℝ} (hT : 0 < T) (hN : 0 ≤ N) (hc : c < 1) (δ σ : ℝ) :
    budget T N c δ σ ≤ rawBudget T N c σ := by
  apply Finset.sum_le_sum
  intro d hd
  have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro e he
  have he0 : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (resonatorCoeff_nonneg N e) (Real.sqrt_nonneg _))
  apply Finset.sum_le_sum
  intro k hk
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  have hcut : (k : ℝ) ≤ Numerator2Candidate.upperCutoff T c e :=
    (Nat.le_floor_iff (by unfold Numerator2Candidate.upperCutoff; positivity)).mp (Finset.mem_Icc.mp hk).2
  exact mul_le_mul_of_nonneg_right (prefactor_norm_le hT hc he0 hk0 hcut δ)
    (rankinError_nonneg N (d * e) k (by positivity) (by positivity) σ)

theorem norm_candidate_sub_truncated_raw {T N c σ : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hc : c < 1) (hσ : 0 ≤ σ) (δ : ℝ) :
    ‖(Numerator2Candidate.model N T c).value δ - Numerator2TruncatedMain.value T N c δ‖ ≤ rawBudget T N c σ :=
  (norm_candidate_sub_truncated hT hN hc hσ δ).trans (budget_le_raw hT hN.le hc δ σ)

end HardyNearZeros.Numerator2CompletionError
end
end

/-! ## HardyNearZeros.Numerator2CandidateApproximation -/
section



/-! The actual numerator approximates the completed differentiable candidate
with explicit E1, E2 and finite Rankin errors. The final Euler-mass comparison
is not assumed and remains a separate paper obligation. -/
noncomputable section
namespace HardyNearZeros.Numerator2CandidateApproximation

theorem uniform_actual_candidate_rankin (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E1 E2 : ℝ, 0 < E1 ∧ 0 < E2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N δ : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete → ∀ σ : ℝ, 0 ≤ σ →
      ‖secondNumerator chiStandard Z N c δ - (Numerator2Candidate.model N T c).value δ‖ ≤
        E1 * Numerator2FirstErrorBound.scale T N c + E2 * Numerator2SecondErrorArithmetic.scale T N c +
          Numerator2CompletionError.rawBudget T N c σ := by
  obtain ⟨E1, E2, hE1, hE2, hb⟩ := Numerator2TruncatedMain.uniform_actual_truncated_approximation hZ2 hGRH
  refine ⟨E1, E2, hE1, hE2, ?_⟩
  intro c hc hc1
  obtain ⟨T0, hT0, happrox⟩ := hb c hc hc1
  refine ⟨T0, hT0, ?_⟩
  intro T N δ hT hN hNT hδ Z hZ σ hσ
  have hTpos : 0 < T := by linarith
  have hNpos : 0 < N := by linarith
  have hfirst := happrox T N δ hT hN hNT hδ Z hZ
  have htail : ‖Numerator2TruncatedMain.value T N c δ - (Numerator2Candidate.model N T c).value δ‖ ≤
      Numerator2CompletionError.rawBudget T N c σ := by
    rw [norm_sub_rev]
    exact Numerator2CompletionError.norm_candidate_sub_truncated_raw hTpos hNpos hc1 hσ δ
  exact (norm_sub_le_norm_sub_add_norm_sub (secondNumerator chiStandard Z N c δ)
    (Numerator2TruncatedMain.value T N c δ) ((Numerator2Candidate.model N T c).value δ)).trans
      (add_le_add hfirst htail)

theorem uniform_candidate_estimates (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E1 E2 : ℝ, 0 < E1 ∧ 0 < E2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N : ℝ, T0 ≤ T → T ^ ε ≤ N → N ≤ T ^ (c / 4) → N ≤ T ^ (1 - c - ε) →
      ∀ Z : ZeroSample T, Z.IsComplete →
      (∀ δ : ℝ, |δ| ≤ 1 / Real.log T → ∀ σ : ℝ, 0 ≤ σ →
        ‖secondNumerator chiStandard Z N c δ - (Numerator2Candidate.model N T c).value δ‖ ≤
          E1 * Numerator2FirstErrorBound.scale T N c + E2 * Numerator2SecondErrorArithmetic.scale T N c +
            Numerator2CompletionError.rawBudget T N c σ) ∧
      a * T * (Real.log T) ^ 2 * resonatorGain N ≤ ((Numerator2Candidate.model N T c).first 0).im ∧
      (∀ ξ : ℝ, |ξ| ≤ 1 / Real.log T →
        ‖(Numerator2Candidate.model N T c).second ξ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N) := by
  obtain ⟨E1, E2, hE1, hE2, happ⟩ := uniform_actual_candidate_rankin hZ2 hGRH
  refine ⟨E1, E2, hE1, hE2, ?_⟩
  intro c hc hc1 ε hε
  obtain ⟨Ta, hTa, ha⟩ := happ c hc hc1
  obtain ⟨a, ha0, B, hB, Tm, hTm, hm⟩ :=
    Numerator2CandidateCurvature.uniform_model_bounds hε hc hc1
  refine ⟨a, ha0, B, hB, max Ta Tm, hTa.trans (le_max_left _ _), ?_⟩
  intro T N hT hN hNc hNr Z hZ
  have hTaT := (le_max_left Ta Tm).trans hT
  have hTmT := (le_max_right Ta Tm).trans hT
  have hN1 : 1 ≤ N := (Real.one_le_rpow (by linarith : 1 ≤ T) hε.le).trans hN
  obtain ⟨hslope, hcurv⟩ := hm T N hTmT hN hNr
  exact ⟨fun δ hδ σ hσ => ha T N δ hTaT hN1 hNc hδ Z hZ σ hσ, hslope, hcurv⟩

end HardyNearZeros.Numerator2CandidateApproximation
end
end

/-! ## HardyNearZeros.Numerator2RankinBudget -/
section



/-! Collapse the actual finite completion budget to one explicit Euler
product, with an absolute constant. No asymptotic error estimate is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2RankinBudget
open Numerator2RankinEuler Numerator2MomentProducts Numerator2PairCompletion
open Numerator2Candidate Numerator2RankinWeights

def scale (T N σ : ℝ) : ℝ := 8 * T * Real.log T * N ^ (-σ) * globalProduct N σ

theorem harmonic_upperCutoff {T c : ℝ} (hT : 4 ≤ T) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {e : ℕ} (he : 0 < e) :
    (∑ k ∈ positiveIntegersUpTo (upperCutoff T c e), 1 / (k : ℝ)) ≤ 2 * Real.log T := by
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hK0 : 0 ≤ Numerator1Expansion.upperCutoff T (1 - c) := Real.rpow_nonneg (by positivity) _
  have hsub : positiveIntegersUpTo (upperCutoff T c e) ⊆
      positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)) := by
    apply Finset.Icc_subset_Icc le_rfl
    exact Nat.floor_mono (div_le_self hK0 he1)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk hn => by positivity)).trans
    (Numerator1Ranges.harmonic_cutoff_le hT
      (Numerator1Ranges.cutoff_one_le hT (by linarith))
      (Numerator1Ranges.cutoff_le_T hT (by linarith) (by linarith)))

theorem prefactor_sum_le {T c : ℝ} (hT : 4 ≤ T) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {e : ℕ} (he : 0 < e) :
    (∑ k ∈ positiveIntegersUpTo (upperCutoff T c e), 2 * upperEndpoint T k) ≤ 4 * T * Real.log T := by
  have heq : (∑ k ∈ positiveIntegersUpTo (upperCutoff T c e), 2 * upperEndpoint T k) =
      (2 * T / Real.pi) * ∑ k ∈ positiveIntegersUpTo (upperCutoff T c e), 1 / (k : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    unfold upperEndpoint
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq]
  have hT0 : 0 ≤ T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  calc
    _ ≤ (2 * T / Real.pi) * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left (harmonic_upperCutoff hT hc hc1 he) (by positivity)
    _ ≤ (2 * T) * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith [Real.pi_gt_three])) (by positivity)
    _ = _ := by ring

theorem cutoff_weight_le {N σ : ℝ} (hN : 0 ≤ N) (hσ : 0 ≤ σ) {d e : ℕ} (he : 0 < e) :
    (N / (d : ℝ)) ^ (-σ) + (N / (d * e : ℕ)) ^ (-σ) ≤
      2 * N ^ (-σ) * (d : ℝ) ^ σ * (e : ℝ) ^ σ := by
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hew := Real.one_le_rpow he1 hσ
  have hfirst : (N / (d : ℝ)) ^ (-σ) = N ^ (-σ) * (d : ℝ) ^ σ := by
    rw [Real.div_rpow hN (Nat.cast_nonneg d), Real.rpow_neg (Nat.cast_nonneg d)]
    simp only [div_eq_mul_inv, inv_inv]
  have hsecond : (N / (d * e : ℕ)) ^ (-σ) = N ^ (-σ) * (d : ℝ) ^ σ * (e : ℝ) ^ σ := by
    rw [Real.div_rpow hN (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
    simp only [div_eq_mul_inv, inv_inv, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg e)]
    ring
  rw [hfirst, hsecond]
  have h0 : 0 ≤ N ^ (-σ) * (d : ℝ) ^ σ := mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  nlinarith [mul_le_mul_of_nonneg_left hew h0]

theorem rawBudget_le_scale {T N c σ : ℝ} (hT : 4 ≤ T) (hN : 0 ≤ N)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hσ : 0 ≤ σ) :
    Numerator2CompletionError.rawBudget T N c σ ≤ scale T N σ := by
  have hT0 : 0 ≤ T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hpoint (d e : ℕ) (he : 0 < e) :
      (∑ k ∈ positiveIntegersUpTo (upperCutoff T c e),
        (2 * upperEndpoint T k) * rankinError N (d * e) k (N / (d : ℝ)) (N / (d * e : ℕ)) σ) ≤
        (8 * T * Real.log T * N ^ (-σ)) * ((d : ℝ) ^ σ * (e : ℝ) ^ σ * majorant N (d * e) σ) := by
    let V := ((N / (d : ℝ)) ^ (-σ) + (N / (d * e : ℕ)) ^ (-σ)) * majorant N (d * e) σ
    have hV : 0 ≤ V := mul_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
      (majorant_nonneg N (d * e) σ)
    calc
      _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c e), (2 * upperEndpoint T k) * V := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (rankinError_le_majorant N (d * e) k (by positivity) (by positivity) hσ)
          (by unfold upperEndpoint; positivity)
      _ = (∑ k ∈ positiveIntegersUpTo (upperCutoff T c e), 2 * upperEndpoint T k) * V := (Finset.sum_mul ..).symm
      _ ≤ (4 * T * Real.log T) * V := mul_le_mul_of_nonneg_right (prefactor_sum_le hT hc hc1 he) hV
      _ ≤ (4 * T * Real.log T) *
          ((2 * N ^ (-σ) * (d : ℝ) ^ σ * (e : ℝ) ^ σ) * majorant N (d * e) σ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (cutoff_weight_le hN hσ he) (majorant_nonneg N (d * e) σ)
      _ = _ := by ring
  have houter : Numerator2CompletionError.rawBudget T N c σ ≤
      (8 * T * Real.log T * N ^ (-σ)) * outerMoment N σ := by
    unfold Numerator2CompletionError.rawBudget outerMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    calc
      _ ≤ (resonatorCoeff N d) ^ 2 * ∑ e ∈ Numerator1PositiveSlice.coprimeIndices N d,
          (resonatorCoeff N e / Real.sqrt (e : ℝ)) *
            ((8 * T * Real.log T * N ^ (-σ)) * ((d : ℝ) ^ σ * (e : ℝ) ^ σ * majorant N (d * e) σ)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_left (hpoint d e (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1; omega))
          (div_nonneg (resonatorCoeff_nonneg N e) (Real.sqrt_nonneg _))
      _ = _ := by
        simp only [squareTwist, ArithmeticFunction.coe_mk, plusTwist, HardySupport.normTwist_apply, positive_norm, plusWeight]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        ring
  exact houter.trans (mul_le_mul_of_nonneg_left (outerMoment_le_product N σ) (by positivity))

end HardyNearZeros.Numerator2RankinBudget
end
end

/-! ## HardyNearZeros.Numerator2RankinExponent -/
section



/-! Explicit exponential comparison of P2's completion Euler product with
the actual mass P(N). Decay of this prime-sum exponent is not assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2RankinExponent
open Numerator2RankinEuler Numerator2EulerFactors Numerator2PrimeWeights

def exponent (N σ : ℝ) : ℝ := -σ * Real.log N +
  ∑ p ∈ resonatorPrimes N,
    ((primeCoeff N p) ^ 2 * ((p : ℝ) ^ σ - 1) + (2 * plus N p + minus N p) * (p : ℝ) ^ σ)

theorem product_ratio_le_exp {N σ : ℝ} (hN : 0 < N) (hσ : 0 ≤ σ) :
    N ^ (-σ) * globalProduct N σ / eulerMass N ≤ Real.exp (exponent N σ) := by
  let b := fun p : ℕ => (primeCoeff N p) ^ 2 * ((p : ℝ) ^ σ - 1) +
    (2 * plus N p + minus N p) * (p : ℝ) ^ σ
  have hb (p : ℕ) (hp : p ∈ resonatorPrimes N) : 0 ≤ b p := by
    have hpr := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have hw := Real.one_le_rpow hp1 hσ
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw))
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (plus_nonneg N p)) (minus_nonneg N hpr))
        (Real.rpow_nonneg (Nat.cast_nonneg p) _))
  have hh := HardySupport.gain_product_ratio_le_exp (resonatorPrimes N)
    (fun p => (primeCoeff N p) ^ 2) b (fun p hp => sq_nonneg _) hb
  have he : (∏ p ∈ resonatorPrimes N, (1 + (primeCoeff N p) ^ 2 + b p)) = globalProduct N σ := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [b]
    ring
  rw [he] at hh
  change globalProduct N σ / eulerMass N ≤ Real.exp (∑ p ∈ resonatorPrimes N, b p) at hh
  calc
    _ = N ^ (-σ) * (globalProduct N σ / eulerMass N) := by ring
    _ ≤ N ^ (-σ) * Real.exp (∑ p ∈ resonatorPrimes N, b p) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hN.le _)
    _ = Real.exp (exponent N σ) := by
      rw [Real.rpow_def_of_pos hN, ← Real.exp_add]
      congr 1
      dsimp [exponent, b]
      ring

theorem scale_le_exp {T N σ : ℝ} (hT : 1 ≤ T) (hN : 0 < N) (hσ : 0 ≤ σ) :
    Numerator2RankinBudget.scale T N σ ≤
      8 * T * Real.log T * eulerMass N * Real.exp (exponent N σ) := by
  have hprod := (div_le_iff₀ (eulerMass_pos N)).mp (product_ratio_le_exp hN hσ)
  have hh := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 8 * T * Real.log T by have := Real.log_nonneg hT; positivity)
  convert hh using 1 <;> dsimp only [Numerator2RankinBudget.scale] <;> ring

theorem rawBudget_le_exp {T N c σ : ℝ} (hT : 4 ≤ T) (hN : 0 < N)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hσ : 0 ≤ σ) :
    Numerator2CompletionError.rawBudget T N c σ ≤
      8 * T * Real.log T * eulerMass N * Real.exp (exponent N σ) :=
  (Numerator2RankinBudget.rawBudget_le_scale hT hN.le hc hc1 hσ).trans
    (scale_le_exp (by linarith) hN hσ)

end HardyNearZeros.Numerator2RankinExponent
end
end
