import HardyNearZeros.Numerator1BelowIdentity

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator1DivisorKernel -/
section


/-! The manuscript's opposite-frequency divisor-to-prime sum. The divisor
involution and prime filter are the existing pinned Mathlib results. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1DivisorKernel

theorem divisor_sum (a : ℕ) (ha : Squarefree a) (F : ℕ → ℂ) :
    (∑ k ∈ a.divisors, F k * (ArithmeticFunction.vonMangoldt (a / k) : ℂ)) =
      ∑ p ∈ a.primeFactors, F (a / p) * (Real.log (p : ℝ) : ℂ) := by
  classical
  calc
    _ = ∑ p ∈ a.divisors, F (a / p) * (ArithmeticFunction.vonMangoldt p : ℂ) :=
      (Nat.sum_divisorsAntidiagonal (fun k p => F k * (ArithmeticFunction.vonMangoldt p : ℂ))).symm.trans
        (Nat.sum_divisorsAntidiagonal' (fun k p => F k * (ArithmeticFunction.vonMangoldt p : ℂ)))
    _ = _ := by
      rw [Nat.primeFactors_eq_to_filter_divisors_prime, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Numerator1Mangoldt.squarefree_mangoldt p (ha.squarefree_of_dvd (Nat.dvd_of_mem_divisors hp))]
      split_ifs <;> simp

theorem rational_sum {K : ℝ} {a : ℕ} (ha : Squarefree a) (ha0 : 0 < a)
    (haK : (a : ℝ) ≤ K) (F : ℕ → ℂ) :
    (∑ k ∈ positiveIntegersUpTo K, F k * (realVonMangoldt ((a : ℝ) / (k : ℝ)) : ℂ)) =
      ∑ p ∈ a.primeFactors, F (a / p) * (Real.log (p : ℝ) : ℂ) := by
  classical
  have hK0 : 0 ≤ K := (Nat.cast_nonneg a).trans haK
  have hfilter : (positiveIntegersUpTo K).filter (fun k => k ∣ a) = a.divisors := by
    ext k
    simp only [Finset.mem_filter, positiveIntegersUpTo, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hka⟩
      exact ⟨hka, ha0.ne'⟩
    · rintro ⟨hka, _⟩
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hka ha0
      have hkK : (k : ℝ) ≤ K :=
        (by exact_mod_cast (Nat.le_of_dvd ha0 hka) : (k : ℝ) ≤ a).trans haK
      exact ⟨⟨hk0, (Nat.le_floor_iff hK0).mpr hkK⟩, hka⟩
  have hatom (k : ℕ) (hk : k ∈ positiveIntegersUpTo K) :
      F k * (realVonMangoldt ((a : ℝ) / (k : ℝ)) : ℂ) =
        if k ∣ a then F k * (ArithmeticFunction.vonMangoldt (a / k) : ℂ) else 0 := by
    rw [Numerator1Mangoldt.rational_argument a k (by have := (Finset.mem_Icc.mp hk).1; omega)]
    split_ifs <;> simp
  calc
    _ = ∑ k ∈ positiveIntegersUpTo K,
        if k ∣ a then F k * (ArithmeticFunction.vonMangoldt (a / k) : ℂ) else 0 :=
      Finset.sum_congr rfl hatom
    _ = _ := by rw [← Finset.sum_filter, hfilter, divisor_sum a ha F]

end HardyNearZeros.Numerator1DivisorKernel
end
end

/-! ## HardyNearZeros.Numerator1PositiveCore -/
section


/-! Exact opposite-frequency atoms and the prime-divisor kernel for P1. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1PositiveCore
open Numerator1Expansion Numerator1Arithmetic ResonatorExpansion

def core (δ : ℝ) (m n k : ℕ) : ℂ :=
  -(Real.sqrt ((n : ℝ) / (m : ℝ)) : ℂ) * wave (ratio m n k) δ *
    (realVonMangoldt ((m : ℝ) / ((k * n : ℕ) : ℝ)) : ℂ)

def kernel (K δ : ℝ) (m n : ℕ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo K, core δ m n k

theorem weighted_multiples {N : ℝ} (hN : 0 ≤ N) {n : ℕ} (hn : 0 < n)
    (F : ℕ → ℂ) :
    (∑ m ∈ positiveIntegersUpTo N,
      if n ∣ m then ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * F m else 0) =
      (((resonatorCoeff N n) ^ 2 : ℝ) : ℂ) *
        ∑ d ∈ Numerator1PositiveSlice.coprimeIndices N n, (resonatorCoeff N d : ℂ) * F (n * d) := by
  classical
  rw [Numerator1Multiples.sum_multiples hN hn]
  simp only [Numerator1PositiveSlice.coprimeIndices, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := Numerator1Coefficient.product_common_factor_support N n d 1
  simp only [Nat.mul_one, Nat.coprime_one_right_iff, and_true, resonatorCoeff_one, mul_one] at hh
  rw [hh]
  have hiff : Nat.Coprime d n ↔ Nat.Coprime n d := Nat.coprime_comm
  simp only [hiff]
  split_ifs <;> simp_all <;> push_cast <;> ring

theorem kernel_vanish {K δ : ℝ} {m n : ℕ} (hn : 0 < n) (hnd : ¬n ∣ m) :
    kernel K δ m n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkn : ¬k * n ∣ m := fun h => hnd ((dvd_mul_left n k).trans h)
  simp only [core, Numerator1Mangoldt.rational_argument m (k * n) (by positivity), if_neg hkn,
    Complex.ofReal_zero, mul_zero]

theorem scaled_pairWeight (N : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    pairWeight N m n * (n : ℝ) = (resonatorCoeff N m * resonatorCoeff N n) *
      Real.sqrt ((n : ℝ) / (m : ℝ)) := by
  have hh := Numerator1NegativeCore.scaled_pairWeight N (m := n) (n := m) (k := 1) hn hm (by decide)
  unfold pairWeight at hh ⊢
  norm_num at hh
  rw [Real.sqrt_div (Nat.cast_nonneg n)]
  convert hh using 1 <;> ring

theorem atom_above {T N c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hbulk : N ≤ Numerator1Diagonal.bulkCutoff T c) (δ : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hmN : (m : ℝ) ≤ N) :
    (if k * n < m then Numerator1MainSplit.offAtom T N c δ m n k else 0) =
      (((T / (2 * Real.pi)) : ℝ) : ℂ) *
        ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * core δ m n k := by
  classical
  by_cases hlt : k * n < m
  · rw [if_pos hlt]
    have hkm : k ≤ m := by have hn1 : 1 ≤ n := hn; nlinarith
    have hkB : (k : ℝ) ≤ Numerator1Diagonal.bulkCutoff T c :=
      (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hkm).trans (hmN.trans hbulk)
    have hh := (cutoff_iff_height hT hc k).mp hkB
    have hoff : Numerator1MainSplit.offAtom T N c δ m n k =
        -((coefficient N m n k /
          Real.sqrt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ) * wave (ratio m n k) δ *
          ((T / (2 * Real.pi) * realVonMangoldt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ) := by
      unfold Numerator1MainSplit.offAtom
      rw [max_eq_left hh]
      push_cast
      ring
    rw [hoff, scaled_coefficient_above N hm hn hk hlt.le, scaled_pairWeight N hm hn,
      base_above hm hn hk hlt.le]
    unfold core
    push_cast
    ring
  · rw [if_neg hlt]
    have hx : (m : ℝ) / ((k * n : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_not_gt hlt)
    simp only [core, Numerator1NegativeCore.mangoldt_zero_of_le_one hx, Complex.ofReal_zero, mul_zero]

theorem kernel_multiple {K δ : ℝ} {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hs : Squarefree d) (hdK : (d : ℝ) ≤ K) :
    kernel K δ (n * d) n = ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * Numerator1Correction.kernel d δ := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he1 : (n : ℝ) / ((n * d : ℕ) : ℝ) = (d : ℝ)⁻¹ := by push_cast; field_simp
  have hatom (k : ℕ) (hk : k ∈ positiveIntegersUpTo K) :
      core δ (n * d) n k =
        -((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
          (wave ((d : ℝ) / (k : ℝ)) δ * (realVonMangoldt ((d : ℝ) / (k : ℝ)) : ℂ)) := by
    have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    have he2 : ratio (n * d) n k = (d : ℝ) / (k : ℝ) := by
      unfold ratio; push_cast; field_simp
    have he3 : ((n * d : ℕ) : ℝ) / ((k * n : ℕ) : ℝ) = (d : ℝ) / (k : ℝ) := by
      push_cast; field_simp
    simp only [core, he1, he2, he3, Real.sqrt_inv, one_div]
    push_cast
    ring
  unfold kernel
  rw [Finset.sum_congr rfl hatom, ← Finset.mul_sum, Numerator1DivisorKernel.rational_sum hs hd hdK]
  have hphase (p : ℕ) (hp : p ∈ d.primeFactors) :
      wave ((d : ℝ) / ((d / p : ℕ) : ℝ)) δ = Numerator1Correction.phase p δ := by
    have hpdiv := Nat.dvd_of_mem_primeFactors hp
    have hrel : (d : ℝ) = (p : ℝ) * ((d / p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hpdiv).symm
    have hq : ((d / p : ℕ) : ℝ) ≠ 0 := by intro h; rw [h, mul_zero] at hrel; exact hdR hrel
    have he : (d : ℝ) / ((d / p : ℕ) : ℝ) = (p : ℝ) := (div_eq_iff hq).mpr hrel
    rw [he]
    unfold wave Numerator1Correction.phase
    congr 1
    ring
  unfold Numerator1Correction.kernel
  rw [Finset.sum_congr rfl (fun (p : ℕ) hp => congrArg
    (fun z : ℂ => z * (Real.log (p : ℝ) : ℂ)) (hphase p hp))]
  simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

end HardyNearZeros.Numerator1PositiveCore
end
end

/-! ## HardyNearZeros.Numerator1AboveIdentity -/
section


/-! The exact m>kn correction in Proposition 1. Squarefree support turns
the divisor sum into the manuscript's prime-divisor expression. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1AboveIdentity
open Numerator1Expansion Numerator1PositiveCore

theorem above_eq_weighted_kernel {T N c : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N) (hc : 0 < c)
    (hbulk : N ≤ Numerator1Diagonal.bulkCutoff T c) (δ : ℝ) :
    Numerator1MainSplit.above T N c δ =
      ((T / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ n ∈ positiveIntegersUpTo N, ∑ m ∈ positiveIntegersUpTo N,
          ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel (upperCutoff T c) δ m n := by
  classical
  unfold Numerator1MainSplit.above
  calc
    _ = ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          ((T / (2 * Real.pi) : ℝ) : ℂ) *
            ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * core δ m n k := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      exact atom_above hT hc hbulk δ (m := m) (n := n) (k := k)
        (by have := (Finset.mem_Icc.mp hm).1; omega)
        (by have := (Finset.mem_Icc.mp hn).1; omega)
        (by have := (Finset.mem_Icc.mp hk).1; omega)
        ((Nat.le_floor_iff hN).mp (Finset.mem_Icc.mp hm).2)
    _ = ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ n ∈ positiveIntegersUpTo N,
        ∑ m ∈ positiveIntegersUpTo N,
          ((T / (2 * Real.pi) : ℝ) : ℂ) *
            ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * core δ m n k :=
      Finset.sum_congr rfl (fun k hk => Finset.sum_comm)
    _ = _ := by
      simp only [kernel, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]

theorem above_eq_candidate {T N c : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N) (hc : 0 < c)
    (hbulk : N ≤ Numerator1Diagonal.bulkCutoff T c) (δ : ℝ) :
    Numerator1MainSplit.above T N c δ = Numerator1Correction.value N T δ := by
  classical
  rw [above_eq_weighted_kernel hT hN hc hbulk]
  unfold Numerator1Correction.value Numerator1Correction.assemble
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hsum :
      (∑ m ∈ positiveIntegersUpTo N,
        ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel (upperCutoff T c) δ m n) =
      ∑ m ∈ positiveIntegersUpTo N, if n ∣ m then
        ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel (upperCutoff T c) δ m n else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hd : n ∣ m
    · rw [if_pos hd]
    · rw [if_neg hd, kernel_vanish hn0 hd, mul_zero]
  rw [hsum, weighted_multiples hN hn0]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hr : resonatorCoeff N d = 0
  · simp only [hr, Complex.ofReal_zero, zero_mul, Numerator1PositiveMainTerm.weight, zero_div]
  · have hb := Numerator1PositiveSlice.inner_bounds hN hn hd
    have hd0 : 0 < d := by exact_mod_cast hb.1
    have hdK : (d : ℝ) ≤ upperCutoff T c :=
      hb.2.trans (hbulk.trans (Numerator1Diagonal.bulk_le_upper hT hc.le))
    rw [kernel_multiple hn0 hd0 (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr) hdK]
    unfold Numerator1PositiveMainTerm.weight
    push_cast
    ring

end HardyNearZeros.Numerator1AboveIdentity
end
end
