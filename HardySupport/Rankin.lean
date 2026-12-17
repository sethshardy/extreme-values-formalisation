import HardySupport.ChebyshevLower
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.PrimePowerInterval -/
section


/-! Elementary prime-power sparsity on a multiplicative interval.

For each base at least two, [x/2, 2x] contains at most three powers.
This controls the small-prime-base terms when applying a sieve to Mangoldt sums.
-/
noncomputable section

namespace HardySupport.PrimePowerInterval

theorem card_exponents_le_three {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x)
    (S : Finset ℕ) (hS : ∀ k ∈ S, x / 2 ≤ (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ 2 * x) :
    S.card ≤ 3 := by
  classical
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hm : m ∈ S := Finset.min'_mem S hs
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
      norm_num at hh
      exact hh
    have hsub : S ⊆ Finset.Icc m (m + 2) := by
      intro k hk
      refine Finset.mem_Icc.2 ⟨Finset.min'_le S k hk, ?_⟩
      by_contra hkm
      have hmk : m + 3 ≤ k := by omega
      have hpow : (p : ℝ) ^ (m + 3) ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hmk
      have hlow : 4 * x ≤ (p : ℝ) ^ k := by
        calc
          4 * x ≤ 8 * (p : ℝ) ^ m := by linarith [(hS m hm).1]
          _ ≤ (p : ℝ) ^ m * (p : ℝ) ^ 3 := by
            nlinarith [mul_le_mul_of_nonneg_left hp3 (pow_nonneg (by positivity : (0 : ℝ) ≤ p) m)]
          _ = (p : ℝ) ^ (m + 3) := (pow_add _ _ _).symm
          _ ≤ _ := hpow
      linarith [(hS k hk).2]
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hh
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem card_fixed_prime_base_le_three {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0 < x)
    (S : Finset ℕ) (hS : ∀ n ∈ S, IsPrimePow n ∧ n.minFac = p ∧
      x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) : S.card ≤ 3 := by
  classical
  have hpow : ∀ n ∈ S, p ^ n.factorization p = n := by
    intro n hn
    have hh := (hS n hn).1.minFac_pow_factorization_eq
    simpa only [(hS n hn).2.1] using hh
  have hinj : Set.InjOn (fun n : ℕ => n.factorization p) S := by
    intro n hn m hm hnm
    change n.factorization p = m.factorization p at hnm
    rw [← hpow n hn, ← hpow m hm, hnm]
  rw [← Finset.card_image_of_injOn hinj]
  apply card_exponents_le_three hp.two_le hx
  intro k hk
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
  have he : (p : ℝ) ^ n.factorization p = (n : ℝ) := by
    exact_mod_cast hpow n hn
  rw [he]
  exact (hS n hn).2.2

/-- All small-base prime powers have total Mangoldt weight at most 3 theta(z). -/
theorem small_base_weight_le {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (S : Finset ℕ) (hS : ∀ n ∈ S, x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) :
    ∑ n ∈ S with IsPrimePow n ∧ (n.minFac : ℝ) ≤ z,
      ArithmeticFunction.vonMangoldt n ≤ 3 * Chebyshev.theta z := by
  classical
  let A := S.filter (fun n => IsPrimePow n ∧ (n.minFac : ℝ) ≤ z)
  let P := (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime
  have hA : ∀ n ∈ A, IsPrimePow n ∧ (n.minFac : ℝ) ≤ z :=
    fun n hn => (Finset.mem_filter.1 hn).2
  have hmap : ∀ n ∈ A, n.minFac ∈ P := by
    intro n hn
    have hp := Nat.minFac_prime (hA n hn).1.ne_one
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2
      ⟨hp.pos, (Nat.le_floor_iff hz).2 (hA n hn).2⟩, hp⟩
  have hcard : ∀ p ∈ P, (A.filter (fun n => n.minFac = p)).card ≤ 3 := by
    intro p hp
    apply card_fixed_prime_base_le_three (Finset.mem_filter.1 hp).2 hx
    intro n hn
    obtain ⟨hnA, hnp⟩ := Finset.mem_filter.1 hn
    exact ⟨(hA n hnA).1, hnp, hS n (Finset.mem_filter.1 hnA).1⟩
  change ∑ n ∈ A, ArithmeticFunction.vonMangoldt n ≤ _
  calc
    _ = ∑ n ∈ A, Real.log (n.minFac : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos (hA n hn).1]
    _ = ∑ p ∈ P, ∑ n ∈ A with n.minFac = p, Real.log (p : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to' hmap (fun p : ℕ => Real.log (p : ℝ))).symm
    _ = ∑ p ∈ P, ((A.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, 3 * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard p hp)
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.1 hp).2.one_le)
    _ = 3 * Chebyshev.theta z := by rw [← Finset.mul_sum]; rfl

end HardySupport.PrimePowerInterval
end
end

/-! ## HardySupport.Rankin -/
section


/-!
# Finite Rankin truncation, with explicit errors

These finite inequalities do not postulate prime-sum estimates or asymptotic inputs.
-/

noncomputable section
namespace HardySupport

/-- The scalar inequality underlying Rankin's trick. -/
theorem rankin_pointwise {w x X sigma : Real}
    (hw : 0 <= w) (hX : 0 < X) (hx : X <= x) (hsigma : 0 <= sigma) :
    w <= X ^ (-sigma) * (w * x ^ sigma) := by
  have hp : 0 < X ^ sigma := Real.rpow_pos_of_pos hX sigma
  have hpow : X ^ sigma <= x ^ sigma := Real.rpow_le_rpow hX.le hx hsigma
  rw [Real.rpow_neg hX.le]
  calc
    w = (X ^ sigma)⁻¹ * (w * X ^ sigma) := by field_simp [ne_of_gt hp]
    _ <= (X ^ sigma)⁻¹ * (w * x ^ sigma) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hw)
        (inv_nonneg.mpr hp.le)

/-- Finite tail bound. Indices need not be prime or squarefree. -/
theorem finite_rankin_tail (s : Finset Nat) (w : Nat -> Real)
    (hw : ∀ n ∈ s, 0 <= w n) {X sigma : Real}
    (hX : 0 < X) (hsigma : 0 <= sigma) :
    (s.filter (fun n : Nat => X < (n : Real))).sum w <=
      X ^ (-sigma) * s.sum (fun n => w n * (n : Real) ^ sigma) := by
  classical
  calc
    (s.filter (fun n : Nat => X < (n : Real))).sum w <=
        (s.filter (fun n : Nat => X < (n : Real))).sum
          (fun n => X ^ (-sigma) * (w n * (n : Real) ^ sigma)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact rankin_pointwise (hw n (Finset.mem_filter.mp hn).1)
        hX (Finset.mem_filter.mp hn).2.le hsigma
    _ = X ^ (-sigma) * (s.filter (fun n : Nat => X < (n : Real))).sum
          (fun n => w n * (n : Real) ^ sigma) := by rw [Finset.mul_sum]
    _ <= X ^ (-sigma) * s.sum (fun n => w n * (n : Real) ^ sigma) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX.le _)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn _
      exact mul_nonneg (hw n hn) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Exact decomposition, so the truncation error is not just an unnamed O-term. -/
theorem finite_cutoff_split (s : Finset Nat) (w : Nat -> Real) (X : Real) :
    (s.filter (fun n : Nat => (n : Real) <= X)).sum w +
      (s.filter (fun n : Nat => X < (n : Real))).sum w = s.sum w := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (n : Real) <= X
  · simp [hn, not_lt.mpr hn]
  · simp [hn, lt_of_not_ge hn]

theorem finite_rankin_truncation (s : Finset Nat) (w : Nat -> Real)
    (hw : ∀ n ∈ s, 0 <= w n) {X sigma : Real}
    (hX : 0 < X) (hsigma : 0 <= sigma) :
    0 <= s.sum w - (s.filter (fun n : Nat => (n : Real) <= X)).sum w ∧
    s.sum w - (s.filter (fun n : Nat => (n : Real) <= X)).sum w <=
      X ^ (-sigma) * s.sum (fun n => w n * (n : Real) ^ sigma) := by
  have hsplit := finite_cutoff_split s w X
  have htail := finite_rankin_tail s w hw hX hsigma
  have hnonneg : 0 <= (s.filter (fun n : Nat => X < (n : Real))).sum w := by
    apply Finset.sum_nonneg
    intro n hn
    exact hw n (Finset.mem_filter.mp hn).1
  constructor <;> linarith

/-- Replace a cutoff sum with a divisor sum, proving the zero extension rather
than assuming equality of the two sums. -/
theorem cutoff_eq_filtered_divisors (w : Nat -> Real) {P : Nat} (hP : P ≠ 0)
    (hsupport : ∀ n, w n ≠ 0 -> n ∣ P) {X : Real} (hX : 0 <= X) :
    (Finset.Icc 1 (Nat.floor X)).sum w =
      (P.divisors.filter (fun n : Nat => (n : Real) <= X)).sum w := by
  classical
  symm
  apply Finset.sum_subset
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hd, hnx⟩
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor hnx⟩
  · intro n hn hnot
    by_contra hnz
    apply hnot
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hsupport n hnz, hP⟩,
        (Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hn).2⟩

end HardySupport
end
end
