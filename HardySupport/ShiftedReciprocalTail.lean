import Mathlib

/-! A summable shifted reciprocal tail with a logarithmic bound.
Finite harmonic differences give the bound without subtracting divergent series. -/
noncomputable section
namespace HardySupport.ShiftedReciprocalTail

def weight (Y : ℝ) (K j : ℕ) : ℝ :=
  Y / (((K + 1 + j : ℕ) : ℝ) * (((K + 1 + j : ℕ) : ℝ) - Y))

theorem harmonic_difference (K M : ℕ) :
    (∑ j ∈ Finset.range M, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + K + 1))) ≤ (harmonic K : ℝ) := by
  let f : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hsplit : (∑ j ∈ Finset.range (K + M), f j) =
      (∑ j ∈ Finset.range K, f j) + ∑ j ∈ Finset.range M, f (K + j) := by
    exact Finset.sum_range_add f K M
  have hmono : (∑ j ∈ Finset.range M, f j) ≤ ∑ j ∈ Finset.range (K + M), f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => by dsimp [f]; positivity)
  have hH : (∑ j ∈ Finset.range K, f j) = (harmonic K : ℝ) := by
    simp [harmonic, f, one_div]
  have hshift : (∑ j ∈ Finset.range M, 1 / ((j : ℝ) + K + 1)) =
      ∑ j ∈ Finset.range M, f (K + j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, Nat.cast_add]
    congr 1
    ring
  rw [Finset.sum_sub_distrib, hshift]
  change (∑ j ∈ Finset.range M, f j) - (∑ j ∈ Finset.range M, f (K + j)) ≤ _
  linarith

theorem weight_nonneg {Y : ℝ} (hY : 0 ≤ Y) {K : ℕ} (hYK : Y ≤ K) (j : ℕ) :
    0 ≤ weight Y K j := by
  have hk : (K : ℝ) < ((K + 1 + j : ℕ) : ℝ) := by
    push_cast
    linarith [show (0 : ℝ) ≤ j by positivity]
  exact div_nonneg hY (mul_nonneg (by positivity) (by linarith))

theorem weight_comparison {Y : ℝ} {K : ℕ} (hYK : Y ≤ K) (j : ℕ) :
    weight Y K j ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + K + 1) := by
  let m : ℝ := K + 1 + j
  have hm0 : 0 < m := by dsimp [m]; positivity
  have hmk : 0 < m - K := by dsimp [m]; linarith [show (0 : ℝ) ≤ j by positivity]
  have hmy : 0 < m - Y := by linarith
  have he : Y / (m * (m - Y)) = 1 / (m - Y) - 1 / m := by
    field_simp [hm0.ne', hmy.ne'] <;> ring
  have hh := sub_le_sub_right (one_div_le_one_div_of_le hmk (by linarith : m - K ≤ m - Y)) (1 / m)
  have hmK : m - K = (j : ℝ) + 1 := by dsimp [m]; ring
  dsimp only [weight]
  push_cast
  change Y / (m * (m - Y)) ≤ _
  rw [he]
  convert hh using 1 <;> dsimp only [m] <;> congr 1 <;> ring

theorem prefix_bound {Y : ℝ} {K : ℕ} (hYK : Y ≤ K) (M : ℕ) :
    (∑ j ∈ Finset.range M, weight Y K j) ≤ (harmonic K : ℝ) :=
  (Finset.sum_le_sum (fun j _ => weight_comparison hYK j)).trans (harmonic_difference K M)

theorem summable_weight {Y : ℝ} (hY : 0 ≤ Y) {K : ℕ} (hYK : Y ≤ K) :
    Summable (weight Y K) := summable_of_sum_range_le (weight_nonneg hY hYK) (prefix_bound hYK)

theorem tsum_bound {Y : ℝ} (hY : 0 ≤ Y) {K : ℕ} (hYK : Y ≤ K) :
    (∑' j : ℕ, weight Y K j) ≤ (harmonic K : ℝ) :=
  Real.tsum_le_of_sum_range_le (weight_nonneg hY hYK) (prefix_bound hYK)

end HardySupport.ShiftedReciprocalTail
