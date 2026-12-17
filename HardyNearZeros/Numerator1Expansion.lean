import HardyNearZeros.ResonatorExpansion
import HardyNearZeros.ZeroSubwindows

/-! The exact finite expansion and moving-cutoff support in Proposition 1.
These identities hold for the actual first numerator, before asymptotic
estimation or any identification of a main-term candidate. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1Expansion
open ResonatorExpansion

def upperCutoff (T c : ℝ) : ℝ := (T / Real.pi) ^ c
def cutoffHeight (c : ℝ) (k : ℕ) : ℝ := 2 * Real.pi * (k : ℝ) ^ (1 / c)
def ratio (m n k : ℕ) : ℝ := (m : ℝ) / ((k : ℝ) * (n : ℝ))
def coefficient (N : ℝ) (m n k : ℕ) : ℝ :=
  resonatorCoeff N m * resonatorCoeff N n / Real.sqrt (k : ℝ)

def cutoffSum {T : ℝ} (Z : ZeroSample T) (c : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ j, if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c then wave x (Z.ordinate j) else 0

theorem positive_indices_filter {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    (positiveIntegersUpTo Y).filter (fun k : ℕ => (k : ℝ) ≤ X) = positiveIntegersUpTo X := by
  classical
  ext k
  simp only [positiveIntegersUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk, _⟩, hkX⟩
    exact ⟨hk, (Nat.le_floor_iff hX).mpr hkX⟩
  · rintro ⟨hk, hkX⟩
    exact ⟨⟨hk, hkX.trans (Nat.floor_mono hXY)⟩, (Nat.le_floor_iff hX).mp hkX⟩

theorem cutoff_le_upper {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (Z : ZeroSample T) (j : Fin Z.size) :
    (Z.ordinate j / (2 * Real.pi)) ^ c ≤ upperCutoff T c := by
  have hu : 0 ≤ Z.ordinate j := by linarith [Z.lower j]
  have hp : 0 < 2 * Real.pi := by positivity
  have he : 2 * T / (2 * Real.pi) = T / Real.pi := by field_simp
  have hh := Real.rpow_le_rpow (div_nonneg hu hp.le)
    (div_le_div_of_nonneg_right (Z.upper j) hp.le) hc
  simpa only [he, upperCutoff] using hh

theorem cutoff_iff_height {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (k : ℕ) :
    (k : ℝ) ≤ (u / (2 * Real.pi)) ^ c ↔ cutoffHeight c k ≤ u := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [← Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg k) (div_nonneg hu hp.le) hc]
  simpa only [cutoffHeight, one_div, mul_comm] using
    (le_div_iff₀ hp : (k : ℝ) ^ c⁻¹ ≤ u / (2 * Real.pi) ↔
      (k : ℝ) ^ c⁻¹ * (2 * Real.pi) ≤ u)

theorem cutoffSum_endpoint_split {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (Z : ZeroSample T) (k : ℕ) (x : ℝ) :
    cutoffSum Z c k x =
      ZeroSubwindows.intervalSum Z (max T (cutoffHeight c k)) (2 * T) (wave x) +
        ZeroSubwindows.pointSum Z (cutoffHeight c k) (wave x) := by
  classical
  unfold cutoffSum ZeroSubwindows.intervalSum ZeroSubwindows.pointSum
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [cutoff_iff_height (by linarith [Z.lower j] : 0 ≤ Z.ordinate j) hc, max_lt_iff]
  simp only [Z.lower j, Z.upper j, true_and, and_true]
  by_cases he : Z.ordinate j = cutoffHeight c k
  · simp [he]
  · by_cases hl : cutoffHeight c k < Z.ordinate j
    · simp [he, hl, hl.le]
    · have hn : ¬cutoffHeight c k ≤ Z.ordinate j := by
        intro hh
        exact he (le_antisymm (le_of_not_gt hl) hh)
      simp [he, hl, hn]

theorem firstNumerator_expansion {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (Z : ZeroSample T) (N δ : ℝ) : firstNumerator Z N c δ =
      ∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          (coefficient N m n k : ℂ) * wave (ratio m n k) δ * cutoffSum Z c k (ratio m n k) := by
  classical
  have hcommon (j : Fin Z.size) :
      firstDirichletPiece ((Z.ordinate j / (2 * Real.pi)) ^ c) (Z.ordinate j + δ) =
        ∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
          if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c then
            1 / (k : ℂ) ^ criticalPoint (Z.ordinate j + δ) else 0 := by
    rw [firstDirichletPiece, ← positive_indices_filter
      (Real.rpow_nonneg (div_nonneg (by linarith [Z.lower j]) (by positivity)) _)
      (cutoff_le_upper hT hc Z j)]
    exact Finset.sum_filter _ _
  have hexpand (j : Fin Z.size) (k : ℕ)
      (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) :
      ((‖resonator N (Z.ordinate j + δ)‖ ^ 2 : ℝ) : ℂ) *
        (if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c then
          1 / (k : ℂ) ^ criticalPoint (Z.ordinate j + δ) else 0) =
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          (coefficient N m n k : ℂ) * wave (ratio m n k) δ *
            (if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c then
              wave (ratio m n k) (Z.ordinate j) else 0) := by
    by_cases hcut : (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c
    · simp only [if_pos hcut, ← div_eq_mul_one_div]
      rw [resonator_dirichlet_term N (Z.ordinate j + δ)
        (by have := (Finset.mem_Icc.mp hk).1; omega)]
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      rw [wave_add]
      dsimp only [coefficient, ratio]
      ring
    · simp [hcut]
  unfold firstNumerator
  simp_rw [hcommon, Finset.mul_sum]
  change (∑ j, ∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
    ((‖resonator N (Z.ordinate j + δ)‖ ^ 2 : ℝ) : ℂ) * _) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [hexpand _ k hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [cutoffSum, Finset.mul_sum]

end HardyNearZeros.Numerator1Expansion
