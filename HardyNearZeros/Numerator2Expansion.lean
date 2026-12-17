import HardyNearZeros.Numerator1Expansion

/-! Exact expansion of the actual second numerator. The moving-cutoff zero
sum retains its equality-endpoint contribution explicitly. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2Expansion
open ResonatorExpansion

def ratio (m n k : ℕ) : ℝ := ((k : ℝ) * (m : ℝ)) / (n : ℝ)

def cutoffSum (χ : ℂ → ℂ) {T : ℝ} (Z : ZeroSample T) (c δ : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ j, if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ (1 - c) then
    χ (criticalPoint (Z.ordinate j + δ)) * wave x (Z.ordinate j) else 0

theorem inverse_second_power {k : ℕ} (hk : 0 < k) (t : ℝ) :
    1 / (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      ((1 / Real.sqrt (k : ℝ) : ℝ) : ℂ) * wave k t := by
  simpa only [criticalPoint, Complex.ofReal_neg, neg_mul, sub_eq_add_neg, neg_neg] using
    inverse_critical_power hk (-t)

theorem resonator_second_term (N t : ℝ) {k : ℕ} (hk : 0 < k) :
    ((‖resonator N t‖ ^ 2 : ℝ) : ℂ) / (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        ((Numerator1Expansion.coefficient N m n k : ℝ) : ℂ) * wave (ratio m n k) t := by
  rw [div_eq_mul_one_div, resonator_norm_sq_expansion, inverse_second_power hk t]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [ratio, wave_div (mul_pos hk0 hm0) hn0, wave_mul hk0 hm0]
  unfold Numerator1Expansion.coefficient
  push_cast
  ring

theorem secondNumerator_expansion (χ : ℂ → ℂ) {T c : ℝ} (hT : 0 ≤ T) (hc1 : c ≤ 1)
    (Z : ZeroSample T) (N δ : ℝ) :
    secondNumerator χ Z N c δ =
      ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          (Numerator1Expansion.coefficient N m n k : ℂ) * wave (ratio m n k) δ *
            cutoffSum χ Z c δ k (ratio m n k) := by
  classical
  have hcommon (j : Fin Z.size) :
      secondDirichletPiece ((Z.ordinate j / (2 * Real.pi)) ^ (1 - c)) (Z.ordinate j + δ) =
        ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
          if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ (1 - c) then
            1 / (k : ℂ) ^ ((1 / 2 : ℂ) - ((Z.ordinate j + δ : ℝ) : ℂ) * Complex.I) else 0 := by
    rw [secondDirichletPiece, ← Numerator1Expansion.positive_indices_filter
      (Real.rpow_nonneg (div_nonneg (by linarith [Z.lower j]) (by positivity)) _)
      (Numerator1Expansion.cutoff_le_upper hT (by linarith : 0 ≤ 1 - c) Z j)]
    exact Finset.sum_filter _ _
  have hexpand (j : Fin Z.size) (k : ℕ)
      (hk : k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c))) :
      ((‖resonator N (Z.ordinate j + δ)‖ ^ 2 : ℝ) : ℂ) * χ (criticalPoint (Z.ordinate j + δ)) *
        (if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ (1 - c) then
          1 / (k : ℂ) ^ ((1 / 2 : ℂ) - ((Z.ordinate j + δ : ℝ) : ℂ) * Complex.I) else 0) =
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          (Numerator1Expansion.coefficient N m n k : ℂ) * wave (ratio m n k) δ *
            (if (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ (1 - c) then
              χ (criticalPoint (Z.ordinate j + δ)) * wave (ratio m n k) (Z.ordinate j) else 0) := by
    by_cases hcut : (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ (1 - c)
    · simp only [if_pos hcut]
      have heq : ((‖resonator N (Z.ordinate j + δ)‖ ^ 2 : ℝ) : ℂ) *
          χ (criticalPoint (Z.ordinate j + δ)) *
          (1 / (k : ℂ) ^ ((1 / 2 : ℂ) - ((Z.ordinate j + δ : ℝ) : ℂ) * Complex.I)) =
          χ (criticalPoint (Z.ordinate j + δ)) *
            (((‖resonator N (Z.ordinate j + δ)‖ ^ 2 : ℝ) : ℂ) /
              (k : ℂ) ^ ((1 / 2 : ℂ) - ((Z.ordinate j + δ : ℝ) : ℂ) * Complex.I)) := by ring
      rw [heq, resonator_second_term N (Z.ordinate j + δ)
        (by have := (Finset.mem_Icc.mp hk).1; omega)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      rw [wave_add]
      ring
    · simp [hcut]
  unfold secondNumerator
  simp_rw [hcommon, Finset.mul_sum]
  change (∑ j, ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ((‖resonator N (Z.ordinate j + δ)‖ ^ 2 : ℝ) : ℂ) * _ * _) = _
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

theorem cutoffSum_endpoint_split (χ : ℂ → ℂ) {T c : ℝ} (hT : 0 ≤ T) (hc1 : c < 1)
    (Z : ZeroSample T) (δ : ℝ) (k : ℕ) (x : ℝ) :
    cutoffSum χ Z c δ k x =
      ZeroSubwindows.intervalSum Z (max T (Numerator1Expansion.cutoffHeight (1 - c) k)) (2 * T)
        (fun t => χ (criticalPoint (t + δ)) * wave x t) +
      ZeroSubwindows.pointSum Z (Numerator1Expansion.cutoffHeight (1 - c) k)
        (fun t => χ (criticalPoint (t + δ)) * wave x t) := by
  classical
  unfold cutoffSum ZeroSubwindows.intervalSum ZeroSubwindows.pointSum
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Numerator1Expansion.cutoff_iff_height (by linarith [Z.lower j] : 0 ≤ Z.ordinate j)
    (sub_pos.mpr hc1), max_lt_iff]
  simp only [Z.lower j, Z.upper j, true_and, and_true]
  by_cases he : Z.ordinate j = Numerator1Expansion.cutoffHeight (1 - c) k
  · simp [he]
  · by_cases hl : Numerator1Expansion.cutoffHeight (1 - c) k < Z.ordinate j
    · simp [he, hl, hl.le]
    · have hn : ¬Numerator1Expansion.cutoffHeight (1 - c) k ≤ Z.ordinate j := by
        intro hh
        exact he (le_antisymm (le_of_not_gt hl) hh)
      simp [he, hl, hn]

end HardyNearZeros.Numerator2Expansion
