import HardyNearZeros.ZeroWindowSplit
import HardyNearZeros.ZetaRegularParts

/-! A fixed positive lower contour height costs only an absolute O(x) error.

This compares the actual complete zero sum on (0,T] with the one on (A,T].
No quantitative zero-counting estimate is required for the fixed low window.
-/
noncomputable section

namespace HardyNearZeros.LandauFixedBottom
open ZeroWindowSplit

def correctedSum {A B : ℝ} (Z : ComplexZeroSample A B) (x : ℝ) : ℂ :=
  (∑ j, (x : ℂ) ^ Z.zero j) + ((((B - A) / (2 * Real.pi)) * realVonMangoldt x : ℝ) : ℂ)

theorem correctedSum_sub_eq {A T x : ℝ} (hA : 0 ≤ A) (hAT : A ≤ T)
    (Z : ComplexZeroSample 0 T) (hZ : Z.IsComplete)
    (W : ComplexZeroSample A T) (hW : W.IsComplete) :
    correctedSum Z x - correctedSum W x =
      (∑ j, (x : ℂ) ^ (canonicalComplexZeroSample 0 A).zero j) +
        (((A / (2 * Real.pi)) * realVonMangoldt x : ℝ) : ℂ) := by
  have hh := sample_sum_split hA hAT Z hZ (canonicalComplexZeroSample 0 A)
    (canonicalComplexZeroSample_complete 0 A) W hW (fun z => (x : ℂ) ^ z)
  unfold correctedSum
  rw [hh]
  push_cast
  ring

theorem norm_low_correction {A T x : ℝ} (hA : 0 ≤ A) (hAT : A ≤ T) (hx : 1 < x)
    (Z : ComplexZeroSample 0 T) (hZ : Z.IsComplete)
    (W : ComplexZeroSample A T) (hW : W.IsComplete) :
    ‖correctedSum Z x - correctedSum W x‖ ≤
      (((canonicalComplexZeroSample 0 A).size : ℝ) + |A| / (2 * Real.pi)) * x := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hΛ := realVonMangoldt_nonneg x
  have hlog : Real.log x ≤ x := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    linarith
  have hΛx := (realVonMangoldt_le_log hx).trans hlog
  have hterm : ‖(((A / (2 * Real.pi)) * realVonMangoldt x : ℝ) : ℂ)‖ ≤
      |A| / (2 * Real.pi) * x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos hp, abs_of_nonneg hΛ]
    exact mul_le_mul_of_nonneg_left hΛx (by positivity)
  rw [correctedSum_sub_eq hA hAT Z hZ W hW]
  exact (norm_add_le _ _).trans (by
    have hh := add_le_add (norm_power_sum_le hx (canonicalComplexZeroSample 0 A)) hterm
    convert hh using 1 <;> ring)

/-- One lower height and one error constant work for every T>1 and x>1. -/
theorem exists_fixed_bottom : ∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    (∀ σ : ℝ, riemannZeta ((σ : ℂ) + (A : ℂ) * Complex.I) ≠ 0) ∧
    ∀ T x : ℝ, 1 < T → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      ∀ W : ComplexZeroSample A T, W.IsComplete →
      ‖correctedSum Z x - correctedSum W x‖ ≤ C * x := by
  obtain ⟨A, hA, hnonzero⟩ := ZetaGoodHeights.exists_horizontal_nonvanishing
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hA0 : 0 < A := by linarith [hA.1]
  have hA1 : A < 1 := by linarith [hA.2]
  let C := ((canonicalComplexZeroSample 0 A).size : ℝ) + |A| / (2 * Real.pi)
  have hC : 0 < C := by
    dsimp [C]
    have hh : 0 < |A| / (2 * Real.pi) := div_pos (abs_pos.2 hA0.ne') (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (canonicalComplexZeroSample 0 A).size]
  refine ⟨A, ⟨hA0, hA1⟩, C, hC, hnonzero, ?_⟩
  intro T x hT hx Z hZ W hW
  exact norm_low_correction hA0.le (by linarith) hx Z hZ W hW

end HardyNearZeros.LandauFixedBottom
