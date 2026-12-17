import HardyNearZeros.MangoldtMassExplicit
import HardyNearZeros.LandauRegularMass
import HardyNearZeros.LandauRegularSharp

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.LandauAllBasesRight -/
section





/-! The right-edge reduction for every x>1, including bases tending to one. -/
noncomputable section
namespace HardyNearZeros.LandauAllBasesRight
open LandauCoefficientMass LandauRightVertical LandauRightTail LandauRightErrorSplit
open LandauRightArithmetic LandauRectangleBridge
open HardySupport.RectangleBoundary (closedRect boundary)

def outerConstant : ℝ := 2 * mangoldtChebyshevConstant * Real.exp 1 / Real.log 2

theorem outerConstant_pos : 0 < outerConstant := by
  unfold outerConstant
  exact div_pos (mul_pos (mul_pos (by norm_num) mangoldtChebyshevConstant_pos) (Real.exp_pos _))
    (Real.log_pos (by norm_num))

theorem farNorm_bound {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B) :
    (∑' n, farNorm (abscissa x) x A B n) ≤ outerConstant * x * (1 + Real.log x) := by
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ (2 / Real.log 2) * x ^ abscissa x * mangoldtDirichletMass (abscissa x) :=
      tsum_farNorm_le (abscissa_gt_one hx) hx0 hAB
    _ = (2 / Real.log 2) * (Real.exp 1 * x) * mangoldtDirichletMass (abscissa x) := by
      rw [rpow_abscissa hx]
    _ ≤ (2 / Real.log 2) * (Real.exp 1 * x) * (mangoldtChebyshevConstant * (1 + Real.log x)) :=
      mul_le_mul_of_nonneg_left (MangoldtMassExplicit.mass_at_abscissa_le hx)
        (by have hl : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity)
    _ = _ := by unfold outerConstant; ring

theorem nearMass_bound {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B) :
    nearMass (abscissa x) x A B ≤ 8 * arithmeticNearMass x (B - A) := by
  unfold nearMass arithmeticNearMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hx0 : 0 < x := by linarith
  obtain ⟨hlo, hhi⟩ := (mem_nearIndices hx0 n).mp hn
  have hn0 : 0 < n := by exact_mod_cast (half_pos hx0).trans hlo
  by_cases hnx : (n : ℝ) = x
  · simp only [offNorm, if_pos hnx, norm_zero, mul_zero, le_refl]
  · simp only [offNorm, if_neg hnx]
    have hh := LandauAllBasesNear.norm_kernelTerm_weighted_le hx hAB hn0 hnx hlo.le hhi.le
    simpa only [mul_assoc] using hh

theorem offNorm_bound {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B) :
    (∑' n, offNorm (abscissa x) x A B n) ≤
      8 * arithmeticNearMass x (B - A) + outerConstant * x * (1 + Real.log x) := by
  rw [tsum_offNorm_eq_near_add_far (abscissa_gt_one hx) (by linarith)]
  exact add_le_add (nearMass_bound hx hAB) (farNorm_bound hx hAB)

theorem normalized_error_bound {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B) :
    ‖normalizedIntegral (abscissa x) x A B +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (8 * arithmeticNearMass x (B - A) + outerConstant * x * (1 + Real.log x)) :=
  (normalized_error_le (abscissa_gt_one hx) (by linarith : 0 < x)).trans
    (mul_le_mul_of_nonneg_left (offNorm_bound hx hAB) (by positivity))

theorem rectangle_error_bound {x a A B : ℝ} (hx : 1 < x) (ha : a ≤ abscissa x) (hAB : A ≤ B)
    (h1 : (1 : ℂ) ∉ closedRect a (abscissa x) A B)
    (hboundary : ∀ z ∈ boundary a (abscissa x) A B, riemannZeta z ≠ 0) :
    ‖zeroSum x a (abscissa x) A B h1 +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (8 * arithmeticNearMass x (B - A) + outerConstant * x * (1 + Real.log x)) +
        ‖otherSides x a (abscissa x) A B‖ := by
  exact (error_le_right_series_add_otherSides ha hAB (abscissa_gt_one hx) (by linarith : 0 < x) h1 hboundary).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (offNorm_bound hx hAB) (by positivity)) _)

end HardyNearZeros.LandauAllBasesRight
end
end

/-! ## HardyNearZeros.LandauDistanceError -/
section



/-! The excluded-prime-power minimum error separated from a regular finite sum. -/
noncomputable section
namespace HardyNearZeros.LandauDistanceError
open LandauCoefficientMass LandauRightVertical LandauRightErrorSplit LandauRightArithmetic
open LandauAllBasesRight LandauCentralTerm LandauRectangleBridge
open HardySupport.PrimePowerDistance
open HardySupport.RectangleBoundary (closedRect boundary)

theorem arithmeticNearMass_bound {x L : ℝ} (hx : 1 < x) (hL : 0 ≤ L) :
    arithmeticNearMass x L ≤ regularMass x L +
      16 * Real.log x * min L (x / Metric.infDist x (otherPrimePowers x)) := by
  rw [arithmeticNearMass_eq_close_add_regular]
  have hh := add_le_add_right (closeMass_bound hx hL) (regularMass x L)
  simpa only [add_comm] using hh

theorem offNorm_distance_bound {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B) :
    (∑' n, offNorm (abscissa x) x A B n) ≤
      outerConstant * x * (1 + Real.log x) +
        128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x)) +
        8 * regularMass x (B - A) := by
  have hh := add_le_add_right
    (mul_le_mul_of_nonneg_left (arithmeticNearMass_bound hx (sub_nonneg.mpr hAB)) (by norm_num : (0 : ℝ) ≤ 8))
    (outerConstant * x * (1 + Real.log x))
  exact (offNorm_bound hx hAB).trans (by convert hh using 1 <;> ring)

theorem normalized_error_distance_bound {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B) :
    ‖normalizedIntegral (abscissa x) x A B +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (outerConstant * x * (1 + Real.log x) +
          128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x)) +
          8 * regularMass x (B - A)) :=
  (normalized_error_le (abscissa_gt_one hx) (by linarith : 0 < x)).trans
    (mul_le_mul_of_nonneg_left (offNorm_distance_bound hx hAB) (by positivity))

theorem rectangle_error_distance_bound {x a A B : ℝ} (hx : 1 < x) (ha : a ≤ abscissa x) (hAB : A ≤ B)
    (h1 : (1 : ℂ) ∉ closedRect a (abscissa x) A B)
    (hboundary : ∀ z ∈ boundary a (abscissa x) A B, riemannZeta z ≠ 0) :
    ‖zeroSum x a (abscissa x) A B h1 +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (outerConstant * x * (1 + Real.log x) +
          128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x)) +
          8 * regularMass x (B - A)) + ‖otherSides x a (abscissa x) A B‖ :=
  (error_le_right_series_add_otherSides ha hAB (abscissa_gt_one hx) (by linarith : 0 < x) h1 hboundary).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (offNorm_distance_bound hx hAB) (by positivity)) _)

end HardyNearZeros.LandauDistanceError
end
end

/-! ## HardyNearZeros.LandauRightSharp -/
section



/-! Close the quantitative right-edge arithmetic estimate for every base x>1.

The other three contour sides are still present in the rectangle statement.
-/
noncomputable section

namespace HardyNearZeros.LandauRightSharp
open LandauCoefficientMass LandauRightVertical LandauRightErrorSplit
open LandauAllBasesRight LandauRectangleBridge
open HardySupport.PrimePowerDistance
open HardySupport.RectangleBoundary (closedRect boundary)

def outerAmplifier : ℝ := (1 + 1 / Real.log 2) / Real.log (Real.log 3)

theorem outerAmplifier_pos : 0 < outerAmplifier := by
  unfold outerAmplifier
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos (by positivity) LandauRegularSharp.log_log_three_pos

theorem outer_weight_le {x : ℝ} (hx : 1 < x) :
    1 + Real.log x ≤ outerAmplifier * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  have hx0 : 0 < x := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell := LandauRegularSharp.log_log_three_pos
  have hq := LandauRegularSharp.log_log_lower hx
  have hbase : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
  have h1 : 1 ≤ Real.log (2 * x) / Real.log 2 := (le_div_iff₀ hl2).2 (by simpa using hbase)
  have hlog : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hfirst : 1 + Real.log x ≤ (1 + 1 / Real.log 2) * Real.log (2 * x) := by
    calc
      _ ≤ Real.log (2 * x) / Real.log 2 + Real.log (2 * x) := add_le_add h1 hlog
      _ = _ := by ring
  have hfactor : 1 + 1 / Real.log 2 ≤ outerAmplifier * Real.log (Real.log (3 * x)) := by
    calc
      _ = outerAmplifier * Real.log (Real.log 3) := by
        unfold outerAmplifier
        rw [div_mul_cancel₀ _ hell.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hq outerAmplifier_pos.le
  have hh := mul_le_mul_of_nonneg_right hfactor (Real.log_nonneg (by linarith : 1 ≤ 2 * x))
  exact hfirst.trans (by convert hh using 1 <;> ring)

theorem exists_offNorm_bound : ∃ C : ℝ, 0 < C ∧ ∀ x A B : ℝ, 1 < x → A ≤ B →
    (∑' n, offNorm (abscissa x) x A B n) ≤
      C * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
        128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x)) := by
  obtain ⟨D, hD, hregular⟩ := LandauRegularSharp.exists_regularMass_bound
  let C := outerConstant * outerAmplifier + 8 * D
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos (mul_pos outerConstant_pos outerAmplifier_pos) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro x A B hx hAB
  have hx0 : 0 < x := by linarith
  have hout := mul_le_mul_of_nonneg_left (outer_weight_le hx)
    (mul_nonneg outerConstant_pos.le hx0.le)
  have hreg := mul_le_mul_of_nonneg_left (hregular x (B - A) hx) (by norm_num : (0 : ℝ) ≤ 8)
  have hh := add_le_add_right (add_le_add hout hreg)
    (128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x)))
  refine (LandauDistanceError.offNorm_distance_bound hx hAB).trans ?_
  convert hh using 1 <;> dsimp [C] <;> ring

theorem exists_normalized_error_bound : ∃ C : ℝ, 0 < C ∧ ∀ x A B : ℝ, 1 < x → A ≤ B →
    ‖normalizedIntegral (abscissa x) x A B +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (C * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
          128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x))) := by
  obtain ⟨C, hC, hbound⟩ := exists_offNorm_bound
  refine ⟨C, hC, ?_⟩
  intro x A B hx hAB
  exact (normalized_error_le (abscissa_gt_one hx) (by linarith : 0 < x)).trans
    (mul_le_mul_of_nonneg_left (hbound x A B hx hAB) (by positivity))

theorem exists_rectangle_error_bound : ∃ C : ℝ, 0 < C ∧ ∀ x a A B : ℝ,
    ∀ hx : 1 < x, a ≤ abscissa x → A ≤ B →
    ∀ h1 : (1 : ℂ) ∉ closedRect a (abscissa x) A B,
    (∀ z ∈ boundary a (abscissa x) A B, riemannZeta z ≠ 0) →
    ‖zeroSum x a (abscissa x) A B h1 +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (C * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
          128 * Real.log x * min (B - A) (x / Metric.infDist x (otherPrimePowers x))) +
            ‖otherSides x a (abscissa x) A B‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_offNorm_bound
  refine ⟨C, hC, ?_⟩
  intro x a A B hx ha hAB h1 hboundary
  exact (error_le_right_series_add_otherSides ha hAB (abscissa_gt_one hx)
    (by linarith : 0 < x) h1 hboundary).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hbound x A B hx hAB) (by positivity)) _)

end HardyNearZeros.LandauRightSharp
end
end
