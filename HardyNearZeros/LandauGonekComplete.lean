import HardyNearZeros.LandauSampleRectangle
import HardyNearZeros.LandauSampleRectangle
import HardyNearZeros.LandauSampleRectangle

/-! The complete uniform Landau--Gonek formula. Every contour edge,
actual zero multiplicity, bounded height and endpoint restoration is proved.
No classical-input module or RH assumption is imported. -/
noncomputable section
namespace HardyNearZeros.LandauGonekComplete
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open LandauCoefficientMass LandauHorizontalIntegral LandauErrorComparison

theorem large_height : ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 5 ≤ T → 1 < x →
    ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      ‖LandauFixedBottom.correctedSum Z x‖ ≤ C * totalError T x := by
  obtain ⟨A, hA, B, hB, hlow, hbottom, hlowSum⟩ :=
    LandauBottomIntegral.exists_fixed_bottom_paper_bound
  obtain ⟨L, hL, hleft⟩ := LandauLeftIntegral.exists_paper_bound hA
  obtain ⟨H, hH, htop⟩ := LandauHorizontalAllBases.exists_paper_error_bound
  obtain ⟨R, hR, hright⟩ := LandauSampleRectangle.exists_sample_error_bound
  obtain ⟨E, hE, hendpoint⟩ := LandauEndpointCorrection.exists_paper_error_correction
  let a : ℝ := E + 3 * B + R + 2 * L + H
  let b : ℝ := 256
  let c : ℝ := 4 * L
  refine ⟨a + b + c, by dsimp [a, b, c]; positivity, ?_⟩
  intro T x hT hx Z hZ
  obtain ⟨U, hU, hhigh, htopU⟩ := htop T hT
  have hU4 : 4 ≤ U := by linarith [hU.1]
  have hU1 : 1 < U := by linarith
  have hT1 : 1 < T := by linarith
  have hUT : U ≤ 2 * T := by linarith [hU.2]
  have hAU : A ≤ U := by linarith [hA.2]
  have hnear : |U - T| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hU.1], by linarith [hU.2]⟩
  let W := canonicalComplexZeroSample 0 U
  let V := canonicalComplexZeroSample A U
  have hW : W.IsComplete := canonicalComplexZeroSample_complete 0 U
  have hV : V.IsComplete := canonicalComplexZeroSample_complete A U
  obtain ⟨hF, hS, hD⟩ := LandauErrorComparison.nonneg hT1 hx
  have hFU := first_error_near hT1 (by linarith : 0 < U) hx hUT
  have hDU := height_error_near hT1 hU1 hx hUT
  have htopp := (htopU x hx).2
  have hbot := (hbottom T x hT1 hx).2
  have hl := hleft U x hU4 hx
  have hl' : ‖LandauLeftIntegral.integral x A U‖ ≤
      2 * L * LandauEndpointCorrection.firstError T x + 4 * L * heightError T x := by
    have hh := hl.trans (mul_le_mul_of_nonneg_left (add_le_add hFU hDU) hL.le)
    exact hh.trans_eq (by unfold heightError; ring)
  have hsides := LandauSampleRectangle.otherSides_bound x (abscissa x) A U
  change ‖LandauRectangleBridge.otherSides x (-1) (abscissa x) A U‖ ≤
    ‖horizontal x (abscissa x) A‖ + ‖horizontal x (abscissa x) U‖ +
      ‖LandauLeftIntegral.integral x A U‖ at hsides
  have hs := hsides.trans (add_le_add (add_le_add hbot htopp) hl')
  have hr := hright A U x hA.1 hAU hx hlow hhigh V hV
  have hrF := mul_le_mul_of_nonneg_left (right_first_error hT1 hx) hR.le
  have hrD := mul_le_mul_of_nonneg_left (distance_error_near hx hA.1.le hUT)
    (by norm_num : (0 : ℝ) ≤ 128)
  have hrinside : R * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
      128 * Real.log x * min (U - A) (x / otherPrimePowerDistance x) ≤
      R * LandauEndpointCorrection.firstError T x + 256 * distanceError T x := by
    nlinarith
  have hp0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hp1 : 1 / (2 * Real.pi) ≤ 1 :=
    (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hrnormal := mul_le_mul_of_nonneg_left hrinside hp0
  have hrnormal' : (1 / (2 * Real.pi)) *
      (R * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
        128 * Real.log x * min (U - A) (x / otherPrimePowerDistance x)) ≤
      R * LandauEndpointCorrection.firstError T x + 256 * distanceError T x := by
    exact hrnormal.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp1 (add_nonneg (mul_nonneg hR.le hF) (by positivity)))
  have hr' := hr.trans (add_le_add hrnormal' hs)
  have hlow' := (hlowSum U x hU1 hx W hW V hV).trans
    (mul_le_mul_of_nonneg_left hFU hB.le)
  have hep := hendpoint T U x (by linarith) hnear hx Z hZ W hW
  have hWV := (norm_le_norm_sub_add (LandauFixedBottom.correctedSum W x)
    (LandauFixedBottom.correctedSum V x)).trans (add_le_add hlow' hr')
  have hZW := (norm_le_norm_sub_add (LandauFixedBottom.correctedSum Z x)
    (LandauFixedBottom.correctedSum W x)).trans (add_le_add hep hWV)
  have hgroup : ‖LandauFixedBottom.correctedSum Z x‖ ≤
      a * LandauEndpointCorrection.firstError T x + b * distanceError T x + c * heightError T x := by
    dsimp [a, b, c]
    nlinarith
  exact hgroup.trans (weighted_sum_le_total hF hS hD
    (by dsimp [a]; positivity) (by norm_num [b]) (by dsimp [c]; positivity))

theorem landau_gonek : LandauGonekObligation := by
  obtain ⟨B, hB, hsmall⟩ := LandauBoundedHeight.exists_bounded_height_bound 5 (by norm_num)
  obtain ⟨L, hL, hlarge⟩ := large_height
  refine ⟨B + L, by positivity, ?_⟩
  intro T x hT hx Z hZ
  obtain ⟨hF, hS, hD⟩ := LandauErrorComparison.nonneg hT hx
  have htot : 0 ≤ totalError T x := add_nonneg (add_nonneg hF hS) hD
  have hh : ‖LandauFixedBottom.correctedSum Z x‖ ≤ (B + L) * totalError T x := by
    by_cases hT5 : 5 ≤ T
    · exact (hlarge T x hT5 hx Z hZ).trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ B + L) htot)
    · have hs := hsmall T x hT (le_of_not_ge hT5) hx Z hZ
      have hFT : LandauEndpointCorrection.firstError T x ≤ totalError T x := by
        unfold totalError
        linarith
      exact hs.trans ((mul_le_mul_of_nonneg_left hFT hB.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + L) htot))
  simpa only [LandauFixedBottom.correctedSum, sub_zero, totalError,
    LandauEndpointCorrection.firstError, distanceError, heightError] using hh

end HardyNearZeros.LandauGonekComplete
