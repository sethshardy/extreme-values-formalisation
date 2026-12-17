import HardyNearZeros.ZeroEndpointError
import HardyNearZeros.LandauFixedBottom
import HardyNearZeros.LandauRightSharp
import HardyNearZeros.LandauReflectedSeries
import HardyNearZeros.LandauRegularMass
import HardyNearZeros.ZetaRegularParts
import HardySupport.LandauLogIntegral

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.LandauEndpointCorrection -/
section




/-! The actual nearby-endpoint correction fits the first Landau--Gonek error.
This estimates changes in the zero sum and its diagonal main term, without
assuming an explicit formula or bounds for the remaining contour sides. -/
noncomputable section

namespace HardyNearZeros.LandauEndpointCorrection

def firstError (T x : ℝ) : ℝ :=
  x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))

theorem log_height_ge_one {T : ℝ} (hT : 4 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hl3 : 1 < Real.log 3 := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  exact hl3.le.trans (Real.log_le_log (by norm_num) (by linarith))

theorem height_weight_le {T x : ℝ} (hT : 4 ≤ T) (hx : 1 < x) :
    x * Real.log T ≤ (1 / Real.log (Real.log 3)) * firstError T x := by
  have hb := LandauRegularSharp.log_log_three_pos
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlT := log_height_ge_one hT
  have harg : T ≤ 2 * x * T := by nlinarith
  have hl := Real.log_le_log hT0 harg
  have hll := LandauRegularSharp.log_log_lower hx
  have hbase : 1 ≤ (1 / Real.log (Real.log 3)) * Real.log (Real.log (3 * x)) := by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hb).2 (by simpa using hll)
  have hfirst : x * Real.log T ≤ x * Real.log (2 * x * T) :=
    mul_le_mul_of_nonneg_left hl hx0.le
  have hh := mul_le_mul_of_nonneg_left hbase
    (mul_nonneg hx0.le ((by linarith : 0 ≤ Real.log T).trans hl))
  unfold firstError
  nlinarith

theorem diagonal_change_le {T U x : ℝ} (hUT : |U - T| ≤ 1 / 2) (hx : 1 < x) :
    ‖((((T / (2 * Real.pi) - U / (2 * Real.pi)) * realVonMangoldt x : ℝ) : ℂ))‖ ≤ x := by
  have hp : 1 ≤ 2 * Real.pi := by have hh := Real.pi_gt_three; linarith
  have hΛ := ZeroWindowSplit.realVonMangoldt_nonneg x
  have hΛx : realVonMangoldt x ≤ x := by
    have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    have hh := ZeroWindowSplit.realVonMangoldt_le_log hx
    linarith
  have hd : |T - U| / (2 * Real.pi) ≤ 1 := by
    apply (div_le_one (by linarith : 0 < 2 * Real.pi)).2
    rw [abs_sub_comm]
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_mul, abs_div,
    abs_of_pos (by linarith : 0 < 2 * Real.pi), abs_of_nonneg hΛ]
  exact (mul_le_mul_of_nonneg_right hd hΛ).trans (by simpa using hΛx)

theorem exists_corrected_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ T U x : ℝ,
    4 ≤ T → |U - T| ≤ 1 / 2 → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
        ∀ W : ComplexZeroSample 0 U, W.IsComplete →
          ‖LandauFixedBottom.correctedSum Z x - LandauFixedBottom.correctedSum W x‖ ≤
            C * x * Real.log T := by
  obtain ⟨C, hC, hdiff⟩ := ZeroEndpointError.exists_nearby_difference_bound
  refine ⟨C + 1, by linarith, ?_⟩
  intro T U x hT hUT hx Z hZ W hW
  have hz := hdiff T U x hT hUT hx Z hZ W hW
  have hd := diagonal_change_le hUT hx
  have he : LandauFixedBottom.correctedSum Z x - LandauFixedBottom.correctedSum W x =
      (ZeroEndpointError.powerSum Z x - ZeroEndpointError.powerSum W x) +
      ((((T / (2 * Real.pi) - U / (2 * Real.pi)) * realVonMangoldt x : ℝ) : ℂ)) := by
    unfold LandauFixedBottom.correctedSum ZeroEndpointError.powerSum
    push_cast
    ring
  rw [he]
  have hh := (norm_add_le _ _).trans (add_le_add hz hd)
  have hl := mul_le_mul_of_nonneg_left (log_height_ge_one hT) (by linarith : 0 ≤ x)
  nlinarith

theorem exists_paper_error_correction : ∃ C : ℝ, 0 < C ∧ ∀ T U x : ℝ,
    4 ≤ T → |U - T| ≤ 1 / 2 → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
        ∀ W : ComplexZeroSample 0 U, W.IsComplete →
          ‖LandauFixedBottom.correctedSum Z x - LandauFixedBottom.correctedSum W x‖ ≤
            C * firstError T x := by
  obtain ⟨C, hC, hdiff⟩ := exists_corrected_difference_bound
  refine ⟨C / Real.log (Real.log 3), div_pos hC LandauRegularSharp.log_log_three_pos, ?_⟩
  intro T U x hT hUT hx Z hZ W hW
  have hh := mul_le_mul_of_nonneg_left (height_weight_le hT hx) hC.le
  exact (hdiff T U x hT hUT hx Z hZ W hW).trans (by convert hh using 1 <;> ring)

end HardyNearZeros.LandauEndpointCorrection
end
end

/-! ## HardyNearZeros.LandauErrorComparison -/
section


/-! Elementary uniform comparisons needed when the Landau contour's
top height is moved by at most one half. -/
noncomputable section
namespace HardyNearZeros.LandauErrorComparison

def distanceError (T x : ℝ) : ℝ :=
  Real.log x * min T (x / otherPrimePowerDistance x)
def heightError (T x : ℝ) : ℝ :=
  Real.log (2 * T) * min T (1 / Real.log x)
def totalError (T x : ℝ) : ℝ :=
  LandauEndpointCorrection.firstError T x + distanceError T x + heightError T x

theorem nonneg {T x : ℝ} (hT : 1 < T) (hx : 1 < x) :
    0 ≤ LandauEndpointCorrection.firstError T x ∧
      0 ≤ distanceError T x ∧ 0 ≤ heightError T x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
  have hll : 0 ≤ Real.log (Real.log (3 * x)) :=
    LandauRegularSharp.log_log_three_pos.le.trans (LandauRegularSharp.log_log_lower hx)
  have hd : 0 ≤ otherPrimePowerDistance x := Metric.infDist_nonneg
  refine ⟨mul_nonneg (mul_nonneg hx0.le hl) hll, ?_, ?_⟩
  · exact mul_nonneg (Real.log_pos hx).le (le_min (by linarith) (div_nonneg hx0.le hd))
  · exact mul_nonneg (Real.log_nonneg (by linarith))
      (le_min (by linarith) (one_div_pos.mpr (Real.log_pos hx)).le)

theorem log_doubled_bound {u v : ℝ} (hu : 2 ≤ u) (hv : 0 < v) (hvu : v ≤ 2 * u) :
    Real.log v ≤ 2 * Real.log u := by
  have hu0 : 0 < u := by linarith
  have hh := Real.log_le_log hv hvu
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hu0.ne'] at hh
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu
  linarith

theorem min_doubled_bound {T U q : ℝ} (hq : 0 ≤ q) (hUT : U ≤ 2 * T) :
    min U q ≤ 2 * min T q := by
  by_cases h : T ≤ q
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hUT
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans (by linarith)

theorem first_error_near {T U x : ℝ} (hT : 1 < T) (hU : 0 < U) (hx : 1 < x)
    (hUT : U ≤ 2 * T) :
    LandauEndpointCorrection.firstError U x ≤ 2 * LandauEndpointCorrection.firstError T x := by
  have hx0 : 0 < x := by linarith
  have hu : 2 ≤ 2 * x * T := by nlinarith
  have hv : 0 < 2 * x * U := by positivity
  have hh := log_doubled_bound hu hv (by nlinarith [mul_le_mul_of_nonneg_left hUT (by positivity : 0 ≤ 2 * x)])
  have hll : 0 ≤ Real.log (Real.log (3 * x)) :=
    LandauRegularSharp.log_log_three_pos.le.trans (LandauRegularSharp.log_log_lower hx)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hx0.le) hll
  exact hm.trans_eq (by unfold LandauEndpointCorrection.firstError; ring)

theorem right_first_error {T x : ℝ} (hT : 1 < T) (hx : 1 < x) :
    x * Real.log (2 * x) * Real.log (Real.log (3 * x)) ≤ LandauEndpointCorrection.firstError T x := by
  have hx0 : 0 < x := by linarith
  have hh := Real.log_le_log (by positivity : 0 < 2 * x)
    (by nlinarith : 2 * x ≤ 2 * x * T)
  have hll : 0 ≤ Real.log (Real.log (3 * x)) :=
    LandauRegularSharp.log_log_three_pos.le.trans (LandauRegularSharp.log_log_lower hx)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hx0.le) hll

theorem distance_error_near {T U A x : ℝ} (hx : 1 < x) (hA : 0 ≤ A) (hUT : U ≤ 2 * T) :
    Real.log x * min (U - A) (x / otherPrimePowerDistance x) ≤ 2 * distanceError T x := by
  have hd : 0 ≤ otherPrimePowerDistance x := Metric.infDist_nonneg
  have hh := min_doubled_bound (div_nonneg (by linarith : 0 ≤ x) hd)
    (by linarith : U - A ≤ 2 * T)
  exact (mul_le_mul_of_nonneg_left hh (Real.log_pos hx).le).trans_eq (by unfold distanceError; ring)

theorem height_error_near {T U x : ℝ} (hT : 1 < T) (hU : 1 < U) (hx : 1 < x)
    (hUT : U ≤ 2 * T) : heightError U x ≤ 4 * heightError T x := by
  have hq : 0 ≤ 1 / Real.log x := (one_div_pos.mpr (Real.log_pos hx)).le
  have hl := log_doubled_bound (by linarith : 2 ≤ 2 * T)
    (by linarith : 0 < 2 * U) (by linarith : 2 * U ≤ 2 * (2 * T))
  have hm := min_doubled_bound hq hUT
  have hh := mul_le_mul hl hm (le_min (by linarith : 0 ≤ U) hq)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg (by linarith : 1 ≤ 2 * T)))
  exact hh.trans_eq (by unfold heightError; ring)

theorem weighted_sum_le_total {F S D a b c : ℝ}
    (hF : 0 ≤ F) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * F + b * S + c * D ≤ (a + b + c) * (F + S + D) := by
  nlinarith [mul_nonneg ha hS, mul_nonneg ha hD, mul_nonneg hb hF,
    mul_nonneg hb hD, mul_nonneg hc hF, mul_nonneg hc hS]

end HardyNearZeros.LandauErrorComparison
end
end

/-! ## HardyNearZeros.LandauHorizontalIntegral -/
section





/-! The actual horizontal integrals in the Landau contour, with a single
logarithm of the height. The bounded-strip theorem is uniform in the base;
the original right abscissa is included for x >= exp(1). -/
noncomputable section
namespace HardyNearZeros.LandauHorizontalIntegral
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open LandauHorizontalBounds

def horizontal (x b t : ℝ) : ℂ :=
  ∫ σ in (-1 : ℝ)..b, LandauRectangleBridge.integrand x (point σ t)

theorem integrand_continuous {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) :
    Continuous (fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) := by
  have hp : Continuous (fun σ : ℝ => point σ t) := by unfold point; fun_prop
  have hw := hp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hw.mul (logDerivative_continuous ht hne)

theorem horizontal_integrable {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) (b : ℝ) :
    IntervalIntegrable (fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) volume (-1) b :=
  (integrand_continuous hx ht hne).intervalIntegrable (-1) b

theorem horizontal_bound {x b t : ℝ} (hx : 1 < x) (ht : 0 < t)
    (hb : b ∈ Icc (-1 : ℝ) 2) (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) :
    ‖horizontal x b t‖ ≤ x ^ b * ∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ t)‖ := by
  have hx0 : 0 < x := by linarith
  have hi := horizontal_integrable hx0 ht hne b
  have hlog := logNorm_continuous ht hne
  have hm := intervalIntegral.integral_mono_on (μ := volume) hb.1 hi.norm
    ((hlog.intervalIntegrable (-1) b).const_mul (x ^ b)) (fun σ hσ => by
      have hp : x ^ σ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx.le hσ.2
      rw [LandauRectangleBridge.integrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hr : (point σ t).re = σ := by simp [point]
      rw [hr]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hm
  have hsub := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hb.1 hb.2
    (Filter.Eventually.of_forall (fun σ => norm_nonneg (logDeriv riemannZeta (point σ t))))
    (hlog.intervalIntegrable (-1) 2)
  exact (intervalIntegral.norm_integral_le_integral_norm
    (f := fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) (μ := volume) hb.1).trans
    (hm.trans (mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hx0.le _)))

theorem exists_horizontal_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) ∧
      ∀ x : ℝ, 1 < x → ∀ b ∈ Icc (-1 : ℝ) 2,
        IntervalIntegrable (fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) volume (-1) b ∧
        ‖horizontal x b t‖ ≤ C * x ^ b * Real.log T := by
  obtain ⟨C, hC, hheight⟩ := exists_integral_height
  refine ⟨C, hC, ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hbound⟩ := hheight T hT
  have ht0 : 0 < t := by linarith [ht.1]
  refine ⟨t, ht, hne, ?_⟩
  intro x hx b hb
  refine ⟨horizontal_integrable (by linarith : 0 < x) ht0 hne b, ?_⟩
  exact (horizontal_bound hx ht0 hb hne).trans
    ((mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (by linarith) b)).trans_eq (by ring))

theorem abscissa_le_two {x : ℝ} (hx : Real.exp 1 ≤ x) : LandauCoefficientMass.abscissa x ≤ 2 := by
  have hl : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at hh
  have hh := (div_le_one (by linarith : 0 < Real.log x)).mpr hl
  unfold LandauCoefficientMass.abscissa
  linarith

theorem exists_abscissa_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
        IntervalIntegrable (fun σ : ℝ =>
          LandauRectangleBridge.integrand x (point σ t)) volume (-1) (LandauCoefficientMass.abscissa x) ∧
        ‖horizontal x (LandauCoefficientMass.abscissa x) t‖ ≤ C * x * Real.log T := by
  obtain ⟨C, hC, hheight⟩ := exists_horizontal_bound
  refine ⟨C * Real.exp 1, mul_pos hC (Real.exp_pos 1), ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hbound⟩ := hheight T hT
  refine ⟨t, ht, hne, ?_⟩
  intro x hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hx
  have hb : LandauCoefficientMass.abscissa x ∈ Icc (-1 : ℝ) 2 :=
    ⟨by linarith [LandauCoefficientMass.abscissa_gt_one hx1], abscissa_le_two hx⟩
  obtain ⟨hi, hh⟩ := hbound x hx1 _ hb
  rw [LandauCoefficientMass.rpow_abscissa hx1] at hh
  exact ⟨hi, hh.trans_eq (by ring)⟩

theorem exists_paper_error_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
        IntervalIntegrable (fun σ : ℝ =>
          LandauRectangleBridge.integrand x (point σ t)) volume (-1) (LandauCoefficientMass.abscissa x) ∧
        ‖horizontal x (LandauCoefficientMass.abscissa x) t‖ ≤
          C * LandauEndpointCorrection.firstError T x := by
  obtain ⟨C, hC, hheight⟩ := exists_abscissa_bound
  refine ⟨C / Real.log (Real.log 3), div_pos hC LandauRegularSharp.log_log_three_pos, ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hbound⟩ := hheight T hT
  refine ⟨t, ht, hne, ?_⟩
  intro x hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hx
  obtain ⟨hi, hh⟩ := hbound x hx
  have hm := mul_le_mul_of_nonneg_left
    (LandauEndpointCorrection.height_weight_le (by linarith : 4 ≤ T) hx1) hC.le
  exact ⟨hi, hh.trans (by convert hm using 1 <;> ring)⟩

end HardyNearZeros.LandauHorizontalIntegral
end
end

/-! ## HardyNearZeros.LandauHorizontalAllBases -/
section



/-! The actual Landau horizontal integral at its original right abscissa
for every base x>1. The unbounded real-part tail is integrated using the
proved exponential decay, with no new height or zero hypothesis. -/
noncomputable section
namespace HardyNearZeros.LandauHorizontalAllBases
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open LandauHorizontalBounds LandauCoefficientMass
open LandauHorizontalIntegral ZetaRightDecay

def tail (x b t : ℝ) : ℂ :=
  ∫ σ in (2 : ℝ)..b, LandauRectangleBridge.integrand x (point σ t)

theorem tail_bound {x b t : ℝ} (hx : 1 < x) (ht : 0 < t) (hb : 2 ≤ b)
    (hbx : b ≤ abscissa x) (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) :
    IntervalIntegrable (fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) volume 2 b ∧
      ‖tail x b t‖ ≤ Real.exp 1 * x * tailConstant := by
  have hx0 : 0 < x := by linarith
  have hi : IntervalIntegrable (fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) volume 2 b :=
    (integrand_continuous hx0 ht hne).intervalIntegrable 2 b
  refine ⟨hi, ?_⟩
  have hm := intervalIntegral.integral_mono_on (μ := volume) hb hi.norm
    ((decay_continuous.intervalIntegrable 2 b).const_mul (Real.exp 1 * x * mangoldtDirichletMass 2))
    (fun σ hσ => by
      have hre : (point σ t).re = σ := by simp [point]
      have hw : ‖(x : ℂ) ^ point σ t‖ ≤ Real.exp 1 * x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, ← rpow_abscissa hx]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (hσ.2.trans hbx)
      have hl := (logDerivative_bound (s := point σ t) (by simpa only [hre] using hσ.1)).2
      rw [hre] at hl
      rw [LandauRectangleBridge.integrand, norm_mul]
      have hh := mul_le_mul hw hl (norm_nonneg _) (by positivity : 0 ≤ Real.exp 1 * x)
      convert hh using 1
      ring)
  rw [intervalIntegral.integral_const_mul] at hm
  have hc : 0 ≤ Real.exp 1 * x * mangoldtDirichletMass 2 :=
    mul_nonneg (by positivity) mass_two_nonneg
  have hh := (intervalIntegral.norm_integral_le_integral_norm
    (f := fun σ : ℝ => LandauRectangleBridge.integrand x (point σ t)) (μ := volume) hb).trans hm
  exact hh.trans ((mul_le_mul_of_nonneg_left (decay_integral_bound b) hc).trans_eq (by unfold tailConstant; ring))

theorem full_bound {x t : ℝ} (hx : 1 < x) (ht : 0 < t)
    (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) :
    ‖horizontal x (abscissa x) t‖ ≤ Real.exp 1 * x *
      ((∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ t)‖) + tailConstant) := by
  have hx0 : 0 < x := by linarith
  have hb1 := abscissa_gt_one hx
  have hL : 0 ≤ ∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ t)‖ :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  by_cases hb : abscissa x ≤ 2
  · have hh := horizontal_bound hx ht ⟨by linarith, hb⟩ hne
    rw [rpow_abscissa hx] at hh
    have hm := mul_nonneg (show 0 ≤ Real.exp 1 * x by positivity) tailConstant_nonneg
    nlinarith
  · have hb2 : 2 ≤ abscissa x := (lt_of_not_ge hb).le
    have hi := horizontal_integrable hx0 ht hne 2
    obtain ⟨hit, htail⟩ := tail_bound hx ht hb2 le_rfl hne
    have he := intervalIntegral.integral_add_adjacent_intervals hi hit
    have he' : horizontal x (abscissa x) t = horizontal x 2 t + tail x (abscissa x) t := he.symm
    rw [he']
    have hh := horizontal_bound hx ht (by constructor <;> norm_num : (2 : ℝ) ∈ Icc (-1 : ℝ) 2) hne
    have hp : x ^ (2 : ℝ) ≤ Real.exp 1 * x := by
      rw [← rpow_abscissa hx]
      exact Real.rpow_le_rpow_of_exponent_le hx.le hb2
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hp hL)
    exact (norm_add_le _ _).trans ((add_le_add hh' htail).trans_eq (by ring))

theorem exists_all_bases_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) ∧ ∀ x : ℝ, 1 < x →
        IntervalIntegrable (fun σ : ℝ =>
          LandauRectangleBridge.integrand x (point σ t)) volume (-1) (abscissa x) ∧
        ‖horizontal x (abscissa x) t‖ ≤ C * x * Real.log T := by
  obtain ⟨C, hC, hheight⟩ := exists_integral_height
  refine ⟨Real.exp 1 * (C + tailConstant), mul_pos (Real.exp_pos 1) (by linarith [tailConstant_nonneg]), ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hbound⟩ := hheight T hT
  have ht0 : 0 < t := by linarith [ht.1]
  refine ⟨t, ht, hne, ?_⟩
  intro x hx
  refine ⟨horizontal_integrable (by linarith : 0 < x) ht0 hne _, ?_⟩
  have hh := (full_bound hx ht0 hne).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hbound tailConstant) (by positivity : 0 ≤ Real.exp 1 * x))
  have htail := mul_le_mul_of_nonneg_left
    (LandauEndpointCorrection.log_height_ge_one (by linarith : 4 ≤ T)) tailConstant_nonneg
  have hm := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ Real.exp 1 * x)
  nlinarith

theorem exists_paper_error_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) ∧ ∀ x : ℝ, 1 < x →
        IntervalIntegrable (fun σ : ℝ =>
          LandauRectangleBridge.integrand x (point σ t)) volume (-1) (abscissa x) ∧
        ‖horizontal x (abscissa x) t‖ ≤ C * LandauEndpointCorrection.firstError T x := by
  obtain ⟨C, hC, hheight⟩ := exists_all_bases_bound
  refine ⟨C / Real.log (Real.log 3), div_pos hC LandauRegularSharp.log_log_three_pos, ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hbound⟩ := hheight T hT
  refine ⟨t, ht, hne, ?_⟩
  intro x hx
  obtain ⟨hi, hh⟩ := hbound x hx
  have hm := mul_le_mul_of_nonneg_left
    (LandauEndpointCorrection.height_weight_le (by linarith : 4 ≤ T) hx) hC.le
  exact ⟨hi, hh.trans (by convert hm using 1 <;> ring)⟩

end HardyNearZeros.LandauHorizontalAllBases
end
end

/-! ## HardyNearZeros.LandauBottomIntegral -/
section



/-! A fixed lower horizontal side, chosen before every base and height.
Compactness controls its bounded strip and the convergent Mangoldt tail
controls all remaining real parts. The same height retains the existing
complete-sample low-window correction. -/
noncomputable section
namespace HardyNearZeros.LandauBottomIntegral
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open LandauHorizontalBounds LandauHorizontalIntegral LandauCoefficientMass
open ZetaRightDecay

theorem exists_fixed_bottom_bound : ∃ A ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    (∀ σ : ℝ, riemannZeta (point σ A) ≠ 0) ∧
    (∀ x : ℝ, 1 < x →
      IntervalIntegrable (fun σ : ℝ =>
        LandauRectangleBridge.integrand x (point σ A)) volume (-1) (abscissa x) ∧
      ‖horizontal x (abscissa x) A‖ ≤ C * x) ∧
    ∀ T x : ℝ, 1 < T → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      ∀ W : ComplexZeroSample A T, W.IsComplete →
        ‖LandauFixedBottom.correctedSum Z x - LandauFixedBottom.correctedSum W x‖ ≤ C * x := by
  obtain ⟨A, hA, ZC, hZC, hne, hlow⟩ := LandauFixedBottom.exists_fixed_bottom
  have hcont := logDerivative_continuous hA.1 hne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 2) hcont.continuousOn
  let B : ℝ := 3 * (|M| + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : (∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ A)‖) ≤ B := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 2)
      (hcont.norm.intervalIntegrable (-1) 2) (intervalIntegrable_const (c := |M| + 1))
      (fun σ hσ => (hM σ hσ).trans (by linarith [le_abs_self M]))
    rw [intervalIntegral.integral_const] at hm
    norm_num only [sub_neg_eq_add, show (2 : ℝ) + 1 = 3 by norm_num, smul_eq_mul] at hm
    exact hm
  let CB : ℝ := Real.exp 1 * (B + tailConstant)
  have hCB : 0 < CB := mul_pos (Real.exp_pos 1) (by linarith [tailConstant_nonneg])
  let C : ℝ := max CB ZC
  have hBC : CB ≤ C := le_max_left _ _
  have hZC' : ZC ≤ C := le_max_right _ _
  refine ⟨A, hA, C, hCB.trans_le hBC, hne, ?_, ?_⟩
  · intro x hx
    refine ⟨horizontal_integrable (by linarith : 0 < x) hA.1 hne _, ?_⟩
    have hh := (LandauHorizontalAllBases.full_bound hx hA.1 hne).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hL tailConstant) (by positivity : 0 ≤ Real.exp 1 * x))
    have hbot : ‖horizontal x (abscissa x) A‖ ≤ CB * x :=
      hh.trans_eq (by dsimp [CB]; ring)
    exact hbot.trans (mul_le_mul_of_nonneg_right hBC (by linarith : 0 ≤ x))
  · intro T x hT hx Z hZ W hW
    exact (hlow T x hT hx Z hZ W hW).trans (mul_le_mul_of_nonneg_right hZC' (by linarith : 0 ≤ x))

theorem firstError_lower {T x : ℝ} (hT : 1 < T) (hx : 1 < x) :
    x ≤ (1 / (Real.log 2 * Real.log (Real.log 3))) * LandauEndpointCorrection.firstError T x := by
  have hx0 : 0 < x := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell := LandauRegularSharp.log_log_three_pos
  have hl : Real.log 2 ≤ Real.log (2 * x * T) := Real.log_le_log (by norm_num)
    (by nlinarith [mul_le_mul_of_nonneg_left hT.le hx0.le])
  have hll := LandauRegularSharp.log_log_lower hx
  have hp := mul_le_mul hl hll hell.le (hl2.le.trans hl)
  have hm := mul_le_mul_of_nonneg_left hp hx0.le
  unfold LandauEndpointCorrection.firstError
  have hd : 0 < Real.log 2 * Real.log (Real.log 3) := mul_pos hl2 hell
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hd).mpr
  convert hm using 1
  ring

theorem exists_fixed_bottom_paper_bound : ∃ A ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    (∀ σ : ℝ, riemannZeta (point σ A) ≠ 0) ∧
    (∀ T x : ℝ, 1 < T → 1 < x →
      IntervalIntegrable (fun σ : ℝ =>
        LandauRectangleBridge.integrand x (point σ A)) volume (-1) (abscissa x) ∧
      ‖horizontal x (abscissa x) A‖ ≤ C * LandauEndpointCorrection.firstError T x) ∧
    ∀ T x : ℝ, 1 < T → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      ∀ W : ComplexZeroSample A T, W.IsComplete →
        ‖LandauFixedBottom.correctedSum Z x - LandauFixedBottom.correctedSum W x‖ ≤
          C * LandauEndpointCorrection.firstError T x := by
  obtain ⟨A, hA, C, hC, hne, hbound, hlow⟩ := exists_fixed_bottom_bound
  have hd : 0 < Real.log 2 * Real.log (Real.log 3) :=
    mul_pos (Real.log_pos (by norm_num)) LandauRegularSharp.log_log_three_pos
  refine ⟨A, hA, C / (Real.log 2 * Real.log (Real.log 3)), div_pos hC hd, hne, ?_, ?_⟩
  · intro T x hT hx
    obtain ⟨hi, hh⟩ := hbound x hx
    have hm := mul_le_mul_of_nonneg_left (firstError_lower hT hx) hC.le
    exact ⟨hi, hh.trans (by convert hm using 1; ring)⟩
  · intro T x hT hx Z hZ W hW
    have hm := mul_le_mul_of_nonneg_left (firstError_lower hT hx) hC.le
    exact (hlow T x hT hx Z hZ W hW).trans (by convert hm using 1; ring)

end HardyNearZeros.LandauBottomIntegral
end
end

/-! ## HardyNearZeros.LandauBoundedHeight -/
section


/-! The bounded-height part of C06, uniformly for every base x>1.
An actual finite zero sample and its multiplicities control every
complete sample in a shorter window. No global zero count is needed. -/
noncomputable section
namespace HardyNearZeros.LandauBoundedHeight
open ZeroSampleSums ZeroWindowSplit

theorem sample_size_le {T M : ℝ} (hTM : T ≤ M)
    (Z : ComplexZeroSample 0 T) (hZ : Z.IsComplete) :
    Z.size ≤ (canonicalComplexZeroSample 0 M).size := by
  rw [complex_size Z hZ, complex_size (canonicalComplexZeroSample 0 M)
    (canonicalComplexZeroSample_complete 0 M)]
  apply Finset.sum_le_sum_of_subset
  intro ρ hρ
  obtain ⟨hr, hr1, hlo, hhi, hz⟩ := (mem_complexZeros 0 T ρ).mp hρ
  exact (mem_complexZeros 0 M ρ).mpr ⟨hr, hr1, hlo, hhi.trans hTM, hz⟩

theorem exists_bounded_height_bound (M : ℝ) (hM : 1 < M) : ∃ C : ℝ, 0 < C ∧
    ∀ T x : ℝ, 1 < T → T ≤ M → 1 < x →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
        ‖LandauFixedBottom.correctedSum Z x‖ ≤ C * LandauEndpointCorrection.firstError T x := by
  let B : ℝ := ((canonicalComplexZeroSample 0 M).size : ℝ) + M / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hB : 0 < B := by
    have hh : 0 < M / (2 * Real.pi) := div_pos (by linarith) hp
    dsimp [B]
    linarith [Nat.cast_nonneg (α := ℝ) (canonicalComplexZeroSample 0 M).size]
  have hd : 0 < Real.log 2 * Real.log (Real.log 3) :=
    mul_pos (Real.log_pos (by norm_num)) LandauRegularSharp.log_log_three_pos
  refine ⟨B / (Real.log 2 * Real.log (Real.log 3)), div_pos hB hd, ?_⟩
  intro T x hT hTM hx Z hZ
  have hx0 : 0 < x := by linarith
  have hs : (Z.size : ℝ) ≤ (canonicalComplexZeroSample 0 M).size := by
    exact_mod_cast sample_size_le hTM Z hZ
  have hz := (norm_power_sum_le hx Z).trans (mul_le_mul_of_nonneg_right hs hx0.le)
  have hΛ := realVonMangoldt_nonneg x
  have hΛx : realVonMangoldt x ≤ x := by
    have hh := Real.log_le_sub_one_of_pos hx0
    linarith [realVonMangoldt_le_log hx]
  have hmain : ‖((T / (2 * Real.pi) * realVonMangoldt x : ℝ) : ℂ)‖ ≤ M / (2 * Real.pi) * x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (div_nonneg (by linarith : 0 ≤ T) hp.le) hΛ)]
    exact mul_le_mul (div_le_div_of_nonneg_right hTM hp.le) hΛx hΛ (div_nonneg (by linarith) hp.le)
  have hraw : ‖LandauFixedBottom.correctedSum Z x‖ ≤ B * x := by
    unfold LandauFixedBottom.correctedSum
    simp only [sub_zero]
    exact (norm_add_le _ _).trans ((add_le_add hz hmain).trans_eq (by dsimp [B]; ring))
  have hm := mul_le_mul_of_nonneg_left (LandauBottomIntegral.firstError_lower hT hx) hB.le
  exact hraw.trans (by convert hm using 1; ring)

end HardyNearZeros.LandauBoundedHeight
end
end

/-! ## HardyNearZeros.LandauLeftIntegral -/
section




/-! The actual left vertical side of the Landau rectangle. The lower
endpoint is fixed before the height and base. -/
noncomputable section
namespace HardyNearZeros.LandauLeftIntegral
open Set MeasureTheory DirichletInterchange
open HardySupport.HorizontalPoleIntegral
open HardySupport.OscillatoryIntegral

def integrand (x t : ℝ) : ℂ := LandauRectangleBridge.integrand x (point (-1) t)
def integral (x A B : ℝ) : ℂ := ∫ t in A..B, integrand x t
def error (x t : ℝ) : ℂ := integrand x t -
  LandauReflectedSeries.power x t * negativeZetaLogDerivative (LandauLeftCorrection.reflected t) +
  LandauReflectedSeries.power x t * (HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ)

theorem point_eq (t : ℝ) : point (-1) t = verticalPoint (-1) t := by
  dsimp [point, verticalPoint]
  ring

theorem reflection_point (t : ℝ) : 1 - point (-1) t = LandauLeftCorrection.reflected t := by
  dsimp [point, LandauLeftCorrection.reflected]
  push_cast
  ring

theorem nonvanishing {t : ℝ} (ht : 0 < t) : riemannZeta (point (-1) t) ≠ 0 := by
  have hh := ZetaReflectionBound.reflected_nonzero (s := LandauLeftCorrection.reflected t)
    (by simpa [LandauLeftCorrection.reflected] using neg_ne_zero.mpr ht.ne')
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num [LandauLeftCorrection.reflected]))
  have he : 1 - LandauLeftCorrection.reflected t = point (-1) t := by
    rw [← reflection_point]
    ring
  rwa [he] at hh

theorem logDerivative_continuousOn {A B : ℝ} (hA : 0 < A) :
    ContinuousOn (fun t => logDeriv riemannZeta (point (-1) t)) (Icc A B) := by
  intro t ht
  have ht0 : 0 < t := hA.trans_le ht.1
  have hs1 : point (-1) t ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [point] at hh
  have hL : AnalyticAt ℂ riemannZeta (point (-1) t) := by
    apply DifferentiableOn.analyticAt (s := {s : ℂ | s ≠ 1})
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_ne.mem_nhds hs1
  have hh : AnalyticAt ℂ (logDeriv riemannZeta) (point (-1) t) :=
    hL.deriv.div hL (nonvanishing ht0)
  exact (hh.continuousAt.comp (f := fun u : ℝ => point (-1) u)
    (by dsimp [point]; fun_prop)).continuousWithinAt

theorem integrable {x A B : ℝ} (hx : 0 < x) (hA : 0 < A) (hAB : A ≤ B) :
    IntervalIntegrable (integrand x) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  have hc : Continuous (fun t : ℝ => point (-1) t) := by dsimp [point]; fun_prop
  have hp : Continuous (fun t : ℝ => (x : ℂ) ^ point (-1) t) :=
    hc.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  change ContinuousOn (fun t => (x : ℂ) ^ point (-1) t *
    logDeriv riemannZeta (point (-1) t)) (Icc A B)
  exact hp.continuousOn.mul (logDerivative_continuousOn hA)

theorem power_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    LandauReflectedSeries.power x t = (x : ℂ) ^ (-1 : ℂ) * wave (fun u => Real.log x * u) t := by
  rw [LandauReflectedSeries.power, LandauRightVertical.power_vertical hx]
  norm_num only [Complex.ofReal_neg, Complex.ofReal_one]
  congr 1
  unfold wave
  congr 1
  push_cast
  ring

theorem norm_power {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖LandauReflectedSeries.power x t‖ = 1 / x := by
  rw [power_eq hx, norm_mul, norm_wave, mul_one, LandauReflectedSeries.norm_power_constant hx]

theorem error_eq {x t : ℝ} (ht : 0 < t) : error x t =
    LandauReflectedSeries.power x t * (ZetaReflectionBound.correction (LandauLeftCorrection.reflected t) +
      (Real.log (t / (2 * Real.pi)) : ℂ)) := by
  have hh := ZetaReflectionBound.reflection_eq
    (s := point (-1) t) (by simpa [point] using ht.ne') (nonvanishing ht)
  rw [reflection_point] at hh
  have hl : Real.log (t / (2 * Real.pi)) =
      HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t :=
    Real.log_div ht.ne' (by positivity)
  have he : integrand x t = LandauReflectedSeries.power x t *
      (negativeZetaLogDerivative (LandauLeftCorrection.reflected t) +
        ZetaReflectionBound.correction (LandauLeftCorrection.reflected t)) := by
    change (x : ℂ) ^ point (-1) t * logDeriv riemannZeta (point (-1) t) = _
    rw [hh, point_eq]
    simp only [LandauReflectedSeries.power, negativeZetaLogDerivative, logDeriv, Pi.div_apply, neg_div]
  unfold error
  rw [he, hl]
  ring

theorem error_bound {x t : ℝ} (hx : 1 < x) (ht : 4 ≤ t) :
    ‖error x t‖ ≤ (5 / x) * (1 / t) := by
  rw [error_eq (by linarith : 0 < t), norm_mul, norm_power (by linarith : 0 < x)]
  exact (mul_le_mul_of_nonneg_left (LandauLeftCorrection.correction_error ht)
    (by positivity)).trans_eq (by ring)

theorem logarithm_integral {x T : ℝ} (hx : 1 < x) (hT : 4 ≤ T) :
    IntervalIntegrable (fun t => LandauReflectedSeries.power x t *
      (HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ)) volume 4 T ∧
    ‖∫ t in (4 : ℝ)..T, LandauReflectedSeries.power x t *
      (HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ)‖ ≤
      HardySupport.LandauLogIntegral.constant (2 * Real.pi) * Real.log T *
        min T (1 / Real.log x) / x := by
  have he : (fun t => LandauReflectedSeries.power x t *
      (HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ)) =
      (fun t => (x : ℂ) ^ (-1 : ℂ) *
        ((HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ) *
          wave (fun u => Real.log x * u) t)) := by
    funext t
    rw [power_eq (by linarith : 0 < x)]
    ring
  rw [he]
  refine ⟨(HardySupport.LandauLogIntegral.integrable (Real.log x) (2 * Real.pi) hT).const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, norm_mul, LandauReflectedSeries.norm_power_constant (by linarith : 0 < x)]
  have hh := mul_le_mul_of_nonneg_left
    (HardySupport.LandauLogIntegral.bound (Real.log_pos hx) hT (2 * Real.pi))
    (show 0 ≤ 1 / x by positivity)
  exact hh.trans_eq (by ring)

theorem bulk_bound {x T : ℝ} (hx : 1 < x) (hT : 4 ≤ T) :
    ‖integral x 4 T‖ ≤ 2 * mangoldtDirichletMass 2 / (x * Real.log 2) +
      HardySupport.LandauLogIntegral.constant (2 * Real.pi) * Real.log T *
        min T (1 / Real.log x) / x + 5 * Real.log T / x := by
  have hi := integrable (x := x) (by linarith : 0 < x) (by norm_num : (0 : ℝ) < 4) hT
  have hr : IntervalIntegrable (fun t => LandauReflectedSeries.power x t *
      negativeZetaLogDerivative (LandauLeftCorrection.reflected t)) volume 4 T := by
    have hh := intervalIntegrable_mul_negativeZetaLogDerivative
      (sigma := 2) (y := fun t => -t) (by norm_num : (1 : ℝ) < 2) continuous_neg
      ((LandauRightVertical.continuous_power_vertical (by linarith : 0 < x) (-1)).intervalIntegrable 4 T)
    convert hh using 1
    funext t
    congr 1
    dsimp [verticalPoint, LandauLeftCorrection.reflected]
    push_cast
    ring
  obtain ⟨hl, hlb⟩ := logarithm_integral hx hT
  have hie : IntervalIntegrable (error x) volume 4 T := (hi.sub hr).add hl
  have he : ‖∫ t in (4 : ℝ)..T, error x t‖ ≤ 5 * Real.log T / x := by
    have hc : IntervalIntegrable (fun t : ℝ => (5 / x) * (1 / t)) volume 4 T := by
      apply ContinuousOn.intervalIntegrable_of_Icc hT
      exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun t ht => by linarith [ht.1]))
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT hie.norm hc
      (fun t ht => error_bound hx ht.1)
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos (by norm_num) (by linarith)] at hm
    have hlog := Real.log_le_log (by positivity : 0 < T / 4) (by linarith : T / 4 ≤ T)
    exact (intervalIntegral.norm_integral_le_integral_norm hT).trans
      (hm.trans ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 5 / x)).trans_eq (by ring)))
  have heq : integral x 4 T = LandauReflectedSeries.integral x 4 T -
      (∫ t in (4 : ℝ)..T, LandauReflectedSeries.power x t *
        (HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ)) +
      ∫ t in (4 : ℝ)..T, error x t := by
    rw [show (∫ t in (4 : ℝ)..T, error x t) = integral x 4 T -
      LandauReflectedSeries.integral x 4 T +
      (∫ t in (4 : ℝ)..T, LandauReflectedSeries.power x t *
        (HardySupport.LandauLogIntegral.amplitude (2 * Real.pi) t : ℂ)) by
      exact (intervalIntegral.integral_add (hi.sub hr) hl).trans
        (congrArg (fun v => v + _) (intervalIntegral.integral_sub hi hr))]
    ring
  rw [heq]
  exact ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)).trans
    (add_le_add (add_le_add (LandauReflectedSeries.bound hx 4 T) hlb) he)

theorem exists_compact_bound {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x → ‖integral x A 4‖ ≤ C / x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc A (4 : ℝ)) (logDerivative_continuousOn hA.1)
  let K : ℝ := |M| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨4 * K, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hA4 : A ≤ 4 := by linarith [hA.2]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := integrand x) (a := A) (b := 4) (C := K / x) (fun t ht => by
      rw [uIoc_of_le hA4] at ht
      have hm : ‖logDeriv riemannZeta (point (-1) t)‖ ≤ K :=
        (hM t ⟨ht.1.le, ht.2⟩).trans (by dsimp [K]; linarith [le_abs_self M])
      change ‖(x : ℂ) ^ point (-1) t * logDeriv riemannZeta (point (-1) t)‖ ≤ _
      have hp : ‖(x : ℂ) ^ point (-1) t‖ = 1 / x := by
        rw [point_eq]
        exact norm_power hx0 t
      rw [norm_mul, hp]
      calc
        _ ≤ (1 / x) * K := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = K / x := by ring)
  rw [abs_of_nonneg (sub_nonneg.mpr hA4)] at hh
  change ‖integral x A 4‖ ≤ _ at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith [hA.1] : 4 - A ≤ 4)
    (by positivity : 0 ≤ K / x)).trans_eq (by ring))

theorem exists_paper_bound {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 4 ≤ T → 1 < x →
      ‖integral x A T‖ ≤ C * (LandauEndpointCorrection.firstError T x +
        Real.log (2 * T) * min T (1 / Real.log x)) := by
  obtain ⟨B, hB, hcompact⟩ := exists_compact_bound hA
  let P : ℝ := 1 / (Real.log 2 * Real.log (Real.log 3))
  let R : ℝ := 2 * mangoldtDirichletMass 2 / Real.log 2
  let K : ℝ := HardySupport.LandauLogIntegral.constant (2 * Real.pi)
  have hP : 0 < P := by
    dsimp [P]
    exact one_div_pos.mpr (mul_pos (Real.log_pos (by norm_num)) LandauRegularSharp.log_log_three_pos)
  have hR : 0 ≤ R := by
    dsimp [R]
    exact div_nonneg (mul_nonneg (by norm_num) ZetaRightDecay.mass_two_nonneg)
      (Real.log_nonneg (by norm_num))
  have hK : 0 < K := HardySupport.LandauLogIntegral.constant_pos _
  have hell := LandauRegularSharp.log_log_three_pos
  let C : ℝ := (B + R) * P + 5 / Real.log (Real.log 3) + K
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro T x hT hx
  have hx0 : 0 < x := by linarith
  have hr : 1 / x ≤ 1 := (div_le_one hx0).mpr hx.le
  have hrx : 1 / x ≤ x := hr.trans hx.le
  have he0 : 0 ≤ LandauEndpointCorrection.firstError T x := by
    have hh := LandauBottomIntegral.firstError_lower (by linarith : 1 < T) hx
    change x ≤ P * _ at hh
    nlinarith
  have hd0 : 0 ≤ Real.log (2 * T) * min T (1 / Real.log x) := by
    apply mul_nonneg (Real.log_nonneg (by linarith))
    exact le_min (by linarith) (one_div_pos.mpr (Real.log_pos hx)).le
  have hfirst : x ≤ P * LandauEndpointCorrection.firstError T x :=
    LandauBottomIntegral.firstError_lower (by linarith) hx
  have hb : B / x ≤ B * P * LandauEndpointCorrection.firstError T x := by
    calc
      B / x = B * (1 / x) := by ring
      _ ≤ B * x := mul_le_mul_of_nonneg_left hrx hB.le
      _ ≤ _ := (mul_le_mul_of_nonneg_left hfirst hB.le).trans_eq (by ring)
  have hreflect : 2 * mangoldtDirichletMass 2 / (x * Real.log 2) ≤
      R * P * LandauEndpointCorrection.firstError T x := by
    calc
      _ = R * (1 / x) := by dsimp [R]; ring
      _ ≤ R * x := mul_le_mul_of_nonneg_left hrx hR
      _ ≤ _ := (mul_le_mul_of_nonneg_left hfirst hR).trans_eq (by ring)
  have hlog0 : 0 ≤ Real.log T := le_trans (by norm_num) (HardySupport.LandauLogIntegral.log_height hT)
  have hlog : 5 * Real.log T / x ≤
      (5 / Real.log (Real.log 3)) * LandauEndpointCorrection.firstError T x := by
    calc
      _ = 5 * ((1 / x) * Real.log T) := by ring
      _ ≤ 5 * (x * Real.log T) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrx hlog0) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (LandauEndpointCorrection.height_weight_le hT hx)
        (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)
  have hm : K * Real.log T * min T (1 / Real.log x) / x ≤
      K * (Real.log (2 * T) * min T (1 / Real.log x)) := by
    have hm0 : 0 ≤ min T (1 / Real.log x) := le_min (by linarith)
      (one_div_pos.mpr (Real.log_pos hx)).le
    have hl : Real.log T ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    calc
      _ = (K * Real.log T * min T (1 / Real.log x)) * (1 / x) := by ring
      _ ≤ K * Real.log T * min T (1 / Real.log x) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hK.le hlog0) hm0)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hK.le) hm0).trans_eq (by ring)
  have hiA := integrable hx0 hA.1 (by linarith [hA.2] : A ≤ 4)
  have hiT := integrable hx0 (by norm_num : (0 : ℝ) < 4) hT
  have heq : integral x A T = integral x A 4 + integral x 4 T := by
    exact (intervalIntegral.integral_add_adjacent_intervals hiA hiT).symm
  rw [heq]
  have hh := (norm_add_le _ _).trans (add_le_add (hcompact x hx) (bulk_bound hx hT))
  have hbR := add_le_add hb (add_le_add (add_le_add hreflect hm) hlog)
  have hsum := hh.trans hbR
  dsimp [C]
  have hcoeff : 0 ≤ (B + R) * P + 5 / Real.log (Real.log 3) := by positivity
  nlinarith [mul_nonneg hcoeff hd0, mul_nonneg hK.le he0]

end HardyNearZeros.LandauLeftIntegral
end
end

/-! ## HardyNearZeros.LandauSampleRectangle -/
section



/-! Identify the actual Landau rectangle zero sum with any complete
sample, then transfer the proved right-edge error. Remaining contour
sides remain literal integrals, not assumed estimates. -/
noncomputable section
namespace HardyNearZeros.LandauSampleRectangle
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open HardySupport.RectangleBoundary
open LandauCoefficientMass LandauHorizontalIntegral ZeroSampleSums

theorem zero_ordinate_ne {y : ℝ} (hne : ∀ σ : ℝ, riemannZeta (point σ y) ≠ 0)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.im ≠ y := by
  intro he
  have hp : point ρ.re y = ρ := by
    rw [← he]
    exact Complex.re_add_im ρ
  exact hne ρ.re (by rw [hp]; exact hρ)

theorem one_not_mem {b A B : ℝ} (hA : 0 < A) :
    (1 : ℂ) ∉ closedRect (-1) b A B := by
  intro hs
  have hh : A ≤ (1 : ℂ).im := hs.2.1
  norm_num at hh
  linarith

theorem zeros_eq_samples {b A B : ℝ} (hb : 1 < b) (hA : 0 < A)
    (hlow : ∀ σ : ℝ, riemannZeta (point σ A) ≠ 0) :
    ZetaRectangleFormula.zeros (-1) b A B (one_not_mem hA) = complexZeros A B := by
  classical
  ext ρ
  rw [ZetaRectangleFormula.mem_zeros, mem_complexZeros]
  constructor
  · rintro ⟨hr, hz⟩
    have him : 0 < ρ.im := hA.trans_le hr.2.1
    have hs := ZetaStripNonvanishing.zero_in_open_strip hz him.ne'
    have hlo : A < ρ.im := lt_of_le_of_ne hr.2.1 (zero_ordinate_ne hlow hz).symm
    exact ⟨hs.1, hs.2, hlo, hr.2.2, hz⟩
  · rintro ⟨hr, hr1, hlo, hhi, hz⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hlo.le, hhi⟩⟩, hz⟩

theorem zeroSum_eq_sample {b A B : ℝ} (hb : 1 < b) (hA : 0 < A)
    (hlow : ∀ σ : ℝ, riemannZeta (point σ A) ≠ 0) (x : ℝ)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    LandauRectangleBridge.zeroSum x (-1) b A B (one_not_mem hA) = ∑ j, (x : ℂ) ^ Z.zero j := by
  unfold LandauRectangleBridge.zeroSum
  rw [zeros_eq_samples hb hA hlow, complex_sum Z hZ (fun ρ => (x : ℂ) ^ ρ)]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [nsmul_eq_mul]

theorem otherSides_bound (x b A B : ℝ) :
    ‖LandauRectangleBridge.otherSides x (-1) b A B‖ ≤
      ‖horizontal x b A‖ + ‖horizontal x b B‖ +
        ‖∫ t in A..B, LandauRectangleBridge.integrand x (point (-1) t)‖ := by
  have hn : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ ≤ 1 := by
    simp only [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact (inv_le_one₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  let L : ℂ := ∫ t in A..B, LandauRectangleBridge.integrand x (point (-1) t)
  have hh := (norm_sub_le (horizontal x b A - horizontal x b B) (Complex.I * L)).trans
    (add_le_add_right (norm_sub_le (horizontal x b A) (horizontal x b B)) ‖Complex.I * L‖)
  simp only [norm_mul, Complex.norm_I, one_mul] at hh
  change ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ * (horizontal x b A - horizontal x b B - Complex.I * L)‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa only [one_mul] using hh)

theorem exists_sample_error_bound : ∃ C : ℝ, 0 < C ∧ ∀ A B x : ℝ,
    0 < A → A ≤ B → 1 < x →
    (∀ σ : ℝ, riemannZeta (point σ A) ≠ 0) →
    (∀ σ : ℝ, riemannZeta (point σ B) ≠ 0) →
    ∀ Z : ComplexZeroSample A B, Z.IsComplete →
      ‖LandauFixedBottom.correctedSum Z x‖ ≤
        (1 / (2 * Real.pi)) *
          (C * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
            128 * Real.log x * min (B - A) (x / otherPrimePowerDistance x)) +
          ‖LandauRectangleBridge.otherSides x (-1) (abscissa x) A B‖ := by
  obtain ⟨C, hC, hrect⟩ := LandauRightSharp.exists_rectangle_error_bound
  refine ⟨C, hC, ?_⟩
  intro A B x hA hAB hx hlow hhigh Z hZ
  have hb := abscissa_gt_one hx
  have hboundary := ZetaGoodHeights.boundary_nonvanishing (a := -1) (b := abscissa x)
    (by norm_num) hb.le hA (fun _ hz => zero_ordinate_ne hlow hz) (fun _ hz => zero_ordinate_ne hhigh hz)
  have hh := hrect x (-1) A B hx (by linarith) hAB (one_not_mem hA) hboundary
  rw [zeroSum_eq_sample hb hA hlow x Z hZ] at hh
  by_cases hn : x = (Nat.floor x : ℝ)
  · simpa only [LandauFixedBottom.correctedSum, realVonMangoldt, if_pos hn,
      otherPrimePowerDistance, HardySupport.PrimePowerDistance.otherPrimePowers] using hh
  · simpa only [LandauFixedBottom.correctedSum, realVonMangoldt, if_neg hn,
      otherPrimePowerDistance, HardySupport.PrimePowerDistance.otherPrimePowers] using hh

end HardyNearZeros.LandauSampleRectangle
end
end
