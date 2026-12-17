import HardyNearZeros.TwistedZerosLogApprox
import HardyNearZeros.StationaryPhysicalNormalization
import HardyNearZeros.RightContourMajorant
import HardyNearZeros.RightContourRegularity
import HardyNearZeros.TwistedZerosHorizontal
import HardyNearZeros.ZeroWindowSplit

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.TwistedZerosLogStationary -/
section



/-! Admission-free nonstationary m=0 and m=1 estimates on the left.
The parameter r=x is below the stationary interval under the original x bound. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosLogStationary
open ClassicalInputs TwistedZerosLogApprox

def logKernel (m : ℕ) (σ x t : ℝ) : ℂ :=
  ContourSeries.kernel (σ - 1 / 2) x t * ((Real.log (t / (2 * Real.pi))) ^ m : ℝ)

theorem kernel_norm (α x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖ContourSeries.kernel α x t‖ = (t / (2 * Real.pi)) ^ α := by
  simp [ContourSeries.kernel, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ t / (2 * Real.pi)) α)]

theorem logKernel_integrable {A B x : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hx : 0 < x)
    (m : ℕ) (σ : ℝ) : IntervalIntegrable (logKernel m σ x) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  intro t ht
  have ht0 : 0 < t := hA.trans_le ht.1
  have hk := ContourSeries.kernel_continuousAt hx ht0 (σ - 1 / 2)
  have hl : ContinuousAt (fun u : ℝ => Real.log (u / (2 * Real.pi))) t :=
    (continuousAt_id.div_const _).log (by positivity : t / (2 * Real.pi) ≠ 0)
  have hp := Complex.continuous_ofReal.continuousAt.comp (hl.pow m)
  exact (hk.mul hp).continuousWithinAt

theorem logKernel_integral (m : ℕ) (σ x A B : ℝ) :
    (∫ t in A..B, logKernel m σ x t) = stationaryIntegral m σ x A B := by
  unfold logKernel stationaryIntegral ContourSeries.kernel
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  push_cast
  ring

theorem mainCoefficient_integrable {A B x : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hx : 0 < x)
    (σ : ℝ) : IntervalIntegrable (fun t => ContourSeries.kernel (σ - 1 / 2) x t * mainCoefficient t)
      volume A B := by
  have he : (fun t => ContourSeries.kernel (σ - 1 / 2) x t * mainCoefficient t) =
      (fun t => (1 / 2 : ℂ) * logKernel 1 σ x t - ((Real.pi / 4 : ℂ) * Complex.I) * logKernel 0 σ x t) := by
    funext t
    simp [logKernel, mainCoefficient]
    ring
  rw [he]
  exact ((logKernel_integrable hA hAB hx 1 σ).const_mul _).sub
    ((logKernel_integrable hA hAB hx 0 σ).const_mul _)

theorem mainCoefficient_integral {A B x : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hx : 0 < x) (σ : ℝ) :
    (∫ t in A..B, ContourSeries.kernel (σ - 1 / 2) x t * mainCoefficient t) =
      (1 / 2 : ℂ) * stationaryIntegral 1 σ x A B -
        ((Real.pi / 4 : ℂ) * Complex.I) * stationaryIntegral 0 σ x A B := by
  have he : (fun t => ContourSeries.kernel (σ - 1 / 2) x t * mainCoefficient t) =
      (fun t => (1 / 2 : ℂ) * logKernel 1 σ x t - ((Real.pi / 4 : ℂ) * Complex.I) * logKernel 0 σ x t) := by
    funext t
    simp [logKernel, mainCoefficient]
    ring
  rw [he, intervalIntegral.integral_sub
    ((logKernel_integrable hA hAB hx 1 σ).const_mul _) ((logKernel_integrable hA hAB hx 0 σ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, logKernel_integral, logKernel_integral]

theorem stationaryMain_zero {T A x : ℝ} (hA : T / 2 ≤ A)
    (hx : 0 < x) (hxT : x ≤ T / 50) (m : ℕ) (σ B : ℝ) : stationaryMain m σ x A B = 0 := by
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
  have hbelow : x ≤ A / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith
  unfold stationaryMain
  exact if_neg (fun h => (not_lt_of_ge hbelow) h.1)

theorem stationaryError_bound {T A B x : ℝ} (hT : 1000 ≤ T) (hA : T / 2 ≤ A) (hAB : A ≤ B)
    (hB : B ≤ 10 * T) (hx : 0 < x) (hxT : x ≤ T / 50) :
    stationaryError (paperVerticalRealPart T) x A B ≤ 324 * Real.exp 2 * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
  have hgapA : T / 4 ≤ A - 2 * Real.pi * x := by nlinarith
  have hgapB : T / 4 ≤ B - 2 * Real.pi * x := by nlinarith
  have hdenA : T / 4 ≤ |A - 2 * Real.pi * x| + Real.sqrt A := by
    rw [abs_of_nonneg (by linarith : 0 ≤ A - 2 * Real.pi * x)]
    linarith [Real.sqrt_nonneg A]
  have hdenB : T / 4 ≤ |B - 2 * Real.pi * x| + Real.sqrt B := by
    rw [abs_of_nonneg (by linarith : 0 ≤ B - 2 * Real.pi * x)]
    linarith [Real.sqrt_nonneg B]
  have hf := TwistedZerosStationaryAmplitudes.half_power hT hB0 hB
  have ha := TwistedZerosStationaryAmplitudes.three_halves_power hT hA0 (hAB.trans hB)
  have hb := TwistedZerosStationaryAmplitudes.three_halves_power hT hB0 hB
  have hfa : A ^ (paperVerticalRealPart T + 1 / 2) / (|A - 2 * Real.pi * x| + Real.sqrt A) ≤
      160 * Real.exp 2 * Real.sqrt T := by
    apply (div_le_iff₀ (by linarith : 0 < |A - 2 * Real.pi * x| + Real.sqrt A)).mpr
    calc
      _ ≤ 40 * Real.exp 2 * T * Real.sqrt T := ha
      _ = (160 * Real.exp 2 * Real.sqrt T) * (T / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdenA (by positivity)
  have hfb : B ^ (paperVerticalRealPart T + 1 / 2) / (|B - 2 * Real.pi * x| + Real.sqrt B) ≤
      160 * Real.exp 2 * Real.sqrt T := by
    apply (div_le_iff₀ (by linarith : 0 < |B - 2 * Real.pi * x| + Real.sqrt B)).mpr
    calc
      _ ≤ 40 * Real.exp 2 * T * Real.sqrt T := hb
      _ = (160 * Real.exp 2 * Real.sqrt T) * (T / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdenB (by positivity)
  unfold stationaryError
  nlinarith only [hf, hfa, hfb]

theorem exists_log_integrals_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T → 0 < x → x ≤ T / 50 →
      ‖stationaryIntegral 0 (paperVerticalRealPart T) x A B‖ ≤ C * Real.sqrt T ∧
      ‖stationaryIntegral 1 (paperVerticalRealPart T) x A B‖ ≤ C * Real.sqrt T * Real.log T := by
  let C0 := StationaryFarConsequences.constant 0
  let C1 := StationaryFarConsequences.constant 1
  have hC0 : 0 < C0 := StationaryFarConsequences.constant_pos 0
  have hC1 : 0 < C1 := StationaryFarConsequences.constant_pos 1
  let S : ℝ := 4 * Real.exp 2
  refine ⟨(C0 + 2 * C1) * S, by dsimp [S]; positivity,
    1000, le_rfl, ?_⟩
  intro T A B x hT hA hAB hB hx hxT
  have hTlarge : 1000 ≤ T := hT
  have hTpos : 0 < T := by linarith
  have hBpos : 0 < B := by linarith
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  have hc2 : paperVerticalRealPart T ≤ 2 := by
    have hh : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hlog
    unfold paperVerticalRealPart
    linarith
  have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hAe : 2 * Real.pi * Real.exp 1 ≤ A := by
    have hh : 2 * Real.pi * Real.exp 1 ≤ 24 := by
      have hp := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
        (Real.exp_pos 1).le
      linarith
    linarith
  have hK0 : 0 ≤ 2 * Real.pi * x := by positivity
  have hK : 2 * Real.pi * x ≤ 8 * (T / 50) := by
    have hh := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four]) hx.le
    linarith
  have hfar : Real.exp 1 * (2 * Real.pi * x) ≤ A := by
    have hh := mul_le_mul_of_nonneg_right hexp hK0
    linarith
  have hBA : B ≤ 20 * A := by linarith
  have hb0 := StationaryFarConsequences.integral_bound (by linarith : 0 < paperVerticalRealPart T)
    hc2 hAe hAB hBA hx (Or.inl hfar) 0
  have hb1 := StationaryFarConsequences.integral_bound (by linarith : 0 < paperVerticalRealPart T)
    hc2 hAe hAB hBA hx (Or.inl hfar) 1
  simp only [pow_zero, mul_one] at hb0
  simp only [pow_one] at hb1
  change ‖stationaryIntegral 0 (paperVerticalRealPart T) x A B‖ ≤ C0 * B ^ (paperVerticalRealPart T - 1 / 2) at hb0
  change ‖stationaryIntegral 1 (paperVerticalRealPart T) x A B‖ ≤ C1 * B ^ (paperVerticalRealPart T - 1 / 2) * Real.log B at hb1
  have he := TwistedZerosStationaryAmplitudes.half_power hTlarge hBpos hB
  change B ^ (paperVerticalRealPart T - 1 / 2) ≤ S * Real.sqrt T at he
  have hlogB : Real.log B ≤ 2 * Real.log T := by
    have hh := Real.log_le_log hBpos (show B ≤ T ^ 2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hs0 := mul_le_mul_of_nonneg_left he hC0.le
  have hs1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC1.le) hlogB0
  have hl := mul_le_mul_of_nonneg_left hlogB (show 0 ≤ C1 * S * Real.sqrt T by dsimp [S]; positivity)
  constructor
  · have hextra : 0 ≤ 2 * C1 * S * Real.sqrt T := by dsimp [S]; positivity
    nlinarith only [hb0, hs0, hextra]
  · have hextra : 0 ≤ C0 * S * Real.sqrt T * Real.log T := by dsimp [S]; positivity
    nlinarith only [hb1, hs1, hl, hextra]

theorem exists_mainCoefficient_integral_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 →
      ‖paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
        mainCoefficient t)‖ ≤ C * Real.sqrt T * Real.log T := by
  obtain ⟨C, hC, T0, hT0, hb⟩ := exists_log_integrals_bound
  refine ⟨Real.exp 2 * C * (1 + Real.pi), by positivity, T0, hT0, ?_⟩
  intro T A B x hT hA hAB hB hx hxT
  have hTlarge : 1000 ≤ T := hT0.trans hT
  have hTpos : 0 < T := by linarith
  have hApos : 0 < A := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  obtain ⟨h0, h1⟩ := hb T A B x hT hA hAB hB hx0 hxT
  have hP := TwistedZerosStationaryAmplitudes.paper_prefactor_le hTlarge hx
  rw [← TwistedZerosStationaryMain.paper_prefactor hx0.le] at hP
  have hα : (1 / 2 : ℝ) + 1 / Real.log T = paperVerticalRealPart T - 1 / 2 := by unfold paperVerticalRealPart; ring
  have hnorm : ‖(Real.pi / 4 : ℂ) * Complex.I‖ = Real.pi / 4 := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hq : ‖∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * mainCoefficient t‖ ≤
      (1 / 2 + Real.pi / 4) * C * Real.sqrt T * Real.log T := by
    rw [hα, mainCoefficient_integral hApos hAB hx0]
    have hh := norm_sub_le ((1 / 2 : ℂ) * stationaryIntegral 1 (paperVerticalRealPart T) x A B)
      (((Real.pi / 4 : ℂ) * Complex.I) * stationaryIntegral 0 (paperVerticalRealPart T) x A B)
    rw [norm_mul, norm_mul, hnorm] at hh
    norm_num only [norm_div, norm_one, Complex.norm_ofNat] at hh
    have hp := mul_le_mul_of_nonneg_left h0 (show 0 ≤ Real.pi / 4 by positivity)
    have hl := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have he := mul_nonneg (show 0 ≤ (Real.pi / 4) * C * Real.sqrt T by positivity)
      (show 0 ≤ Real.log T - 1 by linarith)
    nlinarith only [hh, hp, hl, he]
  rw [norm_mul]
  have hm := mul_le_mul hP hq (norm_nonneg _) (Real.exp_pos 2).le
  have hs := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) + Real.pi / 4 ≤ 1 + Real.pi by linarith [Real.pi_pos])
    (show 0 ≤ Real.exp 2 * C * Real.sqrt T * Real.log T by positivity)
  exact hm.trans (by nlinarith only [hs])

end HardyNearZeros.TwistedZerosLogStationary
end
end

/-! ## HardyNearZeros.TwistedZerosGammaIntegral -/
section



/-! The entire logarithmic Gamma contribution is small, conditional on C07.
This completes the expanded left model and connects its prime main to the
original zero sample, retaining only the actual right xi contribution. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosGammaIntegral
open TwistedZerosLogApprox TwistedZerosLogStationary TwistedZerosChiReplacement
open TwistedZerosXiVertical TwistedZerosGoodContour DirichletInterchange
open TwistedZerosStationarySum

def gammaIntegral (T x δ A B : ℝ) : ℂ :=
  paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * coefficient T δ t)

def zetaIntegral (T x δ A B : ℝ) : ℂ :=
  paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
    (deriv riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)) /
      riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t))))

theorem gamma_integrable {T A B x : ℝ} (hT : 1 < T) (hA : 0 < A) (hAB : A ≤ B)
    (hx : 0 < x) (δ : ℝ) : IntervalIntegrable (fun t =>
      ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * coefficient T δ t) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  intro t ht
  exact ((ContourSeries.kernel_continuousAt hx (hA.trans_le ht.1) _).mul
    (coefficient_continuousAt hT δ t)).continuousWithinAt

theorem log_error_integral_bound {T A B x δ : ℝ} (hT : 1000 ≤ T) (hA : T / 2 ≤ A)
    (hAB : A ≤ B) (hB : B ≤ 10 * T) (hx : 1 / (50 * T) ≤ x) (hδ : |δ| ≤ 1 / Real.log T) :
    ‖paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
      (coefficient T δ t - mainCoefficient t))‖ ≤
        (240 * Real.exp 2 * Real.exp 2) * Real.sqrt T := by
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hα : (1 / 2 : ℝ) + 1 / Real.log T = paperVerticalRealPart T - 1 / 2 := by unfold paperVerticalRealPart; ring
  have hp := TwistedZerosStationaryAmplitudes.paper_prefactor_le hT hx
  rw [← TwistedZerosStationaryMain.paper_prefactor hx0.le] at hp
  have hbound : ∀ t ∈ Set.uIoc A B,
      ‖ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * (coefficient T δ t - mainCoefficient t)‖ ≤
        (4 * Real.exp 2 * Real.sqrt T) * (6 / T) := by
    intro t ht
    rw [Set.uIoc_of_le hAB] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htB : t ≤ 10 * T := ht.2.trans hB
    have hbase : t / (2 * Real.pi) ≤ 10 * T :=
      (div_le_self ht0.le (by linarith [Real.pi_gt_three])).trans htB
    have hk := TwistedZerosStationaryAmplitudes.half_power hT
      (by positivity : 0 < t / (2 * Real.pi)) hbase
    have he := coefficient_error hT hδ (hA.trans ht.1.le)
    rw [norm_mul, kernel_norm _ _ ht0.le, hα]
    exact mul_le_mul hk he (norm_nonneg _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hi
  have hl := mul_le_mul_of_nonneg_left (show B - A ≤ 10 * T by linarith)
    (show 0 ≤ (4 * Real.exp 2 * Real.sqrt T) * (6 / T) by positivity)
  have hi' : ‖∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
      (coefficient T δ t - mainCoefficient t)‖ ≤ 240 * Real.exp 2 * Real.sqrt T := by
    apply hi.trans (hl.trans_eq ?_)
    field_simp [hTpos.ne']
    norm_num
  rw [norm_mul]
  have hm := mul_le_mul hp hi' (norm_nonneg _) (Real.exp_pos 2).le
  exact hm.trans_eq (by ring)

theorem exists_gamma_integral_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖gammaIntegral T x δ A B‖ ≤ C * Real.sqrt T * Real.log T := by
  obtain ⟨C, hC, T0, hT0, hq⟩ := exists_mainCoefficient_integral_bound
  let E : ℝ := 240 * Real.exp 2 * Real.exp 2
  refine ⟨C + E, by dsimp [E]; positivity, T0, hT0, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := hT0.trans hT
  have hTpos : 0 < T := by linarith
  have hApos : 0 < A := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hb := hq T A B x hT hA hAB hB hx hxT
  have he := log_error_integral_bound hTlarge hA hAB hB hx hδ
  change _ ≤ E * Real.sqrt T at he
  have hα : (1 / 2 : ℝ) + 1 / Real.log T = paperVerticalRealPart T - 1 / 2 := by unfold paperVerticalRealPart; ring
  have hqi : IntervalIntegrable (fun t => ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
      mainCoefficient t) volume A B := by
    rw [hα]
    exact mainCoefficient_integrable hApos hAB hx0 _
  have hgi := gamma_integrable (by linarith : 1 < T) hApos hAB hx0 δ
  have hi : gammaIntegral T x δ A B =
      paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * mainCoefficient t) +
      paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
        (coefficient T δ t - mainCoefficient t)) := by
    have hh := intervalIntegral.integral_sub hgi hqi
    have hdiff : (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * coefficient T δ t -
        ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * mainCoefficient t) =
      ∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t * (coefficient T δ t - mainCoefficient t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      ring
    rw [hdiff] at hh
    unfold gammaIntegral
    linear_combination -(paperLeftPrefactor T x) * hh
  have hscale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ E * Real.sqrt T by dsimp [E]; positivity)
  rw [hi]
  exact (norm_add_le _ _).trans ((add_le_add hb he).trans (by nlinarith only [hscale]))

theorem expanded_left_split {T A B x : ℝ} (hT : 1 < T) (hA : 0 < A) (hAB : A ≤ B)
    (hx : 0 < x) (δ : ℝ) :
    expandedLeftModel T x δ A B = zetaIntegral T x δ A B + gammaIntegral T x δ A B := by
  have hc := paperVerticalRealPart_gt_one hT
  have hneg := intervalIntegrable_mul_negativeZetaLogDerivative hc
    (show Continuous (fun t : ℝ => δ - t) by fun_prop)
    (ContourSeries.kernel_intervalIntegrable hA hAB hx (1 / 2 + 1 / Real.log T))
  have hz : IntervalIntegrable (fun t => ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
      (deriv riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)) /
        riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)))) volume A B := by
    convert hneg.neg using 1
    funext t
    simp only [Pi.neg_apply, negativeZetaLogDerivative]
    ring
  have hg := gamma_integrable hT hA hAB hx δ
  have hm (t : ℝ) : model ((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) =
      deriv riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)) /
        riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)) + coefficient T δ t := by
    have he : (paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I =
        verticalPoint (paperVerticalRealPart T) (δ - t) := by unfold verticalPoint; ring
    unfold model coefficient
    rw [he, logDeriv_apply]
    ring
  unfold expandedLeftModel zetaIntegral gammaIntegral
  rw [← mul_add, ← intervalIntegral.integral_add hz hg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [hm]
  ring

theorem exists_expanded_left_asymptotic : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖expandedLeftModel T x δ A B + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ C * errorScale T x := by
  obtain ⟨Cz, hCz, Tz, hTz, hzeta⟩ := TwistedZerosStationarySum.left_integral_asymptotic
  obtain ⟨Cg, hCg, Tg, hTg, hgamma⟩ := exists_gamma_integral_bound
  refine ⟨Cz + Cg, by positivity, max Tz Tg, hTz.trans (le_max_left _ _), ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := (hTz.trans (le_max_left _ _)).trans hT
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hz := hzeta T A B x δ ((le_max_left _ _).trans hT) hA hAB hB hx hxT
  change ‖zetaIntegral T x δ A B + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ Cz * errorScale T x at hz
  have hg := hgamma T A B x δ ((le_max_right _ _).trans hT) hA hAB hB hx hxT hδ
  have hscale : Real.sqrt T * Real.log T ≤ errorScale T x := by
    have hh := mul_le_mul_of_nonneg_left (show Real.log T ≤ (Real.log T) ^ 2 by nlinarith)
      (Real.sqrt_nonneg T)
    unfold errorScale
    linarith [mul_nonneg hx0.le (show 0 ≤ Real.log T by linarith)]
  have hs := mul_le_mul_of_nonneg_left hscale hCg.le
  rw [expanded_left_split (by linarith : 1 < T) (by linarith : 0 < A) hAB hx0 δ]
  calc
    _ = ‖(zetaIntegral T x δ A B + (x : ℂ) * twistedPrimeIntervalSum A B x δ) + gammaIntegral T x δ A B‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hz hg)
    _ ≤ _ := by nlinarith only [hs]

theorem exists_zero_sum_minus_right : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      T / 3 ≤ A' ∧ A' ≤ B' ∧ B' ≤ 11 * T ∧
      (∀ z ∈ HardySupport.RectangleBoundary.boundary (leftAbscissa T) (paperVerticalRealPart T) A' B', riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖TwistedZerosWeight.zeroSum Z x δ - TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
          (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ C * errorScale T x := by
  obtain ⟨E, hE, T1, hT1, hreduce⟩ := TwistedZerosEndpointRestore.exists_restored_reduction
  obtain ⟨L, hL, T2, hT2, hleft⟩ := exists_expanded_left_asymptotic
  refine ⟨E + L, by positivity, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := (hT1.trans (le_max_left _ _)).trans hT
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  obtain ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, hsum⟩ :=
    hreduce T A B x δ ((le_max_left _ _).trans hT) hA hAB hB hx hxT hδ
  have hl := hleft T A B x δ ((le_max_right _ _).trans hT) hA (by linarith) hB hx hxT hδ
  have hscale : Real.sqrt T * (Real.log T) ^ 2 ≤ errorScale T x := by
    unfold errorScale
    exact le_add_of_nonneg_left (mul_nonneg hx0.le hlog)
  have hs := mul_le_mul_of_nonneg_left hscale hE.le
  refine ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, ?_⟩
  intro Z hZ
  calc
    _ = ‖(TwistedZerosWeight.zeroSum Z x δ - (TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
        expandedLeftModel T x δ A B)) +
      (expandedLeftModel T x δ A B + (x : ℂ) * twistedPrimeIntervalSum A B x δ)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hsum Z hZ) hl)
    _ ≤ _ := by nlinarith only [hs]

end HardyNearZeros.TwistedZerosGammaIntegral
end
end

/-! ## HardyNearZeros.TwistedZerosRightWeight -/
section



/-! Uniform right-line weight bounds. The decay factor is at most one;
this suffices for an O(x log T) integrated replacement error. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosRightWeight
open TwistedZerosChiMain TwistedZerosWeight

theorem height_bounds {T δ y : ℝ} (hT : 1000 ≤ T)
    (hδ : |δ| ≤ 1 / Real.log T) (hy : T / 3 ≤ y) :
    T / 4 ≤ y + δ ∧ 1 ≤ (y + δ) / (2 * Real.pi) := by
  have hl : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hl)
  have ht : T / 4 ≤ y + δ := by linarith [(abs_le.mp hd).1]
  refine ⟨ht, (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr ?_⟩
  linarith [Real.pi_lt_four]

theorem main_bound {T x δ y : ℝ} (hT : 1000 ≤ T) (hx : 0 < x)
    (hxT : x ≤ T / 50) (hδ : |δ| ≤ 1 / Real.log T) (hy : T / 3 ≤ y) :
    ‖mainWeight (paperVerticalRealPart T) x (y + δ)‖ ≤ Real.exp 1 * x := by
  obtain ⟨ht, hb⟩ := height_bounds hT hδ hy
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hb
    (show 1 / 2 - paperVerticalRealPart T ≤ 0 by linarith)
  rw [mainWeight_norm hx _ (by linarith)]
  calc
    _ ≤ x ^ paperVerticalRealPart T := by
      simpa using mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.le (paperVerticalRealPart T))
    _ ≤ Real.exp 1 * x := rightContour_x_rpow_le (by linarith) hx (by linarith)

theorem exists_weight_error : ∃ E : ℝ, 0 < E ∧ ∀ T x δ y : ℝ,
    1000 ≤ T → 0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T → T / 3 ≤ y →
      ‖weight x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I) -
        mainWeight (paperVerticalRealPart T) x (y + δ)‖ ≤ E * x / T := by
  obtain ⟨C, hC, hb⟩ := ClassicalInputs.chi_stirling
  refine ⟨4 * C * Real.exp 1, by positivity, ?_⟩
  intro T x δ y hT hx hxT hδ hy
  obtain ⟨ht, hbase⟩ := height_bounds hT hδ hy
  have ht1 : 1 ≤ y + δ := by linarith
  have hl : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hc : |paperVerticalRealPart T| ≤ 2 := by
    have hi : 0 < 1 / Real.log T := by positivity
    have hi1 : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hl
    unfold paperVerticalRealPart
    rw [abs_of_pos (by positivity : 0 < 1 + 1 / Real.log T)]
    linarith
  have hn : ClassicalInputs.chiMain (paperVerticalRealPart T) (y + δ) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [TwistedZerosChiBounds.chiMain_norm _ _ (by linarith)]
    positivity
  have he : weight x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I) -
      mainWeight (paperVerticalRealPart T) x (y + δ) =
      (chiStandard ((paperVerticalRealPart T : ℂ) + ((y + δ : ℝ) : ℂ) * Complex.I) /
        ClassicalInputs.chiMain (paperVerticalRealPart T) (y + δ) - 1) *
          mainWeight (paperVerticalRealPart T) x (y + δ) := by
    have hpoint : (paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I + (δ : ℂ) * Complex.I =
        (paperVerticalRealPart T : ℂ) + ((y + δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    unfold weight mainWeight
    rw [hpoint]
    field_simp [hn]
  have hd : C / (y + δ) ≤ 4 * C / T := by
    convert div_le_div_of_nonneg_left hC.le (show 0 < T / 4 by linarith) ht using 1
    ring
  rw [he, norm_mul]
  have hh := mul_le_mul ((hb _ _ hc ht1).trans hd) (main_bound hT hx hxT hδ hy)
    (norm_nonneg _) (show 0 ≤ 4 * C / T by positivity)
  exact hh.trans_eq (by ring)

theorem exists_weight_bound : ∃ W : ℝ, 0 < W ∧ ∀ T x δ y : ℝ,
    1000 ≤ T → 0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T → T / 3 ≤ y →
      ‖weight x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ W * x := by
  obtain ⟨E, hE, he⟩ := exists_weight_error
  refine ⟨E + Real.exp 1, by positivity, ?_⟩
  intro T x δ y hT hx hxT hδ hy
  have hh := norm_add_le
    (weight x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I) -
      mainWeight (paperVerticalRealPart T) x (y + δ))
    (mainWeight (paperVerticalRealPart T) x (y + δ))
  rw [sub_add_cancel] at hh
  have hd : E * x / T ≤ E * x := div_le_self (by positivity) (by linarith)
  have hm := main_bound hT hx hxT hδ hy
  have herr := he T x δ y hT hx hxT hδ hy
  nlinarith only [hh, hd, hm, herr]

end HardyNearZeros.TwistedZerosRightWeight
end
end

/-! ## HardyNearZeros.TwistedZerosRightLog -/
section


/-! The upper-half-plane logarithmic coefficient on the right contour. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosRightLog

def coefficient (t : ℝ) : ℂ :=
  ((Real.log (t / (2 * Real.pi)) / 2 : ℝ) : ℂ) + (Real.pi / 4 : ℂ) * Complex.I

theorem coefficient_continuousAt {t : ℝ} (ht : 0 < t) : ContinuousAt coefficient t := by
  have hl : ContinuousAt (fun u : ℝ => Real.log (u / (2 * Real.pi))) t :=
    (continuousAt_id.div_const _).log (by positivity : t / (2 * Real.pi) ≠ 0)
  exact ((Complex.continuous_ofReal.continuousAt.comp (hl.div_const 2)).add continuousAt_const)

theorem reflected_coefficient {T δ t : ℝ} (hT : 1 < T) :
    Complex.log (((paperVerticalRealPart T : ℂ) + ((t - δ : ℝ) : ℂ) * Complex.I) / 2) / 2 -
      Complex.log (Real.pi : ℂ) / 2 =
      starRingEnd ℂ (TwistedZerosLogApprox.coefficient T δ t) := by
  let z : ℂ := ((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) / 2
  have hz : z ∈ Complex.slitPlane := Or.inl (by
    have hc := paperVerticalRealPart_gt_one hT
    dsimp [z]; simp; linarith)
  have he : ((paperVerticalRealPart T : ℂ) + ((t - δ : ℝ) : ℂ) * Complex.I) / 2 =
      starRingEnd ℂ z := by dsimp [z]; simp [map_div₀, Complex.conj_ofNat]; ring
  have hpi : starRingEnd ℂ (Complex.log (Real.pi : ℂ)) = Complex.log (Real.pi : ℂ) := by
    rw [← Complex.ofReal_log Real.pi_pos.le]
    simp
  rw [he, Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz)]
  simp only [TwistedZerosLogApprox.coefficient, map_sub, map_div₀, Complex.conj_ofNat, hpi]
  rfl

theorem coefficient_error {T δ y : ℝ} (hT : 1000 ≤ T)
    (hδ : |δ| ≤ 1 / Real.log T) (hy : T / 3 ≤ y) :
    ‖Complex.log (((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I) / 2) / 2 -
      Complex.log (Real.pi : ℂ) / 2 - coefficient (y + δ)‖ ≤ 12 / T := by
  have hl : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hi1 : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hl
  have hc0 : 0 ≤ paperVerticalRealPart T := by unfold paperVerticalRealPart; positivity
  have hc2 : paperVerticalRealPart T ≤ 2 := by unfold paperVerticalRealPart; linarith
  have ht := (TwistedZerosRightWeight.height_bounds hT hδ hy).1
  have hb := TwistedZerosLogApprox.lower_log_approx hc0 hc2 (hδ.trans hi1)
    (show 4 ≤ y + δ by linarith)
  have hreal : Real.log ((y + δ) / (2 * Real.pi)) = Real.log ((y + δ) / 2) - Real.log Real.pi := by
    rw [show (y + δ) / (2 * Real.pi) = ((y + δ) / 2) / Real.pi by field_simp]
    exact Real.log_div (by linarith : (y + δ) / 2 ≠ 0) Real.pi_pos.ne'
  have he : TwistedZerosLogApprox.coefficient T δ (y + δ) -
      TwistedZerosLogApprox.mainCoefficient (y + δ) =
      (Complex.log (((paperVerticalRealPart T : ℂ) + ((δ - (y + δ) : ℝ) : ℂ) * Complex.I) / 2) -
        ((Real.log ((y + δ) / 2) : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)) / 2 := by
    unfold TwistedZerosLogApprox.coefficient TwistedZerosLogApprox.mainCoefficient
    rw [hreal, ← Complex.ofReal_log Real.pi_pos.le]
    push_cast
    ring
  have hn : ‖TwistedZerosLogApprox.coefficient T δ (y + δ) -
      TwistedZerosLogApprox.mainCoefficient (y + δ)‖ ≤ 12 / T := by
    rw [he, norm_div]
    norm_num only [Complex.norm_ofNat]
    have hh := div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2)
    have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
      (show 0 < T / 4 by linarith) ht
    exact hh.trans (by convert hd using 1 <;> ring)
  have hq : coefficient (y + δ) = starRingEnd ℂ (TwistedZerosLogApprox.mainCoefficient (y + δ)) := by
    simp [coefficient, TwistedZerosLogApprox.mainCoefficient, map_div₀, Complex.conj_ofNat]
  have hg := reflected_coefficient (T := T) (δ := δ) (t := y + δ) (by linarith)
  simp only [add_sub_cancel_right] at hg
  rw [hg, hq, ← map_sub, Complex.norm_conj]
  exact hn

end HardyNearZeros.TwistedZerosRightLog
end
end

/-! ## HardyNearZeros.TwistedZerosRightOscillation -/
section



/-! The expanded right-line model has an admission-free oscillatory bound.
The actual zeta Dirichlet series is interchanged before estimating its sum. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HardyNearZeros.TwistedZerosRightOscillation
open DirichletInterchange

def exponent (T : ℝ) : ℝ := -1 / Real.log T - 1 / 2

def kernelModel (T x δ A B : ℝ) : ℂ := ∫ t in A..B,
  ContourSeries.kernel (exponent T) x t *
    (logDeriv riemannZeta (verticalPoint (paperVerticalRealPart T) (t - δ)) +
      TwistedZerosRightLog.coefficient t)

theorem log_integral_eq (T x A B : ℝ) :
    (∫ t in A..B, ContourSeries.kernel (exponent T) x t * TwistedZerosRightLog.coefficient t) =
      rightContourLogIntegral A B x (exponent T) := by
  unfold rightContourLogIntegral ContourSeries.kernel rightContourWave TwistedZerosRightLog.coefficient
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [mul_one]
  push_cast
  ring

theorem negative_zeta_integral_bound {T A B x : ℝ}
    (hT : 6 * Real.pi * Real.exp 2 ≤ T) (hT1 : 1 < T)
    (hA : T / 3 ≤ A) (hAtop : A ≤ 12 * T) (hAB : A ≤ B)
    (hx : 0 < x) (hxT : x ≤ T / 50)
    (hsum : Summable (mangoldtDirichletWeight (paperVerticalRealPart T))) (δ : ℝ) :
    ‖∫ t in A..B, ContourSeries.kernel (exponent T) x t *
      negativeZetaLogDerivative (verticalPoint (paperVerticalRealPart T) (t - δ))‖ ≤
        rightContourOscillationConstant * mangoldtDirichletMass (paperVerticalRealPart T) := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hAp : 0 < A := by linarith
  have hc := paperVerticalRealPart_gt_one hT1
  let f : ℕ → ℂ := fun n => LSeries.term mangoldtCoefficient
    (verticalPoint (paperVerticalRealPart T) (-δ)) n * rightContourIntegral A B x (n : ℝ) (exponent T) 0
  have hf := hasSum_existing_rightContourIntegral hc hAp hAB hx (exponent T) δ
  change HasSum f _ at hf
  have hf0 : f 0 = 0 := by simp [f]
  have hfshift := (hasSum_nat_add_iff' 1).mpr hf
  simp only [Finset.sum_range_one, hf0, sub_zero] at hfshift
  have hbound (n : ℕ) : ‖f (n + 1)‖ ≤ rightContourOscillationConstant *
      mangoldtDirichletWeight (paperVerticalRealPart T) n := by
    have hi := (rightContour_coarse_integral_bounds hT hA hAtop hAB hx hxT
      (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).1
    have hn : ‖LSeries.term mangoldtCoefficient
        (verticalPoint (paperVerticalRealPart T) (-δ)) (n + 1)‖ =
        mangoldtDirichletWeight (paperVerticalRealPart T) n := by
      simpa only [mangoldtComplexTerm, mangoldtCoefficient, verticalPoint_re] using
        norm_mangoldtComplexTerm (verticalPoint (paperVerticalRealPart T) (-δ)) n
    dsimp only [f]
    rw [norm_mul, hn]
    change ‖rightContourIntegral A B x ((n + 1 : ℕ) : ℝ) (exponent T) 0‖ ≤ _ at hi
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hi (mangoldtDirichletWeight_nonneg _ n)
  have hh := tsum_of_norm_bounded (hsum.mul_left rightContourOscillationConstant).hasSum hbound
  rw [hfshift.tsum_eq, tsum_mul_left] at hh
  exact hh

theorem eventually_kernelModel_bound : ∀ᶠ T : ℝ in atTop,
    ∀ A B x δ : ℝ, T / 3 ≤ A → A ≤ 12 * T → A ≤ B → 0 < x → x ≤ T / 50 →
      ‖kernelModel T x δ A B‖ ≤
        (rightContourOscillationConstant * (1 + Real.pi / 4) +
          2 * mangoldtChebyshevConstant * rightContourOscillationConstant) * Real.log T := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log,
    eventually_ge_atTop (6 * Real.pi * Real.exp 2), eventually_gt_atTop (2 : ℝ)] with T hm hT hT1
  intro A B x δ hA hAtop hAB hx hxT
  have hTpos : 0 < T := by linarith
  have hAp : 0 < A := by linarith
  have hc := paperVerticalRealPart_gt_one (show 1 < T by linarith)
  have hki := ContourSeries.kernel_intervalIntegrable hAp hAB hx (exponent T)
  have hz := intervalIntegrable_mul_negativeZetaLogDerivative hc
    (show Continuous (fun t : ℝ => t - δ) by fun_prop) hki
  have hz' : IntervalIntegrable (fun t => ContourSeries.kernel (exponent T) x t *
      logDeriv riemannZeta (verticalPoint (paperVerticalRealPart T) (t - δ))) volume A B := by
    convert hz.neg using 1
    funext t
    simp only [Pi.neg_apply, negativeZetaLogDerivative, logDeriv_apply]
    ring
  have hq : IntervalIntegrable (fun t => ContourSeries.kernel (exponent T) x t *
      TwistedZerosRightLog.coefficient t) volume A B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hAB
    intro t ht
    exact ((ContourSeries.kernel_continuousAt hx (hAp.trans_le ht.1) _).mul
      (TwistedZerosRightLog.coefficient_continuousAt (hAp.trans_le ht.1))).continuousWithinAt
  have he : kernelModel T x δ A B =
      (∫ t in A..B, ContourSeries.kernel (exponent T) x t *
        logDeriv riemannZeta (verticalPoint (paperVerticalRealPart T) (t - δ))) +
        rightContourLogIntegral A B x (exponent T) := by
    unfold kernelModel
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add hz' hq, log_integral_eq]
  have hn := negative_zeta_integral_bound hT (by linarith) hA hAtop hAB hx hxT hm.1 δ
  have hn' : ‖∫ t in A..B, ContourSeries.kernel (exponent T) x t *
      logDeriv riemannZeta (verticalPoint (paperVerticalRealPart T) (t - δ))‖ ≤
        rightContourOscillationConstant * mangoldtDirichletMass (paperVerticalRealPart T) := by
    simpa only [negativeZetaLogDerivative, logDeriv_apply, neg_div, mul_neg,
      intervalIntegral.integral_neg, norm_neg] using hn
  have hl := rightContour_log_integral_coarse_bound hT hA hAtop hAB hx hxT
  change ‖rightContourLogIntegral A B x (exponent T)‖ ≤ _ at hl
  have hs := mul_le_mul_of_nonneg_left hm.2 rightContourOscillationConstant_pos.le
  change rightContourOscillationConstant * mangoldtDirichletMass (paperVerticalRealPart T) ≤ _ at hs
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (hn'.trans hs) hl).trans_eq (by ring))

end HardyNearZeros.TwistedZerosRightOscillation
end
end

/-! ## HardyNearZeros.TwistedZerosRightModel -/
section


/-! Exact translation and uniform estimate of the right oscillatory model. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HardyNearZeros.TwistedZerosRightModel
open DirichletInterchange TwistedZerosChiMain TwistedZerosRightOscillation

def value (T δ y : ℝ) : ℂ :=
  logDeriv riemannZeta (verticalPoint (paperVerticalRealPart T) y) +
    TwistedZerosRightLog.coefficient (y + δ)

def rawModel (T x δ A B : ℝ) : ℂ := ∫ y in A..B,
  mainWeight (paperVerticalRealPart T) x (y + δ) * value T δ y

theorem value_continuousAt {T δ y : ℝ} (hT : 1 < T) (hy : 0 < y + δ) :
    ContinuousAt (value T δ) y := by
  let s := verticalPoint (paperVerticalRealPart T) y
  have hc : 1 < s.re := by simpa [s] using paperVerticalRealPart_gt_one hT
  have hs1 : s ≠ 1 := by intro he; simp [he] at hc
  have ha := ZetaLocalMultiplicity.analyticOn_compl_one s (by simpa using hs1)
  have hz : ContinuousAt (logDeriv riemannZeta) s :=
    (ha.deriv.div ha (riemannZeta_ne_zero_of_one_lt_re hc)).continuousAt
  have hzl := ContinuousAt.comp (g := logDeriv riemannZeta)
    (f := fun u : ℝ => verticalPoint (paperVerticalRealPart T) u) hz (by unfold verticalPoint; fun_prop)
  have hq := ContinuousAt.comp (g := TwistedZerosRightLog.coefficient) (f := fun u : ℝ => u + δ)
    (TwistedZerosRightLog.coefficient_continuousAt hy) (by fun_prop)
  exact hzl.add hq

theorem raw_integrable {T x δ A B : ℝ} (hT : 1 < T) (hx : 0 < x)
    (hAB : A ≤ B) (hA : 0 < A + δ) :
    IntervalIntegrable (fun y => mainWeight (paperVerticalRealPart T) x (y + δ) * value T δ y) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  intro y hy
  have hpos : 0 < y + δ := by linarith [hy.1]
  have hw := ContinuousAt.comp (g := mainWeight (paperVerticalRealPart T) x)
    (f := fun u : ℝ => u + δ) (mainWeight_continuousAt hx hpos _) (by fun_prop)
  exact (hw.mul (value_continuousAt hT hpos)).continuousWithinAt

theorem raw_eq_kernelModel {T x δ A B : ℝ} (hx : 0 < x) (hAB : A ≤ B) (hA : 0 < A + δ) :
    rawModel T x δ A B = Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
      (x : ℂ) ^ (paperVerticalRealPart T : ℂ) * kernelModel T x δ (A + δ) (B + δ) := by
  let C : ℂ := Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) * (x : ℂ) ^ (paperVerticalRealPart T : ℂ)
  let f : ℝ → ℂ := fun t => ContourSeries.kernel (exponent T) x t *
    (logDeriv riemannZeta (verticalPoint (paperVerticalRealPart T) (t - δ)) + TwistedZerosRightLog.coefficient t)
  have hα : 1 / 2 - paperVerticalRealPart T = exponent T := by unfold paperVerticalRealPart exponent; ring
  have he : rawModel T x δ A B = C * (∫ y in A..B, f (y + δ)) := by
    rw [← intervalIntegral.integral_const_mul]
    unfold rawModel
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hAB] at hy
    have hp : 0 < y + δ := by linarith [hy.1]
    dsimp only
    rw [mainWeight_eq_kernel hx hp _, hα]
    dsimp [C, f, value]
    rw [add_sub_cancel_right]
    ring
  rw [he, intervalIntegral.integral_comp_add_right f δ]
  rfl

theorem exists_raw_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 - 1 ≤ A → A ≤ B → B ≤ 11 * T →
      0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖rawModel T x δ A B‖ ≤ C * x * Real.log T := by
  obtain ⟨τ, hτ⟩ := eventually_atTop.mp eventually_kernelModel_bound
  let K := rightContourOscillationConstant * (1 + Real.pi / 4) +
    2 * mangoldtChebyshevConstant * rightContourOscillationConstant
  have hK : 0 < K := by dsimp [K]; have := rightContourOscillationConstant_pos; have := mangoldtChebyshevConstant_pos; positivity
  refine ⟨Real.exp 1 * K, by positivity, max 1000 τ, le_max_left _ _, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := (le_max_left _ _).trans hT
  have hl : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hl)
  have hAs : T / 3 ≤ A + δ := by linarith [(abs_le.mp hd).1]
  have hAtop : A + δ ≤ 12 * T := by linarith [(abs_le.mp hd).2]
  have hk := hτ T ((le_max_right _ _).trans hT) (A + δ) (B + δ) x δ hAs hAtop (by linarith) hx hxT
  change ‖kernelModel T x δ (A + δ) (B + δ)‖ ≤ K * Real.log T at hk
  rw [raw_eq_kernelModel hx hAB (by linarith), norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hn : ‖Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  rw [hn, one_mul, Complex.ofReal_re]
  have hxpow := rightContour_x_rpow_le (by linarith : 1 < T) hx (by linarith : x ≤ T)
  change x ^ paperVerticalRealPart T ≤ _ at hxpow
  exact (mul_le_mul hxpow hk (norm_nonneg _) (by positivity : 0 ≤ Real.exp 1 * x)).trans_eq (by ring)

end HardyNearZeros.TwistedZerosRightModel
end
end

/-! ## HardyNearZeros.TwistedZerosRightIntegral -/
section


/-! The actual right xi integral: C02/C03 replace the analytic factors,
and the checked oscillatory model gives the O(x log T) bound. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosRightIntegral
open TwistedZerosXi TwistedZerosWeight TwistedZerosChiMain TwistedZerosXiVertical
open TwistedZerosXiContour TwistedZerosRightModel DirichletInterchange

theorem actual_integrable {T x δ A B : ℝ} (hT : 1000 ≤ T) (hx : 0 < x)
    (hA : T / 3 ≤ A) (hAB : A ≤ B) (hδ : |δ| ≤ 1 / Real.log T) :
    IntervalIntegrable (fun y : ℝ => xiIntegrand x δ
      ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I)) volume A B := by
  have hc := paperVerticalRealPart_gt_one (show 1 < T by linarith)
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  intro y hy
  have hp : 0 < y := by linarith [hy.1]
  have hs := (TwistedZerosRightWeight.height_bounds hT hδ (hA.trans hy.1)).1
  have hn := riemannZeta_ne_zero_of_one_lt_re (s := (paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hc)
  have ha := xi_integrand_analyticAt (x := x) (δ := δ) hx (by simpa using hp)
    (by simpa using (show 0 < y + δ by linarith)) hn
  exact (ContinuousAt.comp (g := xiIntegrand x δ)
    (f := fun u : ℝ => (paperVerticalRealPart T : ℂ) + (u : ℂ) * Complex.I)
    ha.continuousAt (by fun_prop)).continuousWithinAt

theorem exists_replacement : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 3 ≤ A → A ≤ B → B ≤ 11 * T →
      0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖(∫ y in A..B, xiIntegrand x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I)) -
        rawModel T x δ A B‖ ≤ C * x * Real.log T := by
  obtain ⟨E, hE, herror⟩ := TwistedZerosRightWeight.exists_weight_error
  obtain ⟨W, hW, hweight⟩ := TwistedZerosRightWeight.exists_weight_bound
  obtain ⟨K, hK, hrem⟩ := exists_remainder_bound
  obtain ⟨M, hM, T0, hT0, hmodel⟩ := TwistedZerosModelBounds.exists_model_bound
  let F := E * M + W * K + 12 * Real.exp 1
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨11 * F, by positivity, T0, hT0, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := hT0.trans hT
  have hTpos : 0 < T := by linarith
  have hl : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hb : ∀ y ∈ Set.uIoc A B,
      ‖xiIntegrand x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I) -
        mainWeight (paperVerticalRealPart T) x (y + δ) * value T δ y‖ ≤
          F * x * Real.log T / T := by
    intro y hy
    rw [Set.uIoc_of_le hAB] at hy
    have hylo : T / 3 ≤ y := hA.trans hy.1.le
    have hyhi : y ≤ 11 * T := hy.2.trans hB
    have hypos : 0 < y := by linarith
    let z : ℂ := (paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I
    let w := weight x δ z
    let v := mainWeight (paperVerticalRealPart T) x (y + δ)
    let g := Complex.log (z / 2) / 2 - Complex.log (Real.pi : ℂ) / 2
    have hc : 1 < z.re := by simpa [z] using paperVerticalRealPart_gt_one (show 1 < T by linarith)
    have hpoint : verticalPoint (paperVerticalRealPart T) y = z := by unfold verticalPoint z; ring
    have he : xiIntegrand x δ z - v * value T δ y =
        (w - v) * model z + w * (logDeriv xi z - model z) + v * (g - TwistedZerosRightLog.coefficient (y + δ)) := by
      dsimp [xiIntegrand, w, g, value, model]
      rw [hpoint]
      ring
    have herr := herror T x δ y hTlarge hx hxT hδ hylo
    have hw := hweight T x δ y hTlarge hx hxT hδ hylo
    have hm := hmodel T z hT (by simp [z]) (by simpa [z, abs_of_pos hypos] using hylo)
      (by simpa [z, abs_of_pos hypos] using hyhi)
    have hr := hrem T z hTlarge hc (by simpa [z, abs_of_pos hypos] using hylo)
    have hg := TwistedZerosRightLog.coefficient_error hTlarge hδ hylo
    have hv := TwistedZerosRightWeight.main_bound hTlarge hx hxT hδ hylo
    change ‖w - v‖ ≤ E * x / T at herr
    change ‖w‖ ≤ W * x at hw
    change ‖v‖ ≤ Real.exp 1 * x at hv
    change ‖g - TwistedZerosRightLog.coefficient (y + δ)‖ ≤ 12 / T at hg
    have h1 := mul_le_mul herr hm (norm_nonneg _) (by positivity : 0 ≤ E * x / T)
    have h2 := mul_le_mul hw hr (norm_nonneg _) (by positivity : 0 ≤ W * x)
    have h3 := mul_le_mul hv hg (norm_nonneg _) (by positivity : 0 ≤ Real.exp 1 * x)
    have hs := (norm_add_le ((w - v) * model z + w * (logDeriv xi z - model z))
      (v * (g - TwistedZerosRightLog.coefficient (y + δ)))).trans
      (add_le_add_right (norm_add_le _ _) _)
    simp only [norm_mul] at hs
    have ha : W * x * (K / T) + Real.exp 1 * x * (12 / T) ≤
        (W * K + 12 * Real.exp 1) * x * Real.log T / T := by
      have hh := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ (W * K + 12 * Real.exp 1) * x / T by positivity)
      convert hh using 1 <;> ring
    change ‖xiIntegrand x δ z - v * value T δ y‖ ≤ _
    rw [he]
    apply hs.trans
    calc
      _ ≤ E * x / T * (M * Real.log T) +
          (W * x * (K / T) + Real.exp 1 * x * (12 / T)) := by linarith only [h1, h2, h3]
      _ ≤ E * x / T * (M * Real.log T) +
          (W * K + 12 * Real.exp 1) * x * Real.log T / T := add_le_add_left ha _
      _ = F * x * Real.log T / T := by dsimp [F]; ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hi
  have hlength := mul_le_mul_of_nonneg_left (show B - A ≤ 11 * T by linarith)
    (show 0 ≤ F * x * Real.log T / T by positivity)
  have hshift : 0 < A + δ := by
    have hh := (TwistedZerosRightWeight.height_bounds hTlarge hδ hA).1
    linarith
  unfold rawModel
  rw [← intervalIntegral.integral_sub (actual_integrable hTlarge hx hA hAB hδ)
    (raw_integrable (by linarith : 1 < T) hx hAB hshift)]
  exact hi.trans (hlength.trans_eq (by field_simp [hTpos.ne']))

theorem exists_right_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 - 1 ≤ A → A ≤ B → B ≤ 11 * T →
      0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖TwistedZerosXiHorizontal.rightContribution T x δ A B‖ ≤ C * x * Real.log T := by
  obtain ⟨E, hE, T1, hT1, he⟩ := exists_replacement
  obtain ⟨M, hM, T2, hT2, hm⟩ := exists_raw_bound
  refine ⟨E + M, by positivity, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := (hT1.trans (le_max_left _ _)).trans hT
  have herr := he T A B x δ ((le_max_left _ _).trans hT) (by linarith : T / 3 ≤ A) hAB hB hx hxT hδ
  have hmain := hm T A B x δ ((le_max_right _ _).trans hT) hA hAB hB hx hxT hδ
  have hn : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    simpa only [norm_inv, norm_mul, Complex.norm_I, mul_one] using TwistedZerosHorizontal.normalizer_norm_le_one
  unfold TwistedZerosXiHorizontal.rightContribution
  rw [norm_mul]
  have hh := norm_add_le
    ((∫ y in A..B, xiIntegrand x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I)) - rawModel T x δ A B)
    (rawModel T x δ A B)
  rw [sub_add_cancel] at hh
  have hb : ‖∫ y in A..B, xiIntegrand x δ ((paperVerticalRealPart T : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (E + M) * x * Real.log T := hh.trans ((add_le_add herr hmain).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa using hb)

end HardyNearZeros.TwistedZerosRightIntegral
end
end

/-! ## HardyNearZeros.TwistedZerosLargeHeight -/
section



/-! Full Zeros Result 2 error at all sufficiently large heights.
Only the bounded-height extension of the original statement remains. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosLargeHeight
open TwistedZerosWeight TwistedZerosGammaIntegral TwistedZerosStationarySum

theorem exists_wide_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
      1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ C * errorScale T x := by
  obtain ⟨L, hL, T1, hT1, hl⟩ := exists_zero_sum_minus_right
  obtain ⟨R, hR, T2, hT2, hr⟩ := TwistedZerosRightIntegral.exists_right_bound
  refine ⟨L + R, by positivity, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ Z hZ
  have hTlarge : 1000 ≤ T := (hT1.trans (le_max_left _ _)).trans hT
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  obtain ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, hsum⟩ :=
    hl T A B x δ ((le_max_left _ _).trans hT) hA hAB hB hx hxT hδ
  have hright := hr T A' B' x δ ((le_max_right _ _).trans hT)
    (by linarith [(abs_le.mp hA').1] : T / 2 - 1 ≤ A') hAB' hBhi hx0 hxT hδ
  have hs : x * Real.log T ≤ errorScale T x := by
    unfold errorScale
    exact le_add_of_nonneg_right (by positivity)
  have hscale := mul_le_mul_of_nonneg_left hs hR.le
  calc
    _ = ‖(zeroSum Z x δ - TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
        (x : ℂ) * twistedPrimeIntervalSum A B x δ) +
          TwistedZerosXiHorizontal.rightContribution T x δ A' B'‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hsum Z hZ) hright)
    _ ≤ _ := by nlinarith only [hscale]

theorem exists_uniform_large_height : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
      1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤
          C * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2) := by
  obtain ⟨W, hW, T0, hT0, hw⟩ := exists_wide_bound
  obtain ⟨S, hS, hs⟩ := TwistedZerosShortWindow.exists_short_window_bound
  refine ⟨W + S, by positivity, T0, hT0, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ Z hZ
  have hTlarge : 1000 ≤ T := hT0.trans hT
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have he : 0 ≤ x * Real.log T + Real.sqrt T * (Real.log T) ^ 2 := by positivity
  by_cases hwide : A + 1 ≤ B
  · have hh := hw T A B x δ hT hA hwide hB hx hxT hδ Z hZ
    change ‖_‖ ≤ W * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2) at hh
    nlinarith only [hh, mul_nonneg hS.le he]
  · have hh := hs T A B x δ hTlarge hA hAB hB (by linarith) hx hxT hδ Z hZ
    nlinarith only [hh, mul_nonneg hW.le he]

end HardyNearZeros.TwistedZerosLargeHeight
end
end

/-! ## HardyNearZeros.TwistedZerosCompactWeight -/
section



/-! Admission-free control of zero weights on bounded height ranges.
Finiteness retains analytic multiplicities; compactness is only in the shift.
No numerical zero-free region at small heights is used. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosCompactWeight
open TwistedZerosWeight ZeroSampleSums

theorem chi_differentiableAt_of_re_lt_one {s : ℂ} (hs : s.re < 1) :
    DifferentiableAt ℂ chiStandard s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (z - 1 / 2)) s := by
    simp_rw [Complex.cpow_def_of_ne_zero hpi]
    fun_prop
  have hn : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
    intro m he
    have hh := congrArg Complex.re he
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re,
      Complex.neg_re, Complex.natCast_re] at hh
    linarith
  have harg : DifferentiableAt ℂ (fun z : ℂ => (1 - z) / 2) s := by fun_prop
  have hnum := (Complex.differentiableAt_Gamma _ hn).comp s harg
  have harg2 : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
  have hden := Complex.differentiable_one_div_Gamma.differentiableAt.comp s harg2
  simpa only [chiStandard, div_eq_mul_inv] using (hp.mul hnum).mul hden

theorem chi_shift_continuous {z : ℂ} (hz : z.re < 1) :
    Continuous (fun δ : ℝ => chiStandard (z + (δ : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro δ
  have hc := (chi_differentiableAt_of_re_lt_one (s := z + (δ : ℂ) * Complex.I)
    (by simpa using hz)).continuousAt
  exact ContinuousAt.comp (g := chiStandard) (f := fun d : ℝ => z + (d : ℂ) * Complex.I) hc (by fun_prop)

def chiMass (U δ : ℝ) : ℝ := ∑ z ∈ complexZeros 0 (10 * U),
  ((analyticOrderAt riemannZeta z).toNat : ℝ) * ‖chiStandard (z + (δ : ℂ) * Complex.I)‖

theorem chiMass_nonneg (U δ : ℝ) : 0 ≤ chiMass U δ := by
  unfold chiMass
  exact Finset.sum_nonneg (fun z hz => by positivity)

theorem chiMass_continuous (U : ℝ) : Continuous (chiMass U) := by
  unfold chiMass
  apply continuous_finset_sum
  intro z hz
  have hre := ((mem_complexZeros 0 (10 * U) z).mp hz).2.1
  exact continuous_const.mul (chi_shift_continuous hre).norm

theorem exists_chiMass_bound (U : ℝ) : ∃ M : ℝ, 0 < M ∧
    ∀ δ : ℝ, |δ| ≤ 1 / Real.log 2 → chiMass U δ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(1 / Real.log 2)) (1 / Real.log 2)) (chiMass_continuous U).continuousOn
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro δ hδ
  have hh := hM δ (abs_le.mp hδ)
  rw [Real.norm_eq_abs, abs_of_nonneg (chiMass_nonneg U δ)] at hh
  exact hh.trans (by linarith [le_abs_self M])

theorem weight_norm_bound {U x δ : ℝ} {z : ℂ} (hU : 1 ≤ U)
    (hx : 0 < x) (hxU : x ≤ U) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖weight x δ z‖ ≤ U * ‖chiStandard (z + (δ : ℂ) * Complex.I)‖ := by
  have hp : x ^ z.re ≤ U := calc
    _ ≤ U ^ z.re := Real.rpow_le_rpow hx.le hxU hz0
    _ ≤ U ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU hz1
    _ = U := Real.rpow_one U
  unfold weight
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (z + (δ : ℂ) * Complex.I).re = z.re := by simp
  rw [hre]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp (norm_nonneg (chiStandard (z + (δ : ℂ) * Complex.I)))

theorem zero_sum_bound {U T A B x δ : ℝ} (hU : 1000 ≤ U) (_hT : 2 ≤ T)
    (hTU : T ≤ U) (hA : T / 2 ≤ A) (hB : B ≤ 10 * T)
    (hx : 0 < x) (hxT : x ≤ T / 50)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    ‖zeroSum Z x δ‖ ≤ U * chiMass U δ := by
  classical
  have hUpos : 0 < U := by linarith
  have hsub : complexZeros A B ⊆ complexZeros 0 (10 * U) := by
    intro z hz
    obtain ⟨h0, h1, hlo, hhi, hzeta⟩ := (mem_complexZeros A B z).mp hz
    exact (mem_complexZeros 0 (10 * U) z).mpr ⟨h0, h1, by linarith, by linarith, hzeta⟩
  have hpoint : ∀ z ∈ complexZeros A B,
      ‖(analyticOrderAt riemannZeta z).toNat • weight x δ z‖ ≤
        U * (((analyticOrderAt riemannZeta z).toNat : ℝ) * ‖chiStandard (z + (δ : ℂ) * Complex.I)‖) := by
    intro z hz
    obtain ⟨h0, h1, hlo, hhi, hzeta⟩ := (mem_complexZeros A B z).mp hz
    apply norm_nsmul_le.trans
    have hh := mul_le_mul_of_nonneg_left
      (weight_norm_bound (δ := δ) (by linarith : 1 ≤ U) hx (by linarith : x ≤ U) h0.le h1.le)
      (show (0 : ℝ) ≤ (analyticOrderAt riemannZeta z).toNat by positivity)
    exact hh.trans_eq (by ring)
  have hsum := Finset.sum_le_sum hpoint
  have hmore := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun z hz hnot => show 0 ≤ U * (((analyticOrderAt riemannZeta z).toNat : ℝ) *
      ‖chiStandard (z + (δ : ℂ) * Complex.I)‖) by positivity)
  unfold zeroSum
  rw [complex_sum Z hZ (weight x δ)]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := hsum
    _ ≤ _ := hmore
    _ = U * chiMass U δ := by rw [← Finset.mul_sum]; rfl

end HardyNearZeros.TwistedZerosCompactWeight
end
end

/-! ## HardyNearZeros.TwistedZerosBoundedHeight -/
section


/-! The original Z2 error is uniformly bounded on every bounded height range.
All arguments here are admission-free: finite zero sets with multiplicity,
compactness of chi shifts, and a finite prime-interval majorant. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosBoundedHeight
open TwistedZerosWeight TwistedZerosStationaryMain TwistedZerosCompactWeight

def primeMass (U : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊500 * U ^ 2⌋₊ + 1), ArithmeticFunction.vonMangoldt n

theorem primeMass_nonneg (U : ℝ) : 0 ≤ primeMass U :=
  Finset.sum_nonneg (fun _n _hn => ArithmeticFunction.vonMangoldt_nonneg)

theorem prime_interval_upper {U T B x : ℝ} (hU : 1000 ≤ U) (hT : 2 ≤ T)
    (hTU : T ≤ U) (hB : B ≤ 10 * T) (hx : 1 / (50 * T) ≤ x) :
    B / (2 * Real.pi * x) ≤ 500 * U ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hUpos : 0 < U := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hh : 1 ≤ 50 * T * x := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 50 * T)).mp hx
  have hu := mul_le_mul_of_nonneg_right hTU (show 0 ≤ 50 * x by positivity)
  have hxu : 1 ≤ 50 * U * x := by nlinarith only [hh, hu]
  have hm := mul_le_mul_of_nonneg_left hxu (show 0 ≤ 10 * U by positivity)
  have hp := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    (show 0 ≤ 500 * U ^ 2 * x by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * x)).mpr
  nlinarith only [hm, hp, hB, hTU]

theorem prime_sum_bound {U T A B x : ℝ} (hU : 1000 ≤ U) (hT : 2 ≤ T)
    (hTU : T ≤ U) (hA : T / 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ 10 * T)
    (hx : 1 / (50 * T) ≤ x) (hxT : x ≤ T / 50) (δ : ℝ) :
    ‖(x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ U * primeMass U := by
  classical
  have hTpos : 0 < T := by linarith
  have hUpos : 0 < U := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hB0 : 0 ≤ B := by linarith
  have hmax := prime_interval_upper hU hT hTU hB hx
  have hsub : indices A B x ⊆ Finset.range (⌊500 * U ^ 2⌋₊ + 1) := by
    intro n hn
    have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hnR : (n : ℝ) ≤ B / (2 * Real.pi * x) :=
      (Nat.le_floor_iff (by positivity : 0 ≤ B / (2 * Real.pi * x))).mp hnB
    have hnU : n ≤ ⌊500 * U ^ 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (hnR.trans hmax)
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hnU)
  have hm : ∑ n ∈ indices A B x, ArithmeticFunction.vonMangoldt n ≤ primeMass U := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnot
    exact ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hs := mul_le_mul_of_nonneg_left ((TwistedZerosShortWindow.prime_sum_norm_le A B x δ).trans hm) hx0.le
  have hu := mul_le_mul_of_nonneg_right (show x ≤ U by linarith) (primeMass_nonneg U)
  exact hs.trans hu

theorem error_scale_lower {T x : ℝ} (hT : 2 ≤ T) (hx : 0 ≤ x) :
    (Real.log 2) ^ 2 ≤ x * Real.log T + Real.sqrt T * (Real.log T) ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hlog : 0 ≤ Real.log T := hl2.le.trans hl
  have hs : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith)
  have hsq : (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log T))
  have hxp := mul_nonneg hx hlog
  nlinarith only [hsq, hm, hxp]

theorem exists_bounded_height_bound (U : ℝ) (hU : 1000 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ T A B x δ : ℝ,
      2 ≤ T → T ≤ U → T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
      1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤
          C * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2) := by
  obtain ⟨M, hM, hm⟩ := exists_chiMass_bound U
  let C := (U * M + U * primeMass U + 1) / (Real.log 2) ^ 2
  have hUpos : 0 < U := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; have := primeMass_nonneg U; positivity
  refine ⟨C, hC, ?_⟩
  intro T A B x δ hT hTU hA hAB hB hx hxT hδ Z hZ
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hd : |δ| ≤ 1 / Real.log 2 := hδ.trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hl2
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT))
  have hz := (zero_sum_bound hU hT hTU hA hB hx0 hxT Z hZ).trans
    (mul_le_mul_of_nonneg_left (hm δ hd) hUpos.le)
  have hp := prime_sum_bound hU hT hTU hA hAB hB hx hxT δ
  have hs := (norm_add_le (zeroSum Z x δ) ((x : ℂ) * twistedPrimeIntervalSum A B x δ)).trans (add_le_add hz hp)
  have hscale := mul_le_mul_of_nonneg_left (error_scale_lower hT hx0.le) hC.le
  have he : C * (Real.log 2) ^ 2 = U * M + U * primeMass U + 1 := by
    dsimp [C]
    field_simp [hl2.ne']
  rw [he] at hscale
  linarith

end HardyNearZeros.TwistedZerosBoundedHeight
end
end
