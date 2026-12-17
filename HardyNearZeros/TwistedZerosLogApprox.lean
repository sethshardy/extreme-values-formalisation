import HardyNearZeros.TwistedZerosGammaBounds
import HardyNearZeros.TwistedZerosHorizontal
import HardyNearZeros.TwistedZerosXiFactor
import HardyNearZeros.ZetaRegularParts

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.TwistedZerosStationarySum -/
section



/-! The complete uniform stationary-error summation for the actual left series.
The budget bound is elementary; only its application to stationary phase uses C07. -/
noncomputable section
open Filter
namespace HardyNearZeros.TwistedZerosStationarySum
open TwistedZerosStationaryMain TwistedZerosStationarySeries TwistedZerosStationaryAmplitudes
open TwistedZerosEndpointSum DirichletInterchange ClassicalInputs

def errorScale (T x : ℝ) : ℝ := x * Real.log T + Real.sqrt T * (Real.log T) ^ 2

theorem kernel_at_endpoint {d : ℝ} (hd : d ≠ 0) (σ A h : ℝ) (n : ℕ) :
    kernelTerm σ (A / d) d h n = weight σ n / (|A - d * (n : ℝ)| + h) := by
  unfold kernelTerm
  have he : d * (A / d) = A := by field_simp
  rw [he]

theorem budget_term_le {T A B x : ℝ} (hT : 1000 ≤ T) (hA : T / 2 ≤ A)
    (hAB : A ≤ B) (hB : B ≤ 10 * T) (hxlo : 1 / (50 * T) ≤ x) (hxhi : x ≤ T / 50)
    (δ : ℝ) (n : ℕ) :
    budgetTerm (paperVerticalRealPart T) x δ A B n ≤ Real.exp 2 *
      ((4 * Real.exp 2 * Real.sqrt T) * weight (paperVerticalRealPart T) n +
        (80 * Real.exp 2 * T * Real.sqrt T) *
          (kernelTerm (paperVerticalRealPart T) (A / (2 * Real.pi * x)) (2 * Real.pi * x) (Real.sqrt T) n +
           kernelTerm (paperVerticalRealPart T) (B / (2 * Real.pi * x)) (2 * Real.pi * x) (Real.sqrt T) n)) := by
  have hT0 : 0 < T := by linarith
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := hAp.trans_le hAB
  have hx : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hxlo
  have hd : (2 * Real.pi * x) ≠ 0 := by positivity
  have heA : A - 2 * Real.pi * ((n : ℝ) * x) = A - (2 * Real.pi * x) * (n : ℝ) := by ring
  have heB : B - 2 * Real.pi * ((n : ℝ) * x) = B - (2 * Real.pi * x) * (n : ℝ) := by ring
  have herr : stationaryError (paperVerticalRealPart T) ((n : ℝ) * x) A B ≤
      4 * Real.exp 2 * Real.sqrt T +
        (40 * Real.exp 2 * T * Real.sqrt T) / (|A - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt A) +
        (40 * Real.exp 2 * T * Real.sqrt T) / (|B - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt B) := by
    unfold stationaryError
    rw [heA, heB]
    exact add_le_add (add_le_add (half_power hT hBp hB)
      (div_le_div_of_nonneg_right (three_halves_power hT hAp (hAB.trans hB)) (by positivity)))
      (div_le_div_of_nonneg_right (three_halves_power hT hBp hB) (by positivity))
  have hrootA : Real.sqrt T / 2 ≤ Real.sqrt A := by
    have hs := Real.sq_sqrt hT0.le
    have ha := Real.sq_sqrt hAp.le
    have h0 := Real.sqrt_nonneg A
    nlinarith [Real.sqrt_nonneg T]
  have hrootB : Real.sqrt T / 2 ≤ Real.sqrt B := hrootA.trans (Real.sqrt_le_sqrt hAB)
  have hdenA : (|A - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt T) / 2 ≤
      |A - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt A := by linarith [abs_nonneg (A - (2 * Real.pi * x) * (n : ℝ))]
  have hdenB : (|B - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt T) / 2 ≤
      |B - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt B := by linarith [abs_nonneg (B - (2 * Real.pi * x) * (n : ℝ))]
  have ha := div_le_div_of_nonneg_left (show 0 ≤ 40 * Real.exp 2 * T * Real.sqrt T by positivity)
    (show 0 < (|A - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt T) / 2 by positivity) hdenA
  have hb := div_le_div_of_nonneg_left (show 0 ≤ 40 * Real.exp 2 * T * Real.sqrt T by positivity)
    (show 0 < (|B - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt T) / 2 by positivity) hdenB
  simp only [div_div_eq_mul_div] at ha hb
  have herr' : stationaryError (paperVerticalRealPart T) ((n : ℝ) * x) A B ≤
      4 * Real.exp 2 * Real.sqrt T +
        (80 * Real.exp 2 * T * Real.sqrt T) / (|A - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt T) +
        (80 * Real.exp 2 * T * Real.sqrt T) / (|B - (2 * Real.pi * x) * (n : ℝ)| + Real.sqrt T) := by
    convert herr.trans (add_le_add (add_le_add (le_refl _) ha) hb) using 1 <;> ring
  have hp := mul_le_mul_of_nonneg_right (paper_prefactor_le hT hxlo) (weight_nonneg (paperVerticalRealPart T) n)
  have hh := mul_le_mul hp herr' (stationaryError_bounds hAp hBp _ _).1
    (mul_nonneg (Real.exp_pos 2).le (weight_nonneg (paperVerticalRealPart T) n))
  unfold budgetTerm
  rw [weight_norm, kernel_at_endpoint hd, kernel_at_endpoint hd]
  -- The endpoint square roots cost a factor two when replaced by sqrt(T).
  -- This larger coefficient is retained in the subsequent summation.
  convert hh using 1 <;> ring

theorem budget_le_components {T A B x : ℝ} (hT : 1000 ≤ T) (hA : T / 2 ≤ A)
    (hAB : A ≤ B) (hB : B ≤ 10 * T) (hxlo : 1 / (50 * T) ≤ x) (hxhi : x ≤ T / 50) (δ : ℝ) :
    budget (paperVerticalRealPart T) x δ A B ≤ Real.exp 2 *
      ((4 * Real.exp 2 * Real.sqrt T) * mangoldtDirichletMass (paperVerticalRealPart T) +
        (80 * Real.exp 2) *
          (T * Real.sqrt T * (∑' n, kernelTerm (paperVerticalRealPart T) (A / (2 * Real.pi * x))
            (2 * Real.pi * x) (Real.sqrt T) n) +
           T * Real.sqrt T * (∑' n, kernelTerm (paperVerticalRealPart T) (B / (2 * Real.pi * x))
            (2 * Real.pi * x) (Real.sqrt T) n))) := by
  have hT0 : 0 < T := by linarith
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := hAp.trans_le hAB
  have hx : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hxlo
  have hd : 0 < 2 * Real.pi * x := by positivity
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hσ : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  have hw := weight_summable hσ
  have hka := kernel_summable hσ hs (A / (2 * Real.pi * x)) (2 * Real.pi * x)
  have hkb := kernel_summable hσ hs (B / (2 * Real.pi * x)) (2 * Real.pi * x)
  have h1 := hw.mul_left (4 * Real.exp 2 * Real.sqrt T)
  have h2 := (hka.add hkb).mul_left (80 * Real.exp 2 * T * Real.sqrt T)
  have hg := (h1.add h2).mul_left (Real.exp 2)
  have hb := (budget_summable hσ hAp hBp x δ).tsum_le_tsum
    (budget_term_le hT hA hAB hB hxlo hxhi δ) hg
  simp only [tsum_mul_left] at hb
  rw [h1.tsum_add h2] at hb
  simp only [tsum_mul_left, hka.tsum_add hkb, weight_sum hσ] at hb
  convert hb using 1 <;> dsimp only [budget] <;> ring

theorem eventually_budget : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ A B x δ : ℝ, T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
      1 / (50 * T) ≤ x → x ≤ T / 50 →
        budget (paperVerticalRealPart T) x δ A B ≤ C * errorScale T x := by
  let K : ℝ := 300 + 8 * mangoldtChebyshevConstant
  have hM := mangoldtChebyshevConstant_pos
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.exp 2 * (8 * Real.exp 2 * mangoldtChebyshevConstant + 160 * Real.exp 2 * K), by positivity, ?_⟩
  filter_upwards [TwistedZerosEndpointHeight.eventually_endpoint_sum,
    eventually_mangoldtDirichletMass_le_log, eventually_ge_atTop (1000 : ℝ)] with T he hm hT
  intro A B x δ hA hAB hB hxlo hxhi
  have hT0 : 0 < T := by linarith
  have hx : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hxlo
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hlog0 : 0 ≤ Real.log T := by linarith
  have hE : Real.sqrt T * Real.log T ≤ errorScale T x := by
    have hh := mul_le_mul_of_nonneg_left (show Real.log T ≤ (Real.log T) ^ 2 by nlinarith) (Real.sqrt_nonneg T)
    unfold errorScale
    linarith only [hh, mul_nonneg hx.le hlog0]
  have hmass := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ 4 * Real.exp 2 * Real.sqrt T by positivity)
  have hmassScale := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 8 * Real.exp 2 * mangoldtChebyshevConstant by positivity)
  have hmassBound : (4 * Real.exp 2 * Real.sqrt T) * mangoldtDirichletMass (paperVerticalRealPart T) ≤
      (8 * Real.exp 2 * mangoldtChebyshevConstant) * errorScale T x := by
    change _ * mangoldtDirichletMass (1 + 1 / Real.log T) ≤ _
    nlinarith only [hmass, hmassScale]
  have hea := he A x hA (hAB.trans hB) hxlo hxhi
  have heb := he B x (hA.trans hAB) hB hxlo hxhi
  have hends := mul_le_mul_of_nonneg_left (add_le_add hea heb) (show 0 ≤ 80 * Real.exp 2 by positivity)
  have hbounds := mul_le_mul_of_nonneg_left (add_le_add hmassBound hends) (Real.exp_pos 2).le
  have hc := budget_le_components hT hA hAB hB hxlo hxhi δ
  have hresult := hc.trans hbounds
  convert hresult using 1 <;> dsimp [errorScale, K, paperVerticalRealPart] <;> ring

theorem left_integral_asymptotic : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
      1 / (50 * T) ≤ x → x ≤ T / 50 →
      ‖paperLeftPrefactor T x * (∫ t in A..B, ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
        (deriv riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)) /
          riemannZeta (verticalPoint (paperVerticalRealPart T) (δ - t)))) +
        (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ C * errorScale T x := by
  obtain ⟨C1, hC1, T1, hT1, h1⟩ := stationary_budget_bound
  obtain ⟨C2, hC2, h2⟩ := eventually_budget
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp h2
  refine ⟨C1 * C2, by positivity, max 1000 (max T1 T2), le_max_left _ _, ?_⟩
  intro T A B x δ hT hA hAB hB hxlo hxhi
  have hTlarge : 1000 ≤ T := (le_max_left _ _).trans hT
  have hTmid := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hx : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hxlo
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hσ : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  have hσ2 : paperVerticalRealPart T ≤ 2 := by
    have hh : 1 / Real.log T ≤ 1 := (div_le_one (by linarith : 0 < Real.log T)).mpr hlog
    unfold paperVerticalRealPart
    linarith
  have hb := h1 (paperVerticalRealPart T) T x δ A B hσ hσ2 ((le_max_left _ _).trans hTmid) hx hA hAB hB
  have he := hT2 T ((le_max_right _ _).trans hTmid) A B x δ hA hAB hB hxlo hxhi
  have hh := hb.trans (mul_le_mul_of_nonneg_left he hC1.le)
  rw [paper_prefactor hx.le]
  have hα : (1 / 2 : ℝ) + 1 / Real.log T = paperVerticalRealPart T - 1 / 2 := by unfold paperVerticalRealPart; ring
  rw [hα]
  convert hh using 1 <;> ring

end HardyNearZeros.TwistedZerosStationarySum
end
end

/-! ## HardyNearZeros.TwistedZerosVerticalReduction -/
section


/-! Uniform reduction of the literal zero sum to the two vertical integrals.
The constants precede all height, endpoint, frequency and shift parameters.
This uses C03 and C05, with no zero-sum or contour-error assumption. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosVerticalReduction
open TwistedZerosWeight TwistedZerosGoodContour TwistedZerosHorizontal

theorem exists_vertical_reduction : ∃ K : ℝ, 0 < K ∧ ∀ T A B x δ : ℝ,
    1000 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      T / 3 ≤ A' ∧ A' ≤ B' ∧ B' ≤ 11 * T ∧
      (∀ z ∈ HardySupport.RectangleBoundary.boundary
        (leftAbscissa T) (paperVerticalRealPart T) A' B', riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ - verticalContribution T x δ A' B'‖ ≤
          K * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨E, hE, hendpoint⟩ := TwistedZerosEndpoint.exists_interval_difference_bound
  obtain ⟨D, hD, hgood⟩ := exists_good_heights
  obtain ⟨H, hH, hhorizontal⟩ := exists_horizontal_bound
  refine ⟨E + 2 * H * D, by positivity, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hT100 : 100 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T :=
    LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hδ1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  obtain ⟨A', B', hA', hB', hAp, hAB', hboundary, hderiv⟩ :=
    hgood T A B hT100 hA hAB hB
  have hAlo : T / 3 ≤ A' := by linarith [(abs_le.mp hA').1]
  have hAhi : A' ≤ 11 * T := by linarith [(abs_le.mp hA').2]
  have hBlo : T / 3 ≤ B' := by linarith [(abs_le.mp hB').1]
  have hBhi : B' ≤ 11 * T := by linarith [(abs_le.mp hB').2]
  have hbottom := hhorizontal D T x δ A' hD.le hT hx hxT hδ hAlo hAhi
    (fun σ hσ => (hderiv σ hσ).1)
  have htop := hhorizontal D T x δ B' hD.le hT hx hxT hδ hBlo hBhi
    (fun σ hσ => (hderiv σ hσ).2)
  have hbottom' : ‖horizontal T x δ A'‖ ≤ (H * D) * Real.sqrt T * (Real.log T) ^ 2 := by
    simpa only [mul_assoc] using hbottom
  have htop' : ‖horizontal T x δ B'‖ ≤ (H * D) * Real.sqrt T * (Real.log T) ^ 2 := by
    simpa only [mul_assoc] using htop
  have hcontour := contour_error_bound hbottom' htop'
  refine ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, ?_⟩
  intro Z hZ
  let W := canonicalComplexZeroSample A' B'
  have hW := canonicalComplexZeroSample_complete A' B'
  have he := hendpoint T A B A' B' x δ hT100 hA (by linarith) hB hAB'
    hA' hB' hx0 hxT hδ Z hZ W hW
  have haxes := abscissae (show 0 < Real.log T by linarith)
  have hshift : 0 < A' + δ := by linarith [(abs_le.mp hδ1).1]
  rw [normalized_rectangle haxes.2.2 hAB' haxes.1 haxes.2.1 hAp hx0 hshift hboundary W hW] at he
  have hlog2 : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have hlarge := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ E * Real.sqrt T by positivity)
  calc
    _ = ‖(zeroSum Z x δ - (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          HardySupport.RectangleKernel.boundaryIntegral (integrand x δ)
            (leftAbscissa T) (paperVerticalRealPart T) A' B') +
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          HardySupport.RectangleKernel.boundaryIntegral (integrand x δ)
            (leftAbscissa T) (paperVerticalRealPart T) A' B' -
          verticalContribution T x δ A' B')‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hcontour)
    _ ≤ _ := by nlinarith only [hlarge]

end HardyNearZeros.TwistedZerosVerticalReduction
end
end

/-! ## HardyNearZeros.TwistedZerosXiContour -/
section



/-! The manuscript's literal xi contour, transferred exactly from the checked
zeta contour by Cauchy's theorem for the nonvanishing archimedean factor.
The left vertical functional-equation reflection is also exact. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosXiContour
open TwistedZerosXi TwistedZerosWeight TwistedZerosXiFactor
open HardySupport.RectangleBoundary HardySupport.RectangleKernel

def xiIntegrand (x δ : ℝ) (z : ℂ) : ℂ := weight x δ z * logDeriv xi z
def correction (x δ : ℝ) (z : ℂ) : ℂ := weight x δ z * logDeriv factor z

theorem correction_analyticAt {x δ : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : 0 < z.im) (hshift : 0 < z.im + δ) : AnalyticAt ℂ (correction x δ) z :=
  (analyticAt_weight hx hshift).mul (factor_logDeriv_analyticAt hz.ne')

theorem correction_boundary_zero {a b A B x δ : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (hA : 0 < A) (hx : 0 < x) (hshift : 0 < A + δ) :
    boundaryIntegral (correction x δ) a b A B = 0 := by
  apply HardySupport.RectangleResidues.boundaryIntegral_eq_zero_off_finite (s := ∅) hab hAB
  · intro z hz
    exact (correction_analyticAt hx (by linarith [hz.2.1])
      (by linarith [hz.2.1])).continuousAt.continuousWithinAt
  · intro z hz
    exact (correction_analyticAt hx (by linarith [hz.1.2.1])
      (by linarith [hz.1.2.1])).differentiableAt

theorem zeta_integrand_analyticAt {x δ : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : 0 < z.im) (hshift : 0 < z.im + δ) (hn : riemannZeta z ≠ 0) :
    AnalyticAt ℂ (integrand x δ) z := by
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have ha := ZetaLocalMultiplicity.analyticOn_compl_one z (by simpa using hz1)
  exact (analyticAt_weight hx hshift).mul (ha.deriv.div ha hn)

theorem xi_integrand_analyticAt {x δ : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : 0 < z.im) (hshift : 0 < z.im + δ) (hn : riemannZeta z ≠ 0) :
    AnalyticAt ℂ (xiIntegrand x δ) z := by
  have ha := differentiable_xi.analyticAt z
  exact (analyticAt_weight hx hshift).mul
    (ha.deriv.div ha ((xi_ne_zero_iff hz.ne').mpr hn))

theorem boundaryIntegral_eq_zeta {a b A B x δ : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (hA : 0 < A) (hx : 0 < x) (hshift : 0 < A + δ)
    (hboundary : ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0) :
    boundaryIntegral (xiIntegrand x δ) a b A B =
      boundaryIntegral (integrand x δ) a b A B := by
  have hxi : EdgesIntegrable (xiIntegrand x δ) a b A B :=
    edgesIntegrable_of_continuousAt hab hAB (fun z hz =>
      (xi_integrand_analyticAt hx (by linarith [hz.1.2.1])
        (by linarith [hz.1.2.1]) (hboundary z hz)).continuousAt)
  have hzeta : EdgesIntegrable (integrand x δ) a b A B :=
    edgesIntegrable_of_continuousAt hab hAB (fun z hz =>
      (zeta_integrand_analyticAt hx (by linarith [hz.1.2.1])
        (by linarith [hz.1.2.1]) (hboundary z hz)).continuousAt)
  have he : boundaryIntegral (fun z => xiIntegrand x δ z - integrand x δ z) a b A B =
      boundaryIntegral (correction x δ) a b A B := by
    apply integral_congr hab hAB
    intro z hz
    have him : z.im ≠ 0 := ne_of_gt (hA.trans_le hz.1.2.1)
    simp only [xiIntegrand, integrand, correction, TwistedZerosXiFactor.xi_logDeriv him (hboundary z hz)]
    ring
  rw [integral_sub hxi hzeta, correction_boundary_zero hab hAB hA hx hshift] at he
  exact sub_eq_zero.mp he

theorem rectangle {a b A B x δ : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A) (hx : 0 < x) (hshift : 0 < A + δ)
    (hboundary : ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    boundaryIntegral (xiIntegrand x δ) a b A B = (2 * Real.pi * Complex.I) * zeroSum Z x δ := by
  rw [boundaryIntegral_eq_zeta hab hAB hA hx hshift hboundary]
  exact TwistedZerosWeight.rectangle hab hAB ha hb hA hx hshift hboundary Z hZ

theorem normalized_rectangle {a b A B x δ : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A) (hx : 0 < x) (hshift : 0 < A + δ)
    (hboundary : ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    zeroSum Z x δ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      boundaryIntegral (xiIntegrand x δ) a b A B := by
  rw [boundaryIntegral_eq_zeta hab hAB hA hx hshift hboundary]
  exact TwistedZerosWeight.normalized_rectangle hab hAB ha hb hA hx hshift hboundary Z hZ

theorem reflected_integrand (x δ : ℝ) (z : ℂ) :
    xiIntegrand x δ z = -(weight x δ z * logDeriv xi (1 - z)) := by
  rw [logDeriv_reflection]
  unfold xiIntegrand
  ring

theorem reflected_left (a A B x δ : ℝ) :
    -(2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B, xiIntegrand x δ ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B, weight x δ ((a : ℂ) + (t : ℂ) * Complex.I) *
        logDeriv xi (1 - ((a : ℂ) + (t : ℂ) * Complex.I))) := by
  simp_rw [reflected_integrand]
  rw [intervalIntegral.integral_neg]
  ring

theorem paper_reflection_point (T t : ℝ) :
    1 - ((TwistedZerosGoodContour.leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) =
      (paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [TwistedZerosGoodContour.leftAbscissa, paperVerticalRealPart]
  ring

theorem paper_reflected_left (T A B x δ : ℝ) :
    -(2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B, xiIntegrand x δ
        ((TwistedZerosGoodContour.leftAbscissa T : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B, weight x δ
        ((TwistedZerosGoodContour.leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv xi ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)) := by
  rw [reflected_left]
  simp_rw [paper_reflection_point]

end HardyNearZeros.TwistedZerosXiContour
end
end

/-! ## HardyNearZeros.TwistedZerosXiHorizontal -/
section



/-! Quantitative bounds for the manuscript's two literal xi horizontal sides.
The Gamma correction is derived from C02, and the literal weight from C03.
The zeta log bound and nonvanishing are explicit inputs, supplied by good heights. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosXiHorizontal
open TwistedZerosXi TwistedZerosWeight TwistedZerosXiContour TwistedZerosGoodContour
open HardySupport.RectangleKernel

def horizontal (T x δ y : ℝ) : ℂ :=
  ∫ σ in leftAbscissa T..paperVerticalRealPart T,
    xiIntegrand x δ ((σ : ℂ) + (y : ℂ) * Complex.I)

def rightContribution (T x δ A B : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B,
    xiIntegrand x δ ((paperVerticalRealPart T : ℂ) + (t : ℂ) * Complex.I))

def verticalContribution (T x δ A B : ℝ) : ℂ :=
  rightContribution T x δ A B - (2 * Real.pi : ℂ)⁻¹ *
    (∫ t in A..B, xiIntegrand x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I))

theorem normalized_decomposition (T x δ A B : ℝ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        boundaryIntegral (xiIntegrand x δ) (leftAbscissa T) (paperVerticalRealPart T) A B =
      verticalContribution T x δ A B +
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * (horizontal T x δ A - horizontal T x δ B) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold boundaryIntegral horizontal verticalContribution rightContribution
  field_simp [hp, Complex.I_ne_zero]
  ring

theorem exists_horizontal_bound : ∃ H : ℝ, 0 < H ∧ ∀ D T x δ y : ℝ,
    0 ≤ D → 1000 ≤ T → 1 / (50 * T) ≤ x → x ≤ T / 50 →
    |δ| ≤ 1 / Real.log T → T / 3 ≤ y → y ≤ 11 * T →
    (∀ σ : ℝ, leftAbscissa T ≤ σ → σ ≤ paperVerticalRealPart T →
      riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0) →
    (∀ σ : ℝ, |σ| ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D * (Real.log T) ^ 2) →
      ‖horizontal T x δ y‖ ≤ H * (D + 1) * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨K, hK, hgamma⟩ := TwistedZerosGammaBounds.exists_factor_logDeriv_bound
  obtain ⟨W, hW, hweight⟩ := TwistedZerosContourWeight.exists_weight_bound
  refine ⟨3 * W * (K + 1), by positivity, ?_⟩
  intro D T x δ y hD hT hx hxT hδ hylo hyhi hn hzeta
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hInv : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hlog
  have hab := (abscissae (show 0 < Real.log T by linarith)).2.2
  have hpoint : ∀ σ ∈ Set.uIoc (leftAbscissa T) (paperVerticalRealPart T),
      ‖xiIntegrand x δ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        W * Real.sqrt T * ((D + K) * (Real.log T) ^ 2) := by
    intro σ hσ
    rw [Set.uIoc_of_le hab] at hσ
    obtain ⟨hσabs, hσshift⟩ := TwistedZerosContourWeight.strip_bounds hT hσ.1.le hσ.2
    have hσlo : -1 ≤ σ := by linarith
    have hσhi : σ ≤ 2 := (abs_le.mp hσabs).2
    have hsrelo : -1 ≤ ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simpa using hσlo
    have hsrehi : ((σ : ℂ) + (y : ℂ) * Complex.I).re ≤ 2 := by simpa using hσhi
    have hsim : 0 < ((σ : ℂ) + (y : ℂ) * Complex.I).im := by simp; linarith
    have hg := hgamma T ((σ : ℂ) + (y : ℂ) * Complex.I) hT hsrelo hsrehi
      (by simpa using hylo) (by simpa using hyhi)
    have hz := hzeta σ hσabs
    have hxi := norm_add_le
      (logDeriv TwistedZerosXiFactor.factor ((σ : ℂ) + (y : ℂ) * Complex.I))
      (logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I))
    rw [← TwistedZerosXiFactor.xi_logDeriv hsim.ne' (hn σ hσ.1.le hσ.2)] at hxi
    have hlog2 : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
    have hscale := mul_le_mul_of_nonneg_left hlog2 hK.le
    have hld : ‖logDeriv xi ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (D + K) * (Real.log T) ^ 2 := by
      nlinarith only [hxi, hg, hz, hscale]
    have hw := hweight T x δ ((σ : ℂ) + (y : ℂ) * Complex.I) hT hx hxT hδ
      (by simpa using hσ.1.le) (by simpa using hσ.2)
      (by simpa using hylo) (by simpa using hyhi)
    rw [xiIntegrand, norm_mul]
    exact mul_le_mul hw hld (norm_nonneg _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  have hwidth := mul_le_mul_of_nonneg_left (TwistedZerosContourWeight.width_le hT)
    (show 0 ≤ W * Real.sqrt T * ((D + K) * (Real.log T) ^ 2) by positivity)
  have hcoeff : D + K ≤ (K + 1) * (D + 1) := by nlinarith [mul_nonneg hK.le hD]
  have hcoeff' := mul_le_mul_of_nonneg_left hcoeff
    (show 0 ≤ 3 * W * Real.sqrt T * (Real.log T) ^ 2 by positivity)
  exact hi.trans (by nlinarith only [hwidth, hcoeff'])

theorem contour_error_bound {K T x δ A B : ℝ}
    (hA : ‖horizontal T x δ A‖ ≤ K * Real.sqrt T * (Real.log T) ^ 2)
    (hB : ‖horizontal T x δ B‖ ≤ K * Real.sqrt T * (Real.log T) ^ 2) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        boundaryIntegral (xiIntegrand x δ) (leftAbscissa T) (paperVerticalRealPart T) A B -
      verticalContribution T x δ A B‖ ≤ 2 * K * Real.sqrt T * (Real.log T) ^ 2 := by
  rw [normalized_decomposition, add_sub_cancel_left, norm_mul]
  have hm := mul_le_mul_of_nonneg_right TwistedZerosHorizontal.normalizer_norm_le_one
    (norm_nonneg (horizontal T x δ A - horizontal T x δ B))
  have hs := norm_sub_le (horizontal T x δ A) (horizontal T x δ B)
  nlinarith only [hm, hs, hA, hB]

end HardyNearZeros.TwistedZerosXiHorizontal
end
end

/-! ## HardyNearZeros.TwistedZerosXiVertical -/
section



/-! The actual left xi integral with its explicit Gamma logarithm retained.
C02 controls its logarithmic-derivative replacement, and C03 controls the
literal weight. No chi-main or nonstationary approximation is assumed. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosXiVertical
open TwistedZerosXi TwistedZerosWeight TwistedZerosXiContour TwistedZerosGoodContour

def model (s : ℂ) : ℂ := logDeriv riemannZeta s + Complex.log (s / 2) / 2 -
  Complex.log (Real.pi : ℂ) / 2

def leftModel (T x δ A B : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B,
    weight x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
      model ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I))

theorem model_analyticAt {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ model s := by
  have hs1 : s ≠ 1 := by intro he; simp [he] at hs
  have hζ := ZetaLocalMultiplicity.analyticOn_compl_one s (by simpa using hs1)
  have hhalf : AnalyticAt ℂ (fun z : ℂ => z / 2) s :=
    analyticAt_id.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)
  have hslit : s / 2 ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.div_ofNat_re]
    linarith)
  exact ((hζ.deriv.div hζ (riemannZeta_ne_zero_of_one_lt_re hs)).add
    ((hhalf.clog hslit).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0))).sub analyticAt_const

theorem exists_remainder_bound : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∀ s : ℂ,
    1000 ≤ T → 1 < s.re → T / 3 ≤ |s.im| →
      ‖logDeriv xi s - model s‖ ≤ K / T := by
  obtain ⟨K, hK, hb⟩ := TwistedZerosXiEstimate.expansion
  refine ⟨3 * K, by positivity, ?_⟩
  intro T s hT hs him
  have hT0 : 0 < T := by linarith
  have hn : T / 3 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  have hh := hb s (by linarith) (by linarith) (riemannZeta_ne_zero_of_one_lt_re hs)
  have he : logDeriv xi s - model s = logDeriv xi s - logDeriv riemannZeta s -
      Complex.log (s / 2) / 2 + Complex.log (Real.pi : ℂ) / 2 := by unfold model; ring
  rw [he]
  calc
    _ ≤ K / ‖s‖ := hh
    _ ≤ K / (T / 3) := div_le_div_of_nonneg_left hK.le (by positivity) hn
    _ = _ := by ring

theorem reflected_weight_integrable {F : ℂ → ℂ} {T x δ A B : ℝ} (hT : 1000 ≤ T) (hx : 0 < x)
    (hA : T / 3 ≤ A) (hAB : A ≤ B) (hδ : |δ| ≤ 1 / Real.log T) :
    (∀ t ∈ Set.uIcc A B, ContinuousAt F ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)) →
      IntervalIntegrable (fun t : ℝ =>
      weight x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
        F ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)) volume A B := by
  intro hF
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hAB] at ht
  have htshift : 0 < t + δ := by linarith [ht.1, (abs_le.mp hd1).1]
  have hw := (analyticAt_weight hx (z := (leftAbscissa T : ℂ) + (t : ℂ) * Complex.I)
    (by simpa using htshift)).continuousAt
  have hm := hF t (by simpa only [Set.uIcc_of_le hAB] using ht)
  have hwline : ContinuousAt (fun u : ℝ => weight x δ
      ((leftAbscissa T : ℂ) + (u : ℂ) * Complex.I)) t :=
    ContinuousAt.comp (g := weight x δ) (f := fun u : ℝ =>
      (leftAbscissa T : ℂ) + (u : ℂ) * Complex.I) hw (by fun_prop)
  have hmline : ContinuousAt (fun u : ℝ => F
      ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)) t :=
    ContinuousAt.comp (g := F) (f := fun u : ℝ =>
      (paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I) hm (by fun_prop)
  exact (hwline.mul hmline).continuousWithinAt

theorem left_model_integrable {T x δ A B : ℝ} (hT : 1000 ≤ T) (hx : 0 < x)
    (hA : T / 3 ≤ A) (hAB : A ≤ B) (hδ : |δ| ≤ 1 / Real.log T) :
    IntervalIntegrable (fun t : ℝ =>
      weight x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
        model ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)) volume A B := by
  apply reflected_weight_integrable hT hx hA hAB hδ
  intro t ht
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  exact (model_analyticAt (s := (paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)
    (by simpa using hc)).continuousAt

theorem left_reflected_integrable {T x δ A B : ℝ} (hT : 1000 ≤ T) (hx : 0 < x)
    (hA : T / 3 ≤ A) (hAB : A ≤ B) (hδ : |δ| ≤ 1 / Real.log T) :
    IntervalIntegrable (fun t : ℝ =>
      weight x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
        logDeriv xi ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)) volume A B := by
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  apply reflected_weight_integrable hT hx hA hAB hδ
  intro t ht
  rw [Set.uIcc_of_le hAB] at ht
  have htpos : 0 < t := by linarith [ht.1]
  have hsre : 1 < ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hc
  have hsim : ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I).im ≠ 0 := by
    simpa using neg_ne_zero.mpr htpos.ne'
  have hn := (TwistedZerosXiFactor.xi_ne_zero_iff hsim).mpr
    (riemannZeta_ne_zero_of_one_lt_re hsre)
  have ha := differentiable_xi.analyticAt ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I)
  exact (ha.deriv.div ha hn).continuousAt

theorem exists_left_expansion : ∃ C : ℝ, 0 < C ∧ ∀ T A B x δ : ℝ,
    1000 ≤ T → T / 3 ≤ A → A ≤ B → B ≤ 11 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖-(2 * Real.pi : ℂ)⁻¹ * (∫ t in A..B, xiIntegrand x δ
          ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I)) - leftModel T x δ A B‖ ≤
        C * Real.sqrt T := by
  obtain ⟨K, hK, hb⟩ := exists_remainder_bound
  obtain ⟨W, hW, hw⟩ := TwistedZerosContourWeight.exists_weight_bound
  refine ⟨11 * W * K, by positivity, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  have haxes := abscissae (show 0 < Real.log T from Real.log_pos (by linarith))
  have hnorm : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    simpa only [norm_inv, norm_mul, Complex.norm_I, mul_one] using
      TwistedZerosHorizontal.normalizer_norm_le_one
  have hbound : ∀ t ∈ Set.uIoc A B,
      ‖weight x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
        (logDeriv xi ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I) -
          model ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I))‖ ≤
            W * Real.sqrt T * (K / T) := by
    intro t ht
    rw [Set.uIoc_of_le hAB] at ht
    have htpos : 0 < t := by linarith [ht.1]
    have hweight := hw T x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I)
      hT hx hxT hδ (by simp) (by simpa using haxes.2.2)
      (by simpa using hA.trans ht.1.le) (by simpa using ht.2.trans hB)
    have hrem := hb T ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I) hT
      (by simpa using hc) (by simpa [abs_of_pos htpos] using hA.trans ht.1.le)
    rw [norm_mul]
    exact mul_le_mul hweight hrem (norm_nonneg _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hi
  have hlength : B - A ≤ 11 * T := by linarith
  have hl := mul_le_mul_of_nonneg_left hlength
    (show 0 ≤ W * Real.sqrt T * (K / T) by positivity)
  have hi' : ‖∫ t in A..B, weight x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I) *
      (logDeriv xi ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I) -
        model ((paperVerticalRealPart T : ℂ) - (t : ℂ) * Complex.I))‖ ≤
          (11 * W * K) * Real.sqrt T := by
    apply hi.trans (hl.trans_eq ?_)
    field_simp [hT0.ne']
  rw [paper_reflected_left]
  unfold leftModel
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (left_reflected_integrable hT hx0 hA hAB hδ) (left_model_integrable hT hx0 hA hAB hδ)]
  simp_rw [← mul_sub]
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans (by simpa using hi')

end HardyNearZeros.TwistedZerosXiVertical
end
end

/-! ## HardyNearZeros.TwistedZerosModelBounds -/
section



/-! A pure uniform bound for the explicit zeta-plus-logarithm model.
The already checked Chebyshev/Dirichlet-mass estimate supplies zeta'/zeta;
no classical admission or hypothesis on zeros is used. -/
noncomputable section
open Filter
namespace HardyNearZeros.TwistedZerosModelBounds
open TwistedZerosXiVertical

theorem half_log_norm_bound {T : ℝ} {s : ℂ} (hT : 1000 ≤ T)
    (hrelo : 1 ≤ s.re) (hrehi : s.re ≤ 2)
    (himlo : T / 3 ≤ |s.im|) (himhi : |s.im| ≤ 11 * T) :
    ‖Complex.log (s / 2)‖ ≤ 2 * Real.log T + Real.pi := by
  have hT0 : 0 < T := by linarith
  have hlo := Complex.abs_im_le_norm (s / 2)
  rw [Complex.div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlo
  have hnormlo : 2 ≤ ‖s / 2‖ := by linarith
  have hhi := Complex.norm_le_abs_re_add_abs_im (s / 2)
  rw [Complex.div_ofNat_re, Complex.div_ofNat_im,
    abs_of_nonneg (by linarith : 0 ≤ s.re / 2), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hhi
  have hh := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ T by linarith) hT0.le
  have hnormhi : ‖s / 2‖ ≤ T ^ 2 := by nlinarith only [hhi, hrehi, himhi, hh, hT]
  have hlog0 : 0 ≤ Real.log ‖s / 2‖ := Real.log_nonneg (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < ‖s / 2‖) hnormhi
  rw [Real.log_pow] at hlog
  have hn := Complex.norm_le_abs_re_add_abs_im (Complex.log (s / 2))
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg hlog0] at hn
  exact hn.trans (by nlinarith only [hlog, Complex.abs_arg_le_pi (s / 2)])

theorem exists_model_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T : ℝ, ∀ s : ℂ, T0 ≤ T → s.re = paperVerticalRealPart T →
      T / 3 ≤ |s.im| → |s.im| ≤ 11 * T → ‖model s‖ ≤ C * Real.log T := by
  obtain ⟨T1, hmass⟩ := eventually_atTop.mp eventually_mangoldtDirichletMass_le_log
  refine ⟨2 * mangoldtChebyshevConstant + ‖Complex.log (Real.pi : ℂ)‖ + 4,
    by have := mangoldtChebyshevConstant_pos; positivity,
    max 1000 T1, le_max_left _ _, ?_⟩
  intro T s hT hs himlo himhi
  have hTlarge : 1000 ≤ T := (le_max_left _ _).trans hT
  have hlogT : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  have hc2 : paperVerticalRealPart T ≤ 2 := by
    have hh : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hlogT
    unfold paperVerticalRealPart
    linarith
  have hz := norm_zetaLogDerivative_le_mass (s := s) (by rwa [hs])
  rw [hs] at hz
  have hm := (hmass T ((le_max_right _ _).trans hT)).2
  change mangoldtDirichletMass (paperVerticalRealPart T) ≤ _ at hm
  have hζ : ‖logDeriv riemannZeta s‖ ≤ (2 * mangoldtChebyshevConstant) * Real.log T := hz.trans hm
  have hl := half_log_norm_bound hTlarge (by rw [hs]; linarith) (by rwa [hs]) himlo himhi
  have hnorm := (norm_sub_le (logDeriv riemannZeta s + Complex.log (s / 2) / 2)
    (Complex.log (Real.pi : ℂ) / 2)).trans
      (add_le_add_right (norm_add_le _ _) _)
  simp only [norm_div, Complex.norm_ofNat] at hnorm
  have hscale := mul_le_mul_of_nonneg_left hlogT
    (show 0 ≤ ‖Complex.log (Real.pi : ℂ)‖ + 3 by positivity)
  unfold model
  nlinarith only [hnorm, hζ, hl, hscale, norm_nonneg (Complex.log (Real.pi : ℂ)), Real.pi_lt_four]

end HardyNearZeros.TwistedZerosModelBounds
end
end

/-! ## HardyNearZeros.TwistedZerosXiReduction -/
section



/-! The selected literal xi vertical integrals now approximate the original
zero sum, with both horizontal sides and endpoint transfers accounted for.
The left xi-log replacement is then connected to that actual zero sum. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosXiReduction
open TwistedZerosWeight TwistedZerosGoodContour TwistedZerosXiHorizontal
open HardySupport.RectangleBoundary

theorem exists_vertical_reduction : ∃ K : ℝ, 0 < K ∧ ∀ T A B x δ : ℝ,
    1000 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      T / 3 ≤ A' ∧ A' ≤ B' ∧ B' ≤ 11 * T ∧
      (∀ z ∈ boundary (leftAbscissa T) (paperVerticalRealPart T) A' B', riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ - verticalContribution T x δ A' B'‖ ≤
          K * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨E, hE, hendpoint⟩ := TwistedZerosEndpoint.exists_interval_difference_bound
  obtain ⟨D, hD, hgood⟩ := exists_good_heights
  obtain ⟨H, hH, hhorizontal⟩ := exists_horizontal_bound
  refine ⟨E + 2 * H * (D + 1), by positivity, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hT100 : 100 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hδ1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  have haxes := abscissae (show 0 < Real.log T by linarith)
  obtain ⟨A', B', hA', hB', hAp, hAB', hboundary, hderiv⟩ :=
    hgood T A B hT100 hA hAB hB
  have hAlo : T / 3 ≤ A' := by linarith [(abs_le.mp hA').1]
  have hAhi : A' ≤ 11 * T := by linarith [(abs_le.mp hA').2]
  have hBlo : T / 3 ≤ B' := by linarith [(abs_le.mp hB').1]
  have hBhi : B' ≤ 11 * T := by linarith [(abs_le.mp hB').2]
  have hbottom := hhorizontal D T x δ A' hD.le hT hx hxT hδ hAlo hAhi
    (fun σ hlo hhi => hboundary _ (horizontal_mem_boundary haxes.2.2 hAB'
      ⟨hlo, hhi⟩ (Or.inl rfl))) (fun σ hσ => (hderiv σ hσ).1)
  have htop := hhorizontal D T x δ B' hD.le hT hx hxT hδ hBlo hBhi
    (fun σ hlo hhi => hboundary _ (horizontal_mem_boundary haxes.2.2 hAB'
      ⟨hlo, hhi⟩ (Or.inr rfl))) (fun σ hσ => (hderiv σ hσ).2)
  have hcontour := contour_error_bound hbottom htop
  refine ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, ?_⟩
  intro Z hZ
  let W := canonicalComplexZeroSample A' B'
  have hW := canonicalComplexZeroSample_complete A' B'
  have he := hendpoint T A B A' B' x δ hT100 hA (by linarith) hB hAB'
    hA' hB' hx0 hxT hδ Z hZ W hW
  have hshift : 0 < A' + δ := by linarith [(abs_le.mp hδ1).1]
  rw [TwistedZerosXiContour.normalized_rectangle haxes.2.2 hAB' haxes.1 haxes.2.1
    hAp hx0 hshift hboundary W hW] at he
  have hlog2 : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have hlarge := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ E * Real.sqrt T by positivity)
  calc
    _ = ‖(zeroSum Z x δ - (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          HardySupport.RectangleKernel.boundaryIntegral (TwistedZerosXiContour.xiIntegrand x δ)
            (leftAbscissa T) (paperVerticalRealPart T) A' B') +
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          HardySupport.RectangleKernel.boundaryIntegral (TwistedZerosXiContour.xiIntegrand x δ)
            (leftAbscissa T) (paperVerticalRealPart T) A' B' -
          verticalContribution T x δ A' B')‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hcontour)
    _ ≤ _ := by nlinarith only [hlarge]

theorem exists_model_reduction : ∃ K : ℝ, 0 < K ∧ ∀ T A B x δ : ℝ,
    1000 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      T / 3 ≤ A' ∧ A' ≤ B' ∧ B' ≤ 11 * T ∧
      (∀ z ∈ boundary (leftAbscissa T) (paperVerticalRealPart T) A' B', riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ - (rightContribution T x δ A' B' +
          TwistedZerosXiVertical.leftModel T x δ A' B')‖ ≤
            K * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨E, hE, hreduce⟩ := exists_vertical_reduction
  obtain ⟨L, hL, hleft⟩ := TwistedZerosXiVertical.exists_left_expansion
  refine ⟨E + L, by positivity, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  obtain ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, hsum⟩ :=
    hreduce T A B x δ hT hA hAB hB hx hxT hδ
  have hl := hleft T A' B' x δ hT hAlo hAB' hBhi hx hxT hδ
  have he : verticalContribution T x δ A' B' - (rightContribution T x δ A' B' +
      TwistedZerosXiVertical.leftModel T x δ A' B') =
        -(2 * Real.pi : ℂ)⁻¹ * (∫ t in A'..B', TwistedZerosXiContour.xiIntegrand x δ
          ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I)) -
            TwistedZerosXiVertical.leftModel T x δ A' B' := by
    unfold verticalContribution
    ring
  have hmodel : ‖verticalContribution T x δ A' B' - (rightContribution T x δ A' B' +
      TwistedZerosXiVertical.leftModel T x δ A' B')‖ ≤ L * Real.sqrt T := by rwa [he]
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hlarge := mul_le_mul_of_nonneg_left (show 1 ≤ (Real.log T) ^ 2 by nlinarith)
    (show 0 ≤ L * Real.sqrt T by positivity)
  refine ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, ?_⟩
  intro Z hZ
  calc
    _ = ‖(zeroSum Z x δ - verticalContribution T x δ A' B') +
        (verticalContribution T x δ A' B' - (rightContribution T x δ A' B' +
          TwistedZerosXiVertical.leftModel T x δ A' B'))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hsum Z hZ) hmodel)
    _ ≤ _ := by nlinarith only [hlarge]

end HardyNearZeros.TwistedZerosXiReduction
end
end

/-! ## HardyNearZeros.TwistedZerosChiReplacement -/
section




/-! The actual left model with chi replaced by its C03 main term.
The phase and the shift of both integration endpoints are identified exactly. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosChiReplacement
open TwistedZerosWeight TwistedZerosGoodContour TwistedZerosChiMain TwistedZerosXiVertical

def mainLeftModel (T x δ A B : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (∫ u in A..B, mainWeight (leftAbscissa T) x (u + δ) *
    model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I))

def expandedLeftModel (T x δ A B : ℝ) : ℂ :=
  paperLeftPrefactor T x * (∫ t in A..B,
    ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
      model ((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I))

theorem main_left_integrable {T x δ A B : ℝ} (hT : 1000 ≤ T) (hx : 0 < x)
    (hA : T / 3 ≤ A) (hAB : A ≤ B) (hδ : |δ| ≤ 1 / Real.log T) :
    IntervalIntegrable (fun u : ℝ => mainWeight (leftAbscissa T) x (u + δ) *
      model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)) volume A B := by
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  have hc : 1 < paperVerticalRealPart T := paperVerticalRealPart_gt_one (by linarith)
  apply ContinuousOn.intervalIntegrable
  intro u hu
  rw [Set.uIcc_of_le hAB] at hu
  have hshift : 0 < u + δ := by linarith [hu.1, (abs_le.mp hd1).1]
  have hm := mainWeight_continuousAt hx hshift (leftAbscissa T)
  have hwline : ContinuousAt (fun v : ℝ => mainWeight (leftAbscissa T) x (v + δ)) u :=
    ContinuousAt.comp (g := mainWeight (leftAbscissa T) x) (f := fun v : ℝ => v + δ) hm (by fun_prop)
  have hl := (model_analyticAt (s := (paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)
    (by simpa using hc)).continuousAt
  have hlline : ContinuousAt (fun v : ℝ => model
      ((paperVerticalRealPart T : ℂ) - (v : ℂ) * Complex.I)) u :=
    ContinuousAt.comp (g := model) (f := fun v : ℝ =>
      (paperVerticalRealPart T : ℂ) - (v : ℂ) * Complex.I) hl (by fun_prop)
  exact (hwline.mul hlline).continuousWithinAt

theorem main_left_eq_expanded {T x δ A B : ℝ} (hx : 0 < x) (hAB : A ≤ B) (hshift : 0 < A + δ) :
    mainLeftModel T x δ A B = expandedLeftModel T x δ (A + δ) (B + δ) := by
  let C : ℂ := Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
    (x : ℂ) ^ (leftAbscissa T : ℂ)
  let f : ℝ → ℂ := fun t => ContourSeries.kernel (1 / 2 + 1 / Real.log T) x t *
    model ((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I)
  have hcoeff : (2 * Real.pi : ℂ)⁻¹ * C = paperLeftPrefactor T x := by
    have he : (Real.pi / 4 : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I / 4 := by ring
    dsimp [C, paperLeftPrefactor, leftAbscissa]
    rw [neg_div, he]
    ring
  have hα : (1 / 2 : ℝ) - leftAbscissa T = 1 / 2 + 1 / Real.log T := by
    unfold leftAbscissa
    ring
  have hi : (∫ u in A..B, mainWeight (leftAbscissa T) x (u + δ) *
      model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)) = C * (∫ u in A..B, f (u + δ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hAB] at hu
    have ht : 0 < u + δ := by linarith [hu.1]
    have he : (paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I =
        (paperVerticalRealPart T : ℂ) + ((δ - (u + δ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only
    rw [mainWeight_eq_kernel hx ht (leftAbscissa T), hα, he]
    dsimp [C, f]
    ring
  unfold mainLeftModel expandedLeftModel
  rw [hi, ← mul_assoc, hcoeff, intervalIntegral.integral_comp_add_right f δ]

theorem exists_left_chi_replacement : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 3 ≤ A → A ≤ B → B ≤ 11 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖leftModel T x δ A B - expandedLeftModel T x δ (A + δ) (B + δ)‖ ≤
        C * Real.sqrt T * Real.log T := by
  obtain ⟨E, hE, herror⟩ := exists_weight_error
  obtain ⟨M, hM, T0, hT0, hmodel⟩ := TwistedZerosModelBounds.exists_model_bound
  refine ⟨11 * E * M, by positivity, T0, hT0, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := hT0.trans hT
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  have hshift : 0 < A + δ := by linarith [(abs_le.mp hd1).1]
  have haxes := abscissae (show 0 < Real.log T by linarith)
  have hbound : ∀ u ∈ Set.uIoc A B,
      ‖(weight x δ ((leftAbscissa T : ℂ) + (u : ℂ) * Complex.I) -
        mainWeight (leftAbscissa T) x (u + δ)) *
          model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)‖ ≤
            (E * Real.sqrt T / T) * (M * Real.log T) := by
    intro u hu
    rw [Set.uIoc_of_le hAB] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hw := herror T x δ ((leftAbscissa T : ℂ) + (u : ℂ) * Complex.I)
      hTlarge hx hxT hδ (by simp) (by simpa using haxes.2.2)
      (by simpa using hA.trans hu.1.le) (by simpa using hu.2.trans hB)
    have hw' : ‖weight x δ ((leftAbscissa T : ℂ) + (u : ℂ) * Complex.I) -
        mainWeight (leftAbscissa T) x (u + δ)‖ ≤ E * Real.sqrt T / T := by simpa using hw
    have hm := hmodel T ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I) hT (by simp)
      (by simpa [abs_of_pos hu0] using hA.trans hu.1.le)
      (by simpa [abs_of_pos hu0] using hu.2.trans hB)
    rw [norm_mul]
    exact mul_le_mul hw' hm (norm_nonneg _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hi
  have hl := mul_le_mul_of_nonneg_left (show B - A ≤ 11 * T by linarith)
    (show 0 ≤ (E * Real.sqrt T / T) * (M * Real.log T) by positivity)
  have hi' : ‖∫ u in A..B,
      (weight x δ ((leftAbscissa T : ℂ) + (u : ℂ) * Complex.I) -
        mainWeight (leftAbscissa T) x (u + δ)) *
          model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)‖ ≤
            (11 * E * M) * Real.sqrt T * Real.log T := by
    apply hi.trans (hl.trans_eq ?_)
    field_simp [hTpos.ne']
  rw [← main_left_eq_expanded hx0 hAB hshift]
  unfold leftModel mainLeftModel
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (left_model_integrable hTlarge hx0 hA hAB hδ) (main_left_integrable hTlarge hx0 hA hAB hδ)]
  simp_rw [← sub_mul]
  rw [norm_mul]
  have hnorm : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    simpa only [norm_inv, norm_mul, Complex.norm_I, mul_one] using
      TwistedZerosHorizontal.normalizer_norm_le_one
  exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans (by simpa using hi')

theorem exists_chi_expanded_reduction : ∃ K : ℝ, 0 < K ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      T / 3 ≤ A' ∧ A' ≤ B' ∧ B' ≤ 11 * T ∧
      (∀ z ∈ HardySupport.RectangleBoundary.boundary (leftAbscissa T) (paperVerticalRealPart T) A' B',
        riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ - (TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
          expandedLeftModel T x δ (A' + δ) (B' + δ))‖ ≤ K * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨E, hE, hreduce⟩ := TwistedZerosXiReduction.exists_model_reduction
  obtain ⟨L, hL, T0, hT0, hchi⟩ := exists_left_chi_replacement
  refine ⟨E + L, by positivity, T0, hT0, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := hT0.trans hT
  obtain ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, hsum⟩ :=
    hreduce T A B x δ hTlarge hA hAB hB hx hxT hδ
  have hc := hchi T A' B' x δ hT hAlo hAB' hBhi hx hxT hδ
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hlarge := mul_le_mul_of_nonneg_left (show Real.log T ≤ (Real.log T) ^ 2 by nlinarith)
    (show 0 ≤ L * Real.sqrt T by positivity)
  refine ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, ?_⟩
  intro Z hZ
  have he : ‖(TwistedZerosXiHorizontal.rightContribution T x δ A' B' + leftModel T x δ A' B') -
      (TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
        expandedLeftModel T x δ (A' + δ) (B' + δ))‖ ≤ L * Real.sqrt T * Real.log T := by
    simpa only [add_sub_add_left_eq_sub] using hc
  calc
    _ = ‖(zeroSum Z x δ - (TwistedZerosXiHorizontal.rightContribution T x δ A' B' + leftModel T x δ A' B')) +
        ((TwistedZerosXiHorizontal.rightContribution T x δ A' B' + leftModel T x δ A' B') -
          (TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
            expandedLeftModel T x δ (A' + δ) (B' + δ)))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hsum Z hZ) he)
    _ ≤ _ := by nlinarith only [hlarge]

end HardyNearZeros.TwistedZerosChiReplacement
end
end

/-! ## HardyNearZeros.TwistedZerosEndpointRestore -/
section


/-! Restore the expanded left integration endpoints before stationary phase.
The short-interval bound is pure: it uses the explicit main weight and the
already checked Chebyshev bound for the actual model. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosEndpointRestore
open TwistedZerosGoodContour TwistedZerosChiMain TwistedZerosXiVertical TwistedZerosChiReplacement

theorem main_left_difference_bound {T x δ D U V W X : ℝ}
    (hT : 1000 ≤ T) (hx : 1 / (50 * T) ≤ x) (hxT : x ≤ T / 50)
    (hδ : |δ| ≤ 1 / Real.log T)
    (hmodel : ∀ u ∈ Set.Icc (T / 3) (11 * T),
      ‖model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)‖ ≤ D * Real.log T)
    (hU : U ∈ Set.Icc (T / 3) (11 * T)) (hV : V ∈ Set.Icc (T / 3) (11 * T))
    (hW : W ∈ Set.Icc (T / 3) (11 * T)) (hX : X ∈ Set.Icc (T / 3) (11 * T)) :
    ‖mainLeftModel T x δ U V - mainLeftModel T x δ W X‖ ≤
      mainWeightConstant * D * Real.sqrt T * Real.log T * (|U - W| + |V - X|) := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hab : T / 3 ≤ 11 * T := by linarith
  let F : ℝ → ℂ := fun u => mainWeight (leftAbscissa T) x (u + δ) *
    model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)
  let R : ℝ := mainWeightConstant * D * Real.sqrt T * Real.log T
  have hwhole : IntervalIntegrable F volume (T / 3) (11 * T) :=
    main_left_integrable hT hx0 le_rfl hab hδ
  have hint : ∀ Y Z : ℝ, Y ∈ Set.Icc (T / 3) (11 * T) → Z ∈ Set.Icc (T / 3) (11 * T) →
      IntervalIntegrable F volume Y Z := by
    intro Y Z hY hZ
    apply hwhole.mono_set
    simpa only [Set.uIcc_of_le hab] using Set.uIcc_subset_Icc hY hZ
  have hpoint : ∀ u ∈ Set.Icc (T / 3) (11 * T), ‖F u‖ ≤ R := by
    intro u hu
    have hw := mainWeight_bound hT hx hxT hδ (σ := leftAbscissa T) le_rfl hu.1 hu.2
    have hm := hmodel u hu
    dsimp [F, R]
    rw [norm_mul]
    have hh := mul_le_mul hw hm (norm_nonneg _) (by unfold mainWeightConstant; positivity)
    nlinarith only [hh]
  have hnorm : ∀ Y Z : ℝ, Y ∈ Set.Icc (T / 3) (11 * T) → Z ∈ Set.Icc (T / 3) (11 * T) →
      ‖∫ u in Y..Z, F u‖ ≤ R * |Z - Y| := by
    intro Y Z hY hZ
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    exact hpoint u (Set.uIcc_subset_Icc hY hZ (Set.uIoc_subset_uIcc hu))
  have hraw : ‖(∫ u in U..V, F u) - ∫ u in W..X, F u‖ ≤ R * (|U - W| + |V - X|) := by
    rw [intervalIntegral.integral_interval_sub_interval_comm
      (hint U V hU hV) (hint W X hW hX) (hint U W hU hW)]
    calc
      _ ≤ ‖∫ u in U..W, F u‖ + ‖∫ u in V..X, F u‖ := norm_sub_le _ _
      _ ≤ R * |W - U| + R * |X - V| := add_le_add (hnorm U W hU hW) (hnorm V X hV hX)
      _ = _ := by rw [abs_sub_comm W U, abs_sub_comm X V]; ring
  change ‖(2 * Real.pi : ℂ)⁻¹ * (∫ u in U..V, F u) -
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in W..X, F u)‖ ≤ _
  rw [← mul_sub, norm_mul]
  have hc : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    simpa only [norm_inv, norm_mul, Complex.norm_I, mul_one] using
      TwistedZerosHorizontal.normalizer_norm_le_one
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa [R] using hraw)

theorem exists_endpoint_restore : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B A' B' x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T → A' ≤ B' →
    |A' - A| ≤ 1 / 2 → |B' - B| ≤ 1 / 2 →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
      ‖expandedLeftModel T x δ (A' + δ) (B' + δ) - expandedLeftModel T x δ A B‖ ≤
        C * Real.sqrt T * Real.log T := by
  obtain ⟨D, hD, T0, hT0, hmodel⟩ := TwistedZerosModelBounds.exists_model_bound
  refine ⟨3 * mainWeightConstant * D, by unfold mainWeightConstant; positivity, T0, hT0, ?_⟩
  intro T A B A' B' x δ hT hA hAB hB hAB' hA' hB' hx hxT hδ
  have hTlarge : 1000 ≤ T := hT0.trans hT
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hd1
  obtain ⟨hAlo, hAhi⟩ := abs_le.mp hA'
  obtain ⟨hBlo, hBhi⟩ := abs_le.mp hB'
  have hAA : A' ∈ Set.Icc (T / 3) (11 * T) := ⟨by linarith, by linarith⟩
  have hBB : B' ∈ Set.Icc (T / 3) (11 * T) := ⟨by linarith, by linarith⟩
  have hAC : A - δ ∈ Set.Icc (T / 3) (11 * T) := ⟨by linarith, by linarith⟩
  have hBC : B - δ ∈ Set.Icc (T / 3) (11 * T) := ⟨by linarith, by linarith⟩
  have hm : ∀ u ∈ Set.Icc (T / 3) (11 * T),
      ‖model ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I)‖ ≤ D * Real.log T := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact hmodel T ((paperVerticalRealPart T : ℂ) - (u : ℂ) * Complex.I) hT (by simp)
      (by simpa [abs_of_pos hu0] using hu.1) (by simpa [abs_of_pos hu0] using hu.2)
  have hb := main_left_difference_bound hTlarge hx hxT hδ hm hAA hBB hAC hBC
  have hnA : |A' - (A - δ)| ≤ 3 / 2 := by
    rw [show A' - (A - δ) = (A' - A) + δ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hnB : |B' - (B - δ)| ≤ 3 / 2 := by
    rw [show B' - (B - δ) = (B' - B) + δ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have he1 := main_left_eq_expanded (T := T) (x := x) (δ := δ) (A := A') (B := B') hx0 hAB'
    (by linarith [hAA.1] : 0 < A' + δ)
  have he2 := main_left_eq_expanded (T := T) (x := x) (δ := δ) (A := A - δ) (B := B - δ)
    hx0 (by linarith) (by linarith : 0 < A - δ + δ)
  simp only [sub_add_cancel] at he2
  rw [← he1, ← he2]
  have hscale := mul_le_mul_of_nonneg_left (show |A' - (A - δ)| + |B' - (B - δ)| ≤ 3 by linarith)
    (show 0 ≤ mainWeightConstant * D * Real.sqrt T * Real.log T by unfold mainWeightConstant; positivity)
  exact hb.trans (by nlinarith only [hscale])

theorem exists_restored_reduction : ∃ K : ℝ, 0 < K ∧ ∃ T0 : ℝ, 1000 ≤ T0 ∧
    ∀ T A B x δ : ℝ, T0 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      T / 3 ≤ A' ∧ A' ≤ B' ∧ B' ≤ 11 * T ∧
      (∀ z ∈ HardySupport.RectangleBoundary.boundary (leftAbscissa T) (paperVerticalRealPart T) A' B',
        riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖TwistedZerosWeight.zeroSum Z x δ - (TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
          expandedLeftModel T x δ A B)‖ ≤ K * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨E, hE, T1, hT1, hreduce⟩ := exists_chi_expanded_reduction
  obtain ⟨L, hL, T2, hT2, hrestore⟩ := exists_endpoint_restore
  refine ⟨E + L, by positivity, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  have hTlarge : 1000 ≤ T := (hT1.trans (le_max_left _ _)).trans hT
  obtain ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, hsum⟩ :=
    hreduce T A B x δ ((le_max_left _ _).trans hT) hA hAB hB hx hxT hδ
  have hr := hrestore T A B A' B' x δ ((le_max_right _ _).trans hT) hA (by linarith)
    hB hAB' hA' hB' hx hxT hδ
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hlarge := mul_le_mul_of_nonneg_left (show Real.log T ≤ (Real.log T) ^ 2 by nlinarith)
    (show 0 ≤ L * Real.sqrt T by positivity)
  refine ⟨A', B', hA', hB', hAlo, hAB', hBhi, hboundary, ?_⟩
  intro Z hZ
  have he : ‖(TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
      expandedLeftModel T x δ (A' + δ) (B' + δ)) -
        (TwistedZerosXiHorizontal.rightContribution T x δ A' B' + expandedLeftModel T x δ A B)‖ ≤
          L * Real.sqrt T * Real.log T := by simpa only [add_sub_add_left_eq_sub] using hr
  calc
    _ = ‖(TwistedZerosWeight.zeroSum Z x δ - (TwistedZerosXiHorizontal.rightContribution T x δ A' B' +
        expandedLeftModel T x δ (A' + δ) (B' + δ))) +
      ((TwistedZerosXiHorizontal.rightContribution T x δ A' B' + expandedLeftModel T x δ (A' + δ) (B' + δ)) -
        (TwistedZerosXiHorizontal.rightContribution T x δ A' B' + expandedLeftModel T x δ A B))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hsum Z hZ) he)
    _ ≤ _ := by nlinarith only [hlarge]

end HardyNearZeros.TwistedZerosEndpointRestore
end
end

/-! ## HardyNearZeros.TwistedZerosLogApprox -/
section


/-! Pure quantitative logarithm approximation on the reflected left line.
The lower-half-plane branch gives the negative imaginary constant explicitly. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosLogApprox

def coefficient (T δ t : ℝ) : ℂ :=
  Complex.log (((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) / 2) / 2 -
    Complex.log (Real.pi : ℂ) / 2

def mainCoefficient (t : ℝ) : ℂ :=
  ((Real.log (t / (2 * Real.pi)) / 2 : ℝ) : ℂ) - (Real.pi / 4 : ℂ) * Complex.I

theorem log_segment_bound {u v : ℂ} {d : ℝ} (hd : 0 < d)
    (hslit : ∀ r ∈ Set.Icc (0 : ℝ) 1, u + (r : ℂ) * v ∈ Complex.slitPlane)
    (hnorm : ∀ r ∈ Set.Icc (0 : ℝ) 1, d ≤ ‖u + (r : ℂ) * v‖) :
    ‖Complex.log (u + v) - Complex.log u‖ ≤ ‖v‖ / d := by
  have he := HardySupport.RectangleKernel.log_line_integral u v 0 1
    (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hslit)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero] at he
  rw [← he]
  have hb : ∀ r ∈ Set.uIoc (0 : ℝ) 1, ‖(u + (r : ℂ) * v)⁻¹ * v‖ ≤ ‖v‖ / d := by
    intro r hr
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    rw [norm_mul, norm_inv]
    have hh := inv_anti₀ hd (hnorm r ⟨hr.1.le, hr.2⟩)
    have hm := mul_le_mul_of_nonneg_right hh (norm_nonneg v)
    simpa only [div_eq_mul_inv, mul_comm] using hm
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem lower_log_approx {c δ t : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hδ : |δ| ≤ 1) (ht : 4 ≤ t) :
    ‖Complex.log (((c : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) / 2) -
      ((Real.log (t / 2) : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)‖ ≤ 6 / t := by
  have ht0 : 0 < t := by linarith
  let u : ℂ := ((t / 2 : ℝ) : ℂ) * (-Complex.I)
  let v : ℂ := ((c : ℂ) + (δ : ℂ) * Complex.I) / 2
  have him : ∀ r ∈ Set.Icc (0 : ℝ) 1, (u + (r : ℂ) * v).im ≤ -t / 4 := by
    intro r hr
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp hδ).2 hr.1
    have he : (u + (r : ℂ) * v).im = (-t + r * δ) / 2 := by dsimp [u, v]; simp; ring
    rw [he]
    nlinarith [hr.2]
  have hb := log_segment_bound (u := u) (v := v) (d := t / 4) (by positivity)
    (fun r hr => Or.inr (ne_of_lt (lt_of_le_of_lt (him r hr) (by linarith))))
    (fun r hr => by
      have hh := Complex.abs_im_le_norm (u + (r : ℂ) * v)
      rw [abs_of_neg (lt_of_le_of_lt (him r hr) (by linarith))] at hh
      linarith [him r hr])
  have hv : ‖v‖ ≤ 3 / 2 := by
    dsimp [v]
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    have hh := norm_add_le (c : ℂ) ((δ : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg hc0] at hh
    linarith
  have hend : u + v = ((c : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) / 2 := by
    dsimp [u, v]
    push_cast
    ring
  have hlogu : Complex.log u = (Real.log (t / 2) : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
    dsimp [u]
    rw [Complex.log_ofReal_mul (by positivity : 0 < t / 2) (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_neg_I]
    ring
  rw [hend, hlogu] at hb
  have hd := div_le_div_of_nonneg_right hv (show 0 ≤ t / 4 by positivity)
  exact hb.trans (hd.trans_eq (by ring))

theorem coefficient_error {T δ t : ℝ} (hT : 1000 ≤ T) (hδ : |δ| ≤ 1 / Real.log T)
    (ht : T / 2 ≤ t) : ‖coefficient T δ t - mainCoefficient t‖ ≤ 6 / T := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hi : 0 ≤ 1 / Real.log T := by positivity
  have hi1 : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hlog
  have hc0 : 0 ≤ paperVerticalRealPart T := by unfold paperVerticalRealPart; linarith
  have hc2 : paperVerticalRealPart T ≤ 2 := by unfold paperVerticalRealPart; linarith
  have hl := lower_log_approx hc0 hc2 (hδ.trans hi1) (show 4 ≤ t by linarith)
  have hreal : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by field_simp]
    exact Real.log_div (by positivity : t / 2 ≠ 0) Real.pi_pos.ne'
  have he : coefficient T δ t - mainCoefficient t =
      (Complex.log (((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) / 2) -
        ((Real.log (t / 2) : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)) / 2 := by
    unfold coefficient mainCoefficient
    rw [hreal, ← Complex.ofReal_log Real.pi_pos.le]
    push_cast
    ring
  rw [he, norm_div]
  norm_num only [Complex.norm_ofNat]
  have hd := div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 2)
  have hi2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
    (show 0 < T / 2 by positivity) ht
  exact hd.trans (by convert hi2 using 1 <;> ring)

theorem coefficient_continuousAt {T : ℝ} (hT : 1 < T) (δ t : ℝ) :
    ContinuousAt (coefficient T δ) t := by
  have hc := paperVerticalRealPart_gt_one hT
  have hslit : ((paperVerticalRealPart T : ℂ) + ((δ - t : ℝ) : ℂ) * Complex.I) / 2 ∈ Complex.slitPlane :=
    Or.inl (by simp; linarith)
  have hl := (analyticAt_clog hslit).continuousAt
  have hpath : ContinuousAt (fun u : ℝ =>
      ((paperVerticalRealPart T : ℂ) + ((δ - u : ℝ) : ℂ) * Complex.I) / 2) t := by fun_prop
  have hcomp := ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ =>
    ((paperVerticalRealPart T : ℂ) + ((δ - u : ℝ) : ℂ) * Complex.I) / 2) hl hpath
  exact (hcomp.div_const (2 : ℂ)).sub continuousAt_const

end HardyNearZeros.TwistedZerosLogApprox
end
end
