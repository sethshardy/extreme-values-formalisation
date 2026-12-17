import HardyNearZeros.RightContourRegularity
import HardyNearZeros.MertensInterval

/-!
# The full expanded right-contour majorant

Checked in the Zeros Result 2 contour continuation. These statements concern the explicit majorant
printed after the chi expansion, not the original contour integral. Connecting
that contour to this majorant still needs the analytic expansions and the
justified Dirichlet-series interchange.

The final eventually statement takes no assumption on primes, zeta zeros,
GRH, the Mangoldt Dirichlet mass, or the oscillatory integrals.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HardyNearZeros

def rightContourOscillationConstant : Real := 2 / Real.log 2

def rightContourMajorantConstant : Real :=
  Real.exp 1 * rightContourOscillationConstant * (1 + Real.pi / 4) +
    2 * mangoldtChebyshevConstant * rightContourOscillationConstant + 1

/-- Every positive integer in the manuscript's infinite sum occurs once. -/
def rightContourDirichletTerm (T A B x : Real) (n : Nat) : Real :=
  mangoldtDirichletWeight (1 + 1 / Real.log T) n *
    norm (rightContourIntegral A B x ((n + 1 : Nat) : Real)
      (-1 / Real.log T - 1 / 2) 0)

/-- The explicit three-term majorant in manuscript lines 335--336. -/
def rightContourExpandedMajorant (T A B x : Real) : Real :=
  x ^ (1 + 1 / Real.log T) *
      norm (rightContourLogIntegral A B x (-1 / Real.log T - 1 / 2)) +
    x * (∑' n, rightContourDirichletTerm T A B x n) +
    x * T ^ (-(1 / 2 : Real)) * Real.log T

theorem rightContourOscillationConstant_pos : 0 < rightContourOscillationConstant := by
  unfold rightContourOscillationConstant
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem rightContourMajorantConstant_pos : 0 < rightContourMajorantConstant := by
  unfold rightContourMajorantConstant
  have hK := rightContourOscillationConstant_pos
  have hC := mangoldtChebyshevConstant_pos
  positivity

/-- Coarse scalar bounds with a harmless enlarged endpoint range. -/
theorem rightContour_scalar_bounds {T A : Real}
    (hTlarge : 6 * Real.pi * Real.exp 2 <= T)
    (hA : T / 3 <= A) (hAtop : A <= 12 * T) :
    1 <= Real.log T ∧
    0 <= (A / (2 * Real.pi)) ^ (-1 / Real.log T - 1 / 2) ∧
    (A / (2 * Real.pi)) ^ (-1 / Real.log T - 1 / 2) <= 1 ∧
    0 <= Real.log (A / (2 * Real.pi)) ∧
    Real.log (A / (2 * Real.pi)) <= 2 * Real.log T := by
  have he2 : 3 <= Real.exp (2 : Real) := by
    linarith [Real.add_one_le_exp (2 : Real)]
  have hprod := mul_le_mul_of_nonneg_left he2
    (show 0 <= 6 * Real.pi by positivity)
  have hT12 : 12 <= T := by nlinarith [Real.pi_gt_three]
  have hT : 0 < T := by linarith
  have hAp : 0 < A := by linarith
  have hD : 0 < 2 * Real.pi := by positivity
  have hD1 : 1 <= 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hTex : Real.exp (2 : Real) <= T := by
    have hmul := mul_le_mul_of_nonneg_right
      (show (1 : Real) <= 6 * Real.pi by linarith [Real.pi_gt_three])
      (Real.exp_pos (2 : Real)).le
    nlinarith
  have hlogT : 2 <= Real.log T := by
    have h := Real.log_le_log (Real.exp_pos (2 : Real)) hTex
    simpa using h
  have hAex : Real.exp (2 : Real) <= A / (2 * Real.pi) := by
    apply (le_div_iff₀ hD).2
    nlinarith
  have hlogA : 2 <= Real.log (A / (2 * Real.pi)) := by
    have h := Real.log_le_log (Real.exp_pos (2 : Real)) hAex
    simpa using h
  have ha1 : 1 <= A / (2 * Real.pi) := by linarith
  have halpha : -1 / Real.log T - 1 / 2 <= (0 : Real) := by
    have hi : 0 <= 1 / Real.log T := by positivity
    rw [neg_div]
    linarith
  have hAdA : A / (2 * Real.pi) <= A := by
    apply (div_le_iff₀ hD).2
    nlinarith [mul_nonneg hAp.le (sub_nonneg.mpr hD1)]
  have hAdTT : A / (2 * Real.pi) <= T * T := by
    nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hT12)]
  have hupper := Real.log_le_log (div_pos hAp hD) hAdTT
  rw [Real.log_mul hT.ne' hT.ne'] at hupper
  refine ⟨ by linarith, by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos ha1 halpha, by linarith, ?_⟩
  linarith

/-- Uniform elementary integral bounds, independent of the summation index. -/
theorem rightContour_coarse_integral_bounds
    {T A B x l : Real} (hTlarge : 6 * Real.pi * Real.exp 2 <= T)
    (hA : T / 3 <= A) (hAtop : A <= 12 * T) (hAB : A <= B)
    (hx : 0 < x) (hxT : x <= T / 50) (hl : 1 <= l) :
    norm (rightContourIntegral A B x l (-1 / Real.log T - 1 / 2) 0) <=
      rightContourOscillationConstant ∧
    norm (rightContourIntegral A B x l (-1 / Real.log T - 1 / 2) 1) <=
      2 * rightContourOscillationConstant * Real.log T := by
  obtain ⟨ hlog, ha0, ha1, hla, hlau ⟩ :=
    rightContour_scalar_bounds hTlarge hA hAtop
  obtain ⟨ h0, h1 ⟩ :=
    rightContour_paper_exponent hTlarge hA hAB hx hxT hl
  have hK := rightContourOscillationConstant_pos.le
  change norm _ <= rightContourOscillationConstant * _ at h0
  change norm _ <= rightContourOscillationConstant * _ * _ at h1
  have hamul : rightContourOscillationConstant *
      (A / (2 * Real.pi)) ^ (-1 / Real.log T - 1 / 2) <=
      rightContourOscillationConstant := by
    simpa using mul_le_mul_of_nonneg_left ha1 hK
  refine ⟨ h0.trans hamul, ?_⟩
  calc
    _ <= rightContourOscillationConstant *
      (A / (2 * Real.pi)) ^ (-1 / Real.log T - 1 / 2) *
        Real.log (A / (2 * Real.pi)) := h1
    _ <= rightContourOscillationConstant * Real.log (A / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right hamul hla
    _ <= rightContourOscillationConstant * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlau hK
    _ = _ := by ring

/-- The previously missing complex-coefficient integral. -/
theorem rightContour_log_integral_coarse_bound
    {T A B x : Real} (hTlarge : 6 * Real.pi * Real.exp 2 <= T)
    (hA : T / 3 <= A) (hAtop : A <= 12 * T) (hAB : A <= B)
    (hx : 0 < x) (hxT : x <= T / 50) :
    norm (rightContourLogIntegral A B x (-1 / Real.log T - 1 / 2)) <=
      rightContourOscillationConstant * (1 + Real.pi / 4) * Real.log T := by
  have hTp : 0 < T := lt_of_lt_of_le (by positivity) hTlarge
  have hAp : 0 < A := by linarith
  have hs := rightContour_scalar_bounds hTlarge hA hAtop
  obtain ⟨ h0, h1 ⟩ := rightContour_coarse_integral_bounds
    hTlarge hA hAtop hAB hx hxT (by norm_num : (1 : Real) <= 1)
  have hp4 : 0 <= Real.pi / 4 := by positivity
  have hnorm : norm (Complex.I * ((Real.pi / 4 : Real) : Complex)) =
      Real.pi / 4 := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [rightContourLogIntegral_eq hAp hAB hx]
  calc
    _ <= norm ((1 / 2 : Complex) *
        rightContourIntegral A B x 1 (-1 / Real.log T - 1 / 2) 1) +
      norm ((Complex.I * ((Real.pi / 4 : Real) : Complex)) *
        rightContourIntegral A B x 1 (-1 / Real.log T - 1 / 2) 0) := norm_add_le _ _
    _ = (1 / 2 : Real) * norm (rightContourIntegral A B x 1
          (-1 / Real.log T - 1 / 2) 1) +
        (Real.pi / 4) * norm (rightContourIntegral A B x 1
          (-1 / Real.log T - 1 / 2) 0) := by rw [norm_mul, norm_mul, hnorm]; norm_num
    _ <= (1 / 2 : Real) * (2 * rightContourOscillationConstant * Real.log T) +
      (Real.pi / 4) * rightContourOscillationConstant :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h0 hp4)
    _ <= rightContourOscillationConstant * (1 + Real.pi / 4) * Real.log T := by
      have h := mul_nonneg
        (mul_nonneg hp4 rightContourOscillationConstant_pos.le)
        (sub_nonneg.mpr hs.1)
      nlinarith

/-- The extra real-power factor is uniformly harmless even for x < 1. -/
theorem rightContour_x_rpow_le {T x : Real}
    (hT : 1 < T) (hx : 0 < x) (hxT : x <= T) :
    x ^ (1 + 1 / Real.log T) <= Real.exp 1 * x := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hlogs := Real.log_le_log hx hxT
  have hratio : Real.log x * (1 / Real.log T) <= 1 := by
    have h : Real.log x / Real.log T <= 1 :=
      (div_le_iff₀ hlog).2 (by simpa using hlogs)
    simpa [div_eq_mul_inv] using h
  have hex : x ^ (1 / Real.log T) <= Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx]
    exact Real.exp_le_exp.mpr hratio
  rw [Real.rpow_add hx, Real.rpow_one]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hex hx.le

/-- A norm-majorized convergent series, not a convention for divergent tsum. -/
theorem rightContour_series_bound
    {T A B x : Real} (hTlarge : 6 * Real.pi * Real.exp 2 <= T)
    (hA : T / 3 <= A) (hAtop : A <= 12 * T) (hAB : A <= B)
    (hx : 0 < x) (hxT : x <= T / 50)
    (hsum : Summable (mangoldtDirichletWeight (1 + 1 / Real.log T))) :
    Summable (rightContourDirichletTerm T A B x) ∧
    (∑' n, rightContourDirichletTerm T A B x n) <=
      rightContourOscillationConstant *
        mangoldtDirichletMass (1 + 1 / Real.log T) := by
  have hdom : Summable (fun n => rightContourOscillationConstant *
      mangoldtDirichletWeight (1 + 1 / Real.log T) n) :=
    hsum.mul_left rightContourOscillationConstant
  have hnonneg (n : Nat) : 0 <= rightContourDirichletTerm T A B x n :=
    mul_nonneg (mangoldtDirichletWeight_nonneg _ n) (norm_nonneg _)
  have hpoint (n : Nat) : rightContourDirichletTerm T A B x n <=
      rightContourOscillationConstant *
        mangoldtDirichletWeight (1 + 1 / Real.log T) n := by
    have hn : (1 : Real) <= ((n + 1 : Nat) : Real) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hI := (rightContour_coarse_integral_bounds
      hTlarge hA hAtop hAB hx hxT hn).1
    simpa [rightContourDirichletTerm, mul_comm] using
      mul_le_mul_of_nonneg_left hI (mangoldtDirichletWeight_nonneg _ n)
  have hterms : Summable (rightContourDirichletTerm T A B x) :=
    hdom.of_norm_bounded (fun n => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg n)] using hpoint n)
  refine ⟨ hterms, ?_⟩
  have hb := hterms.tsum_le_tsum hpoint hdom
  simpa [mangoldtDirichletMass, tsum_mul_left] using hb

/-- The whole displayed majorant is O(x log T), with a fixed explicit constant.
All analytic inequalities used here are discharged by the preceding scripts
and existing Mathlib results. This is not yet the original contour bound. -/
theorem eventually_rightContourExpandedMajorant_le :
    ∀ᶠ T : Real in atTop,
      ∀ A B x : Real, T / 3 <= A -> A <= 12 * T -> A <= B ->
        0 < x -> x <= T / 50 ->
        Summable (rightContourDirichletTerm T A B x) ∧
        rightContourExpandedMajorant T A B x <=
          rightContourMajorantConstant * x * Real.log T := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log,
    eventually_ge_atTop (6 * Real.pi * Real.exp 2),
    eventually_gt_atTop (2 : Real)] with T hm hlarge hT
  intro A B x hA hAtop hAB hx hxT
  have hTp : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hs := rightContour_series_bound hlarge hA hAtop hAB hx hxT hm.1
  have hJ := rightContour_log_integral_coarse_bound hlarge hA hAtop hAB hx hxT
  have hxp := rightContour_x_rpow_le (by linarith : (1 : Real) < T) hx
    (by linarith : x <= T)
  have hpow : T ^ (-(1 / 2 : Real)) <= 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hfirst : x ^ (1 + 1 / Real.log T) *
      norm (rightContourLogIntegral A B x (-1 / Real.log T - 1 / 2)) <=
      (Real.exp 1 * rightContourOscillationConstant * (1 + Real.pi / 4)) *
        x * Real.log T := by
    calc
      _ <= (Real.exp 1 * x) *
        (rightContourOscillationConstant * (1 + Real.pi / 4) * Real.log T) :=
        mul_le_mul hxp hJ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hseries : x * (∑' n, rightContourDirichletTerm T A B x n) <=
      (2 * mangoldtChebyshevConstant * rightContourOscillationConstant) *
        x * Real.log T := by
    calc
      _ <= x * (rightContourOscillationConstant *
          mangoldtDirichletMass (1 + 1 / Real.log T)) :=
        mul_le_mul_of_nonneg_left hs.2 hx.le
      _ <= x * (rightContourOscillationConstant *
          ((2 * mangoldtChebyshevConstant) * Real.log T)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm.2 rightContourOscillationConstant_pos.le) hx.le
      _ = _ := by ring
  have herr : x * T ^ (-(1 / 2 : Real)) * Real.log T <= x * Real.log T := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hx.le) hlog.le
    simpa using h
  refine ⟨ hs.1, ?_⟩
  unfold rightContourExpandedMajorant rightContourMajorantConstant
  nlinarith

/-- In particular the result is uniform on the manuscript's original endpoint
range. The lower x-bound is not needed for this particular subargument. -/
theorem eventually_rightContourExpandedMajorant_paper_range :
    ∀ᶠ T : Real in atTop,
      ∀ A B x : Real, T / 2 <= A -> A <= B -> B <= 10 * T ->
        0 < x -> x <= T / 50 ->
        Summable (rightContourDirichletTerm T A B x) ∧
        rightContourExpandedMajorant T A B x <=
          rightContourMajorantConstant * x * Real.log T := by
  filter_upwards [eventually_rightContourExpandedMajorant_le,
    eventually_gt_atTop (0 : Real)] with T h hT
  intro A B x hA hAB hB hx hxT
  exact h A B x (by linarith) (by linarith) hAB hx hxT

/-- Uniformity survives the actual endpoint displacement and both signs of
shift. Existence of good heights A', B' is still a separate obligation. -/
theorem eventually_rightContourExpandedMajorant_shifted :
    ∀ᶠ T : Real in atTop,
      ∀ A A' B' x delta : Real,
        T / 2 <= A -> A <= 10 * T -> |A' - A| <= 1 -> A' <= B' ->
        |delta| <= 1 / Real.log T -> 0 < x -> x <= T / 50 ->
        Summable (rightContourDirichletTerm T (A' + delta) (B' + delta) x) ∧
        rightContourExpandedMajorant T (A' + delta) (B' + delta) x <=
          rightContourMajorantConstant * x * Real.log T := by
  have hlog : ∀ᶠ T : Real in atTop, 1 <= Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : Real))
  filter_upwards [eventually_rightContourExpandedMajorant_le, hlog,
    eventually_ge_atTop (12 : Real)] with T h hlogT hT
  intro A A' B' x delta hA hAtop hnear hAB hd hx hxT
  have hinv : 1 / Real.log T <= 1 := by
    apply (div_le_iff₀ (show 0 < Real.log T by linarith)).2
    linarith
  have hd1 : |delta| <= 1 := hd.trans hinv
  have hAp1 := (abs_le.mp hnear).1
  have hAp2 := (abs_le.mp hnear).2
  have hdlo := (abs_le.mp hd1).1
  have hdhi := (abs_le.mp hd1).2
  exact h (A' + delta) (B' + delta) x
    (by linarith) (by linarith) (by linarith) hx hxT

end HardyNearZeros
