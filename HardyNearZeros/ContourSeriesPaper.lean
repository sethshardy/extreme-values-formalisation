import HardyNearZeros.DirichletPhases
import HardyNearZeros.Definitions
import HardyNearZeros.TwistedZerosWeight
import HardyNearZeros.RightContourRegularity

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.RawChiInterchange -/
section




/-!
# Termwise integration before the chi asymptotic expansion

Checked in the Zeros Result 2 contour continuation. This file uses chiStandard, not chiPrinted.
That distinction was already recorded in Definitions and the manuscript-issue
ledger; no equality of the two Gamma ratios is asserted here.

The new target is the actual chi * x^s * zeta'/zeta term on the right contour.
It is NOT the full chi * x^s * xi'/xi contour integral. Uniform Stirling and
xi logarithmic-derivative expansions with their errors remain outstanding.
-/

noncomputable section
open MeasureTheory
open HardyNearZeros.DirichletInterchange
namespace HardyNearZeros

/-- The corrected Gamma-ratio chi is continuous in the upper half-plane.
The numerator Gamma argument is non-real, hence is not a Gamma pole. -/
theorem chiStandard_continuousAt_upper_halfPlane (s : Complex) (hs : 0 < s.im) :
    ContinuousAt chiStandard s :=
  (TwistedZerosWeight.chi_differentiableAt hs).continuousAt

/-- Literal pre-Stirling multiplier on the right vertical side. -/
def rawRightChiKernel (sigma x t : Real) : Complex :=
  chiStandard (verticalPoint sigma t) * (x : Complex) ^ verticalPoint sigma t

theorem rawRightChiKernel_continuousAt {x t : Real}
    (hx : 0 < x) (ht : 0 < t) (sigma : Real) :
    ContinuousAt (rawRightChiKernel sigma x) t := by
  have hpoint : ContinuousAt (fun u : Real => verticalPoint sigma u) t := by
    unfold verticalPoint
    fun_prop
  have hc : ContinuousAt (fun u : Real => chiStandard (verticalPoint sigma u)) t :=
    (chiStandard_continuousAt_upper_halfPlane _
      (by simpa [verticalPoint] using ht)).comp hpoint
  have hxC : (x : Complex) = 0 -> False := by exact_mod_cast hx.ne'
  have hp : ContinuousAt (fun u : Real => (x : Complex) ^ verticalPoint sigma u) t := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hpoint)
  exact hc.mul hp

theorem rawRightChiKernel_intervalIntegrable {A B x : Real}
    (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (sigma : Real) :
    IntervalIntegrable (rawRightChiKernel sigma x) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  intro t ht
  exact (rawRightChiKernel_continuousAt hx (lt_of_lt_of_le hA ht.1) sigma).continuousWithinAt

/-- The exact oscillating factor after splitting x^s and the n-th coefficient. -/
def rawRightChiWave (sigma x : Real) (n : Nat) (t : Real) : Complex :=
  chiStandard (verticalPoint sigma t) *
    Complex.exp (Complex.I * (t : Complex) * (Real.log (x / (n : Real)) : Complex))

theorem rawRightChiKernel_mul_phase {x : Real} (hx : 0 < x)
    (sigma t : Real) {n : Nat} (hn : 0 < n) :
    rawRightChiKernel sigma x t * affinePhase 1 n t =
      (x : Complex) ^ (sigma : Complex) * rawRightChiWave sigma x n t := by
  have hnR : 0 < (n : Real) := by exact_mod_cast hn
  have hxC : (x : Complex) = 0 -> False := by exact_mod_cast hx.ne'
  have hlog : Real.log (x / (n : Real)) = Real.log x - Real.log (n : Real) :=
    Real.log_div hx.ne' hnR.ne'
  have hw : Complex.exp (Complex.log (x : Complex) * (Complex.I * (t : Complex))) *
      affinePhase 1 n t =
      Complex.exp (Complex.I * (t : Complex) * (Real.log (x / (n : Real)) : Complex)) := by
    unfold affinePhase
    rw [← Complex.exp_add]
    congr 1
    rw [hlog, ← Complex.ofReal_log hx.le]
    push_cast
    ring
  unfold rawRightChiKernel rawRightChiWave verticalPoint
  rw [Complex.cpow_add _ _ hxC,
    Complex.cpow_def_of_ne_zero hxC (Complex.I * (t : Complex))]
  calc
    _ = (x : Complex) ^ (sigma : Complex) *
        (chiStandard ((sigma : Complex) + Complex.I * (t : Complex)) *
          (Complex.exp (Complex.log (x : Complex) * (Complex.I * (t : Complex))) *
            affinePhase 1 n t)) := by ring
    _ = _ := by rw [hw]

theorem weighted_rawRightChi_integral {A B x : Real} (hx : 0 < x)
    (sigma : Real) (a : Nat -> Complex) (s : Complex) (n : Nat) :
    LSeries.term a s n * intervalIntegral
        (fun t => rawRightChiKernel sigma x t * affinePhase 1 n t) A B volume =
      (LSeries.term a s n * (x : Complex) ^ (sigma : Complex)) *
        intervalIntegral (rawRightChiWave sigma x n) A B volume := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul]
  · have he : (fun t => rawRightChiKernel sigma x t * affinePhase 1 n t) =
        (fun t => (x : Complex) ^ (sigma : Complex) * rawRightChiWave sigma x n t) :=
      funext (fun t => rawRightChiKernel_mul_phase hx sigma t (Nat.pos_of_ne_zero hn))
    rw [he, intervalIntegral.integral_const_mul]
    ring

/-- Exact interchange for the actual chi-weighted zeta logarithmic derivative.
It proves convergence and does not assume any Stirling error estimate. -/
theorem hasSum_rawRightChi_logDerivative {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (delta : Real) :
    HasSum
      (fun n => (LSeries.term mangoldtCoefficient (verticalPoint sigma (-delta)) n *
        (x : Complex) ^ (sigma : Complex)) *
          intervalIntegral (rawRightChiWave sigma x n) A B volume)
      (intervalIntegral (fun t => rawRightChiKernel sigma x t *
        negativeZetaLogDerivative (verticalPoint sigma (t - delta))) A B volume) := by
  have h := hasSum_mangoldt_affine_integrals hs (-delta) 1
    (rawRightChiKernel_intervalIntegrable hA hAB hx sigma)
  simpa only [weighted_rawRightChi_integral hx, one_mul, sub_eq_add_neg, add_comm] using h

/-- The actual integral with zeta'/zeta equals the negative of the series. -/
theorem rawRightChi_logDerivative_eq_series {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (delta : Real) :
    intervalIntegral (fun t => rawRightChiKernel sigma x t *
        (deriv riemannZeta (verticalPoint sigma (t - delta)) /
          riemannZeta (verticalPoint sigma (t - delta)))) A B volume =
      -tsum (fun n => (LSeries.term mangoldtCoefficient (verticalPoint sigma (-delta)) n *
        (x : Complex) ^ (sigma : Complex)) *
          intervalIntegral (rawRightChiWave sigma x n) A B volume) := by
  rw [(hasSum_rawRightChi_logDerivative hs hA hAB hx delta).tsum_eq]
  simp only [negativeZetaLogDerivative, neg_div, mul_neg,
    intervalIntegral.integral_neg, neg_neg]

/-- Absolute convergence of the pre-Stirling series. -/
theorem rawRightChi_series_norm_summable {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (delta : Real) :
    Summable (fun n => norm ((LSeries.term mangoldtCoefficient
      (verticalPoint sigma (-delta)) n * (x : Complex) ^ (sigma : Complex)) *
        intervalIntegral (rawRightChiWave sigma x n) A B volume)) := by
  exact (hasSum_rawRightChi_logDerivative hs hA hAB hx delta).summable.norm

end HardyNearZeros
end
end

/-! ## HardyNearZeros.ContourSeriesPaper -/
section



/-!
# Specialization of the series exchanges to the paper's contour

Checked in the Zeros Result 2 contour continuation. These are exact equalities for the zeta
logarithmic-derivative term. The contour/residue identity and the estimates
connecting xi'/xi to this term are NOT premises or conclusions of this file.
- The real part is exactly 1 + 1/log(T).
- The left-hand amplitude exponent and outside prefactor are retained.
- Both signs of delta are allowed without a smallness restriction.
-/

noncomputable section
open MeasureTheory
open HardyNearZeros.DirichletInterchange
open HardyNearZeros.ContourSeries
namespace HardyNearZeros

def paperVerticalRealPart (T : Real) : Real := 1 + 1 / Real.log T

def paperLeftPrefactor (T x : Real) : Complex :=
  Complex.exp ((Real.pi : Complex) * Complex.I / 4) *
    (x : Complex) ^ ((-(1 / Real.log T) : Real) : Complex) /
      (2 * (Real.pi : Complex))

theorem paperVerticalRealPart_gt_one {T : Real} (hT : 1 < T) :
    1 < paperVerticalRealPart T := by
  have hl : 0 < Real.log T := Real.log_pos hT
  have hi : 0 < 1 / Real.log T := one_div_pos.mpr hl
  unfold paperVerticalRealPart
  linarith

/-- Exactly the exchange displayed between manuscript lines 383 and 387,
with the genuine logarithmic derivative and its original outside prefactor. -/
theorem leftContour_paper_series {T A B x : Real}
    (hT : 1 < T) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (delta : Real) :
    paperLeftPrefactor T x *
      intervalIntegral (fun t => kernel (1 / 2 + 1 / Real.log T) x t *
        (deriv riemannZeta (verticalPoint (paperVerticalRealPart T) (delta - t)) /
          riemannZeta (verticalPoint (paperVerticalRealPart T) (delta - t))))
        A B volume =
      -paperLeftPrefactor T x * tsum (fun n =>
        LSeries.term mangoldtCoefficient
          (verticalPoint (paperVerticalRealPart T) delta) n *
        kernelIntegral (1 / 2 + 1 / Real.log T) ((n : Real) * x) A B) := by
  rw [leftContour_zetaLogDerivative_eq_series
    (paperVerticalRealPart_gt_one hT) hA hAB hx]
  ring

/-- Absolute convergence is recorded separately, rather than relying on the
value assigned by Lean to a nonconvergent totalized series. -/
theorem leftContour_paper_series_norm_summable {T A B x : Real}
    (hT : 1 < T) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (delta : Real) :
    Summable (fun n => norm (LSeries.term mangoldtCoefficient
      (verticalPoint (paperVerticalRealPart T) delta) n *
        kernelIntegral (1 / 2 + 1 / Real.log T) ((n : Real) * x) A B)) := by
  exact leftContour_series_norm_summable (paperVerticalRealPart_gt_one hT)
    hA hAB hx _ delta

/-- The actual pre-Stirling right-side chi * x^s * zeta'/zeta integral.
This is NOT an identity for the full xi'/xi contour integral. -/
theorem rightContour_paper_rawChi_series {T A B x : Real}
    (hT : 1 < T) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (delta : Real) :
    intervalIntegral (fun t => rawRightChiKernel (paperVerticalRealPart T) x t *
      (deriv riemannZeta (verticalPoint (paperVerticalRealPart T) (t - delta)) /
        riemannZeta (verticalPoint (paperVerticalRealPart T) (t - delta))))
      A B volume =
    -tsum (fun n => (LSeries.term mangoldtCoefficient
      (verticalPoint (paperVerticalRealPart T) (-delta)) n *
      (x : Complex) ^ (paperVerticalRealPart T : Complex)) *
        intervalIntegral (rawRightChiWave (paperVerticalRealPart T) x n)
          A B volume) := by
  exact rawRightChi_logDerivative_eq_series (paperVerticalRealPart_gt_one hT)
    hA hAB hx delta

end HardyNearZeros
end
end
