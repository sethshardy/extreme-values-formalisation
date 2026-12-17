import HardyNearZeros.DirichletPhases
import HardySupport.LogarithmicMorse
import Mathlib.Analysis.Real.Pi.Bounds

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ContourSeries -/
section


/-!
# The actual power/phase kernels in the two vertical contour expansions

Checked in the Zeros Result 2 contour continuation. Independent of the old contour-estimate modules.
This supplies the sum/integral exchange, NOT stationary phase, Stirling's
formula, residues, or an estimate for the original xi contour integral.

At positive t and x, kernel alpha x t is exactly
 (t/(2*pi))^alpha * exp(-i*t*log(t/(2*pi*x*exp(1)))).
No symbolic stand-in for the Riemann zeta function is used.
-/

noncomputable section
open MeasureTheory
open HardyNearZeros.DirichletInterchange
namespace HardyNearZeros.ContourSeries

/-- The literal complex power/phase integrand of the manuscript. -/
def kernel (alpha x t : Real) : Complex :=
  (((t / (2 * Real.pi)) ^ alpha : Real) : Complex) *
    Complex.exp (-Complex.I * (t : Complex) *
      (Real.log (t / (2 * Real.pi * x * Real.exp 1)) : Complex))

def kernelIntegral (alpha x A B : Real) : Complex :=
  intervalIntegral (kernel alpha x) A B volume

/-- Ordinary continuity away from the real logarithm's singularity. -/
theorem kernel_continuousAt {x t : Real} (hx : 0 < x) (ht : 0 < t)
    (alpha : Real) : ContinuousAt (kernel alpha x) t := by
  have hbase : ContinuousAt (fun u : Real => u / (2 * Real.pi)) t :=
    continuousAt_id.div_const _
  have hbasepos : 0 < t / (2 * Real.pi) := by positivity
  have hamp := hbase.rpow_const (p := alpha) (Or.inl hbasepos.ne')
  have harg : ContinuousAt
      (fun u : Real => u / (2 * Real.pi * x * Real.exp 1)) t :=
    continuousAt_id.div_const _
  have hargpos : 0 < t / (2 * Real.pi * x * Real.exp 1) := by positivity
  have hlog := harg.log hargpos.ne'
  have hwave : ContinuousAt (fun u : Real =>
      Complex.exp (-Complex.I * (u : Complex) *
        (Real.log (u / (2 * Real.pi * x * Real.exp 1)) : Complex))) t := by
    exact Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
        (Complex.continuous_ofReal.continuousAt.comp hlog))
  exact (Complex.continuous_ofReal.continuousAt.comp hamp).mul hwave

theorem kernel_intervalIntegrable {A B x : Real}
    (hA : 0 < A) (hAB : A <= B) (hx : 0 < x) (alpha : Real) :
    IntervalIntegrable (kernel alpha x) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hAB
  intro t ht
  exact (kernel_continuousAt hx (lt_of_lt_of_le hA ht.1) alpha).continuousWithinAt

/-- Positive phase n^(it) changes the stationary-point parameter x into n*x. -/
theorem kernel_mul_positivePhase {x t : Real} {n : Nat}
    (hx : 0 < x) (ht : 0 < t) (hn : 0 < n) (alpha : Real) :
    kernel alpha x t * affinePhase (-1) n t = kernel alpha ((n : Real) * x) t := by
  have hnR : 0 < (n : Real) := by exact_mod_cast hn
  have hden : 0 < 2 * Real.pi * x * Real.exp 1 := by positivity
  have hratio : t / (2 * Real.pi * ((n : Real) * x) * Real.exp 1) =
      (t / (2 * Real.pi * x * Real.exp 1)) / (n : Real) := by
    field_simp [hnR.ne', Real.pi_ne_zero, hx.ne', Real.exp_ne_zero]
    <;> ring
  have hlog : Real.log (t / (2 * Real.pi * ((n : Real) * x) * Real.exp 1)) =
      Real.log (t / (2 * Real.pi * x * Real.exp 1)) - Real.log (n : Real) := by
    rw [hratio, Real.log_div (div_pos ht hden).ne' hnR.ne']
  unfold kernel affinePhase
  rw [mul_assoc, ← Complex.exp_add]
  apply congrArg (fun z : Complex =>
    (((t / (2 * Real.pi)) ^ alpha : Real) : Complex) * Complex.exp z)
  rw [hlog]
  push_cast
  ring

/-- Negative phase n^(-it) changes x into x/n; n=0 is excluded here. -/
theorem kernel_mul_negativePhase {x t : Real} {n : Nat}
    (hx : 0 < x) (ht : 0 < t) (hn : 0 < n) (alpha : Real) :
    kernel alpha x t * affinePhase 1 n t = kernel alpha (x / (n : Real)) t := by
  have hnR : 0 < (n : Real) := by exact_mod_cast hn
  have hden : 0 < 2 * Real.pi * x * Real.exp 1 := by positivity
  have hratio : t / (2 * Real.pi * (x / (n : Real)) * Real.exp 1) =
      (t / (2 * Real.pi * x * Real.exp 1)) * (n : Real) := by
    field_simp [hnR.ne', Real.pi_ne_zero, hx.ne', Real.exp_ne_zero]
    <;> ring
  have hlog : Real.log (t / (2 * Real.pi * (x / (n : Real)) * Real.exp 1)) =
      Real.log (t / (2 * Real.pi * x * Real.exp 1)) + Real.log (n : Real) := by
    rw [hratio, Real.log_mul (div_pos ht hden).ne' hnR.ne']
  unfold kernel affinePhase
  rw [mul_assoc, ← Complex.exp_add]
  apply congrArg (fun z : Complex =>
    (((t / (2 * Real.pi)) ^ alpha : Real) : Complex) * Complex.exp z)
  rw [hlog]
  push_cast
  ring

/-- Coefficient-weighted integral identity; the index-zero contribution is zero. -/
theorem weighted_positivePhase_integral {A B x : Real}
    (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha : Real) (a : Nat -> Complex) (s : Complex) (n : Nat) :
    LSeries.term a s n * intervalIntegral
        (fun t => kernel alpha x t * affinePhase (-1) n t) A B volume =
      LSeries.term a s n * kernelIntegral alpha ((n : Real) * x) A B := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul]
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : Set.Icc A B t := by simpa only [Set.uIcc_of_le hAB] using ht
    exact kernel_mul_positivePhase hx (lt_of_lt_of_le hA ht'.1)
      (Nat.pos_of_ne_zero hn) alpha

/-- The same exact identity for the right-contour phase. -/
theorem weighted_negativePhase_integral {A B x : Real}
    (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha : Real) (a : Nat -> Complex) (s : Complex) (n : Nat) :
    LSeries.term a s n * intervalIntegral
        (fun t => kernel alpha x t * affinePhase 1 n t) A B volume =
      LSeries.term a s n * kernelIntegral alpha (x / (n : Real)) A B := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul]
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : Set.Icc A B t := by simpa only [Set.uIcc_of_le hAB] using ht
    exact kernel_mul_negativePhase hx (lt_of_lt_of_le hA ht'.1)
      (Nat.pos_of_ne_zero hn) alpha

/-- The series exchange in the manuscript's left-contour expansion.
The result contains the actual integral of -zeta'/zeta, not an assumed identity. -/
theorem hasSum_leftContour_series {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    HasSum
      (fun n => LSeries.term mangoldtCoefficient (verticalPoint sigma delta) n *
        kernelIntegral alpha ((n : Real) * x) A B)
      (intervalIntegral (fun t => kernel alpha x t * negativeZetaLogDerivative
        (verticalPoint sigma (delta - t))) A B volume) := by
  have h := hasSum_mangoldt_affine_integrals hs delta (-1)
    (kernel_intervalIntegrable hA hAB hx alpha)
  simpa only [weighted_positivePhase_integral hA hAB hx, neg_one_mul,
    ← sub_eq_add_neg] using h

/-- Right-contour counterpart, with the shift's sign tracked explicitly. -/
theorem hasSum_rightContour_series {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    HasSum
      (fun n => LSeries.term mangoldtCoefficient (verticalPoint sigma (-delta)) n *
        kernelIntegral alpha (x / (n : Real)) A B)
      (intervalIntegral (fun t => kernel alpha x t * negativeZetaLogDerivative
        (verticalPoint sigma (t - delta))) A B volume) := by
  have h := hasSum_mangoldt_affine_integrals hs (-delta) 1
    (kernel_intervalIntegrable hA hAB hx alpha)
  simpa only [weighted_negativePhase_integral hA hAB hx, one_mul,
    sub_eq_add_neg, add_comm] using h

/-- Equality with the conventional positive logarithmic derivative. -/
theorem leftContour_zetaLogDerivative_eq_series {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    intervalIntegral (fun t => kernel alpha x t *
        (deriv riemannZeta (verticalPoint sigma (delta - t)) /
          riemannZeta (verticalPoint sigma (delta - t)))) A B volume =
      -tsum (fun n => LSeries.term mangoldtCoefficient (verticalPoint sigma delta) n *
        kernelIntegral alpha ((n : Real) * x) A B) := by
  rw [(hasSum_leftContour_series hs hA hAB hx alpha delta).tsum_eq]
  simp only [negativeZetaLogDerivative, neg_div, mul_neg,
    intervalIntegral.integral_neg, neg_neg]

theorem rightContour_zetaLogDerivative_eq_series {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    intervalIntegral (fun t => kernel alpha x t *
        (deriv riemannZeta (verticalPoint sigma (t - delta)) /
          riemannZeta (verticalPoint sigma (t - delta)))) A B volume =
      -tsum (fun n => LSeries.term mangoldtCoefficient (verticalPoint sigma (-delta)) n *
        kernelIntegral alpha (x / (n : Real)) A B) := by
  rw [(hasSum_rightContour_series hs hA hAB hx alpha delta).tsum_eq]
  simp only [negativeZetaLogDerivative, neg_div, mul_neg,
    intervalIntegral.integral_neg, neg_neg]

/-- Absolute convergence of the actual left-contour expansion. -/
theorem leftContour_series_norm_summable {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    Summable (fun n => norm (LSeries.term mangoldtCoefficient
      (verticalPoint sigma delta) n * kernelIntegral alpha ((n : Real) * x) A B)) := by
  exact (hasSum_leftContour_series hs hA hAB hx alpha delta).summable.norm

/-- Absolute convergence of the actual right-contour expansion. -/
theorem rightContour_series_norm_summable {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    Summable (fun n => norm (LSeries.term mangoldtCoefficient
      (verticalPoint sigma (-delta)) n * kernelIntegral alpha (x / (n : Real)) A B)) := by
  exact (hasSum_rightContour_series hs hA hAB hx alpha delta).summable.norm

end HardyNearZeros.ContourSeries
end
end

/-! ## HardyNearZeros.RightContourIntegrals -/
section



/-!
# The two nonstationary integrals on the right side of the contour

Checked in the Zeros Result 2 contour continuation. This file deliberately imports no earlier
HardyNearZeros module, so it can be checked independently of the older draft.

Source: manuscript lines 333--347. The exponential and both amplitudes below
are the literal functions from those displays. This is a direct alternative
for that use of Lemma 3.1, not a proof of the lemma with its printed generality.
The full chi expansion, logarithmic-derivative expansion, infinite Dirichlet
series interchange, and contour argument remain outstanding.
-/

noncomputable section
open MeasureTheory
open HardySupport.OscillatoryIntegral
namespace HardyNearZeros

/-- The exponential in the right-contour Dirichlet-series integrals. -/
def rightContourWave (x l t : Real) : Complex :=
  Complex.exp (-Complex.I * (t : Complex) *
    (Real.log (t * l / (2 * Real.pi * x * Real.exp 1)) : Complex))

/-- The actual power-logarithmic integral. The paper needs m=0 and m=1. -/
def rightContourIntegral (A B x l alpha : Real) (m : Nat) : Complex :=
  ∫ t in A..B,
    (((t / (2 * Real.pi)) ^ alpha *
      (Real.log (t / (2 * Real.pi))) ^ m : Real) : Complex) *
        rightContourWave x l t

/-- Uniform separation from the stationary point, without a hypothesis about
zeros or primes. The upper endpoint is not needed for this elementary bound. -/
theorem rightContour_phase_scale
    {T A x l : Real} (hT : 0 < T) (hA : T / 3 <= A)
    (hx : 0 < x) (hxT : x <= T / 50) (hl : 1 <= l) :
    0 < 2 * Real.pi * x / l ∧ 2 <= A / (2 * Real.pi * x / l) := by
  have hlpos : 0 < l := by linarith
  have hp : 0 < 2 * Real.pi * x := by positivity
  have hK : 0 < 2 * Real.pi * x / l := div_pos hp hlpos
  have hKl : 2 * Real.pi * x / l <= 2 * Real.pi * x := by
    apply (div_le_iff₀ hlpos).2
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hl)]
  have hKx : 2 * Real.pi * x <= 8 * x := by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hx.le
    nlinarith
  have hKA : 2 * Real.pi * x / l <= A / 2 := by
    nlinarith
  exact ⟨ hK, (le_div_iff₀ hK).2 (by linarith) ⟩

theorem rightContour_wave_eq {x l t : Real}
    (hx : 0 < x) (hl : 0 < l) (ht : 0 < t) :
    wave (logPhase (2 * Real.pi * x / l)) t = rightContourWave x l t := by
  have hp : 0 < 2 * Real.pi * x := by positivity
  have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have harg : t / ((2 * Real.pi * x / l) * Real.exp 1) =
      t * l / (2 * Real.pi * x * Real.exp 1) := by
    field_simp [ne_of_gt hp, ne_of_gt hl, he]
    <;> ring
  unfold wave rightContourWave
  rw [logPhase_eq_log_exp (div_pos hp hl) ht, harg]
  congr 1
  push_cast
  ring

/-- The unweighted-log integral, with the paper's actual exponential. -/
theorem rightContour_power_integral_bound
    {T A B x l alpha : Real} (hT : 0 < T) (hA : T / 3 <= A) (hAB : A <= B)
    (hx : 0 < x) (hxT : x <= T / 50) (hl : 1 <= l) (halpha : alpha <= 0) :
    norm (rightContourIntegral A B x l alpha 0) <=
      (2 / Real.log 2) * (A / (2 * Real.pi)) ^ alpha := by
  have hAp : 0 < A := by linarith
  have hD : 0 < 2 * Real.pi := by positivity
  have hscale := rightContour_phase_scale hT hA hx hxT hl
  have hlpos : 0 < l := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : Real.log 2 <= Real.log (A / (2 * Real.pi * x / l)) :=
    Real.log_le_log (by norm_num) hscale.2
  have heq : rightContourIntegral A B x l alpha 0 =
      ∫ t in A..B, (powerAmplitude (2 * Real.pi) alpha t : Complex) *
        wave (logPhase (2 * Real.pi * x / l)) t := by
    unfold rightContourIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc A B := by simpa [Set.uIcc_of_le hAB] using ht
    have htp : 0 < t := lt_of_lt_of_le hAp ht'.1
    dsimp only
    rw [rightContour_wave_eq hx hlpos htp, powerAmplitude_eq_rpow hD htp]
    simp
  rw [heq]
  calc
    _ <= 2 * powerAmplitude (2 * Real.pi) alpha A /
        Real.log (A / (2 * Real.pi * x / l)) :=
      logPhase_power_bound hAp hAB hscale.1 hD halpha (hlog2.trans_le hlogs)
    _ <= 2 * powerAmplitude (2 * Real.pi) alpha A / Real.log 2 :=
      div_le_div_of_nonneg_left (by unfold powerAmplitude; positivity) hlog2 hlogs
    _ = _ := by rw [powerAmplitude_eq_rpow hD hAp]; ring

/-- The logarithm-weighted integral. The lower bound on log(A/(2*pi)) is
proved from an explicit large-T threshold in rightContour_paper_exponent. -/
theorem rightContour_log_integral_bound
    {T A B x l alpha : Real} (hT : 0 < T) (hA : T / 3 <= A) (hAB : A <= B)
    (hx : 0 < x) (hxT : x <= T / 50) (hl : 1 <= l)
    (halpha : alpha <= -(1 / 2 : Real)) (hlog : 2 <= Real.log (A / (2 * Real.pi))) :
    norm (rightContourIntegral A B x l alpha 1) <=
      (2 / Real.log 2) * (A / (2 * Real.pi)) ^ alpha *
        Real.log (A / (2 * Real.pi)) := by
  have hAp : 0 < A := by linarith
  have hD : 0 < 2 * Real.pi := by positivity
  have hscale := rightContour_phase_scale hT hA hx hxT hl
  have hlpos : 0 < l := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : Real.log 2 <= Real.log (A / (2 * Real.pi * x / l)) :=
    Real.log_le_log (by norm_num) hscale.2
  have heq : rightContourIntegral A B x l alpha 1 =
      ∫ t in A..B, (logAmplitude (2 * Real.pi) alpha t : Complex) *
        wave (logPhase (2 * Real.pi * x / l)) t := by
    unfold rightContourIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc A B := by simpa [Set.uIcc_of_le hAB] using ht
    have htp : 0 < t := lt_of_lt_of_le hAp ht'.1
    dsimp only
    rw [rightContour_wave_eq hx hlpos htp]
    simp [logAmplitude, powerAmplitude_eq_rpow hD htp]
  rw [heq]
  calc
    _ <= 2 * logAmplitude (2 * Real.pi) alpha A /
        Real.log (A / (2 * Real.pi * x / l)) :=
      logPhase_log_bound hAp hAB hscale.1 hD halpha hlog (hlog2.trans_le hlogs)
    _ <= 2 * logAmplitude (2 * Real.pi) alpha A / Real.log 2 := by
      apply div_le_div_of_nonneg_left _ hlog2 hlogs
      unfold logAmplitude powerAmplitude
      have hlogpos : 0 <= Real.log (A / (2 * Real.pi)) := by linarith
      positivity
    _ = _ := by
      unfold logAmplitude
      rw [powerAmplitude_eq_rpow hD hAp]
      ring

/-- Both actual I3 oscillatory integrals, for alpha = -1/log T - 1/2.
The explicit threshold discharges the log-amplitude monotonicity condition.
No estimate for chi, xi'/xi, zeta'/zeta, or a sum over zeros is a premise. -/
theorem rightContour_paper_exponent
    {T A B x l : Real} (hTlarge : 6 * Real.pi * Real.exp 2 <= T)
    (hA : T / 3 <= A) (hAB : A <= B)
    (hx : 0 < x) (hxT : x <= T / 50) (hl : 1 <= l) :
    norm (rightContourIntegral A B x l (-1 / Real.log T - 1 / 2) 0) <=
      (2 / Real.log 2) * (A / (2 * Real.pi)) ^ (-1 / Real.log T - 1 / 2) ∧
    norm (rightContourIntegral A B x l (-1 / Real.log T - 1 / 2) 1) <=
      (2 / Real.log 2) * (A / (2 * Real.pi)) ^ (-1 / Real.log T - 1 / 2) *
        Real.log (A / (2 * Real.pi)) := by
  have he : 1 <= Real.exp (2 : Real) := by
    linarith [Real.add_one_le_exp (2 : Real)]
  have hp : 0 < 2 * Real.pi := by positivity
  have hemul := mul_le_mul_of_nonneg_left he (show 0 <= 6 * Real.pi by positivity)
  have hT1 : 1 < T := by nlinarith [Real.pi_gt_three]
  have hT : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have haexp : Real.exp (2 : Real) <= A / (2 * Real.pi) := by
    apply (le_div_iff₀ hp).2
    nlinarith
  have hlog : 2 <= Real.log (A / (2 * Real.pi)) := by
    have h := Real.log_le_log (Real.exp_pos (2 : Real)) haexp
    simpa using h
  have halpha : -1 / Real.log T - 1 / 2 <= -(1 / 2 : Real) := by
    have h := div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : Real) <= 0) hlogT.le
    linarith
  exact ⟨ rightContour_power_integral_bound hT hA hAB hx hxT hl (by linarith),
    rightContour_log_integral_bound hT hA hAB hx hxT hl halpha hlog ⟩

/-- The same bounds at the actual shifted lower endpoint A' + delta.
The good-height construction itself is not assumed proved: its output A' is
required to be within one of A, exactly as in the manuscript. The bound has no
upper-endpoint restriction, so only A' <= B' is needed for the integration.
-/
theorem rightContour_shifted_exponent
    {T A A' B' x l delta : Real} (hTlarge : 6 * Real.pi * Real.exp 2 <= T)
    (hA : T / 2 <= A) (hnear : |A' - A| <= 1) (hAB' : A' <= B')
    (hdelta : |delta| <= 1 / Real.log T)
    (hx : 0 < x) (hxT : x <= T / 50) (hl : 1 <= l) :
    norm (rightContourIntegral (A' + delta) (B' + delta) x l
      (-1 / Real.log T - 1 / 2) 0) <=
      (2 / Real.log 2) * ((A' + delta) / (2 * Real.pi)) ^
        (-1 / Real.log T - 1 / 2) ∧
    norm (rightContourIntegral (A' + delta) (B' + delta) x l
      (-1 / Real.log T - 1 / 2) 1) <=
      (2 / Real.log 2) * ((A' + delta) / (2 * Real.pi)) ^
        (-1 / Real.log T - 1 / 2) *
        Real.log ((A' + delta) / (2 * Real.pi)) := by
  have he : 1 <= Real.exp (2 : Real) := by
    linarith [Real.add_one_le_exp (2 : Real)]
  have hemul := mul_le_mul_of_nonneg_left he
    (show 0 <= 6 * Real.pi by positivity)
  have hT12 : 12 <= T := by nlinarith [Real.pi_gt_three]
  have hTexp : Real.exp (2 : Real) <= T := by
    have hprod := mul_nonneg (Real.exp_pos (2 : Real)).le
      (show 0 <= 6 * Real.pi - 1 by linarith [Real.pi_gt_three])
    nlinarith
  have hlog : 2 <= Real.log T := by
    have h := Real.log_le_log (Real.exp_pos (2 : Real)) hTexp
    simpa using h
  have hinv : 1 / Real.log T <= 1 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log T)).2
    linarith
  have hd : -1 <= delta := by
    have h := (abs_le.mp (hdelta.trans hinv)).1
    exact h
  have ha' : A - 1 <= A' := by
    have h := (abs_le.mp hnear).1
    linarith
  have hshift : T / 3 <= A' + delta := by linarith
  exact rightContour_paper_exponent hTlarge hshift
    (add_le_add_right hAB' delta) hx hxT hl

end HardyNearZeros
end
end

/-! ## HardyNearZeros.ContourSeriesCompatibility -/
section



/-!
# Identification with the earlier right-contour integrals

Checked in the Zeros Result 2 contour continuation. The general interchange development deliberately
has a small dependency chain. This separate file identifies its literal kernel
with the exact power/phase integral already used by the earlier estimates.
-/

noncomputable section
open MeasureTheory
open HardyNearZeros.DirichletInterchange
namespace HardyNearZeros

/-- An algebraic identification; no new approximate contour kernel is used. -/
theorem kernelIntegral_eq_rightContourIntegral {x l : Real}
    (hx : 0 < x) (hl : 0 < l) (alpha A B : Real) :
    ContourSeries.kernelIntegral alpha (x / l) A B =
      rightContourIntegral A B x l alpha 0 := by
  have he : ∀ t : Real,
      t / (2 * Real.pi * (x / l) * Real.exp 1) =
        t * l / (2 * Real.pi * x * Real.exp 1) := by
    intro t
    field_simp [hx.ne', hl.ne', Real.pi_ne_zero, Real.exp_ne_zero]
    <;> ring
  unfold ContourSeries.kernelIntegral rightContourIntegral
  apply intervalIntegral.integral_congr
  intro t _
  simp only [ContourSeries.kernel, rightContourWave, pow_zero, mul_one, he]

/-- Coefficient-weighting takes care of the artificial index zero of LSeries. -/
theorem weighted_kernelIntegral_eq_rightContourIntegral {x : Real}
    (hx : 0 < x) (alpha A B : Real) (a : Nat -> Complex) (s : Complex) (n : Nat) :
    LSeries.term a s n * ContourSeries.kernelIntegral alpha (x / (n : Real)) A B =
      LSeries.term a s n * rightContourIntegral A B x (n : Real) alpha 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul]
  · have hnR : 0 < (n : Real) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [kernelIntegral_eq_rightContourIntegral hx hnR]

/-- The right-contour series with exactly the integral from revisions 7 and 8. -/
theorem hasSum_existing_rightContourIntegral {sigma A B x : Real}
    (hs : 1 < sigma) (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha delta : Real) :
    HasSum (fun n => LSeries.term mangoldtCoefficient
      (verticalPoint sigma (-delta)) n * rightContourIntegral A B x (n : Real) alpha 0)
      (intervalIntegral (fun t => ContourSeries.kernel alpha x t *
        negativeZetaLogDerivative (verticalPoint sigma (t - delta))) A B volume) := by
  have h := ContourSeries.hasSum_rightContour_series hs hA hAB hx alpha delta
  simpa only [weighted_kernelIntegral_eq_rightContourIntegral hx] using h

end HardyNearZeros
end
end

/-! ## HardyNearZeros.RightContourRegularity -/
section


/-!
# The logarithmic prefactor in the actual right-contour integral

Checked in the Zeros Result 2 contour continuation. This file proves regularity and the exact
linear-combination identity, rather than defining the integral by that identity.
It does not assert a Stirling expansion or identify a zeta contour integral.
-/

noncomputable section
open MeasureTheory
namespace HardyNearZeros

/-- The literal complex logarithmic prefactor in the manuscript, after
combining log(t/2) - log(pi) as log(t/(2*pi)). -/
def rightContourLogIntegral (A B x alpha : Real) : Complex :=
  ∫ t in A..B,
    (((Real.log (t / (2 * Real.pi)) / 2 : Real) : Complex) +
      Complex.I * ((Real.pi / 4 : Real) : Complex)) *
    (((t / (2 * Real.pi)) ^ alpha : Real) : Complex) *
      rightContourWave x 1 t

/-- This coefficient equality holds on the positive integration interval. -/
theorem rightContour_logCoefficient_eq {t : Real} (ht : 0 < t) :
    (((Real.log (t / 2) / 2 : Real) : Complex) +
      Complex.I * ((Real.pi / 4 : Real) : Complex) -
      ((Real.log Real.pi / 2 : Real) : Complex)) =
    (((Real.log (t / (2 * Real.pi)) / 2 : Real) : Complex) +
      Complex.I * ((Real.pi / 4 : Real) : Complex)) := by
  have hlog : Real.log (t / (2 * Real.pi)) =
      Real.log (t / 2) - Real.log Real.pi := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by field_simp]
    exact Real.log_div (by positivity) Real.pi_pos.ne'
  rw [hlog]
  push_cast
  ring

theorem rightContourWave_norm (x l t : Real) :
    norm (rightContourWave x l t) = 1 := by
  simp [rightContourWave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Continuity is established before using linearity of the integral. -/
theorem rightContourWave_continuousAt {x l t : Real}
    (hx : 0 < x) (hl : 0 < l) (ht : 0 < t) :
    ContinuousAt (rightContourWave x l) t := by
  have harg : ContinuousAt
      (fun u : Real => u * l / (2 * Real.pi * x * Real.exp 1)) t :=
    (continuousAt_id.mul_const l).div_const _
  have hp : 0 < t * l / (2 * Real.pi * x * Real.exp 1) := by positivity
  have hlog := harg.log hp.ne'
  unfold rightContourWave
  exact Complex.continuous_exp.continuousAt.comp
    ((continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_id)).mul
      (Complex.continuous_ofReal.continuousAt.comp hlog))

theorem rightContour_integrand_continuousOn
    {A B x l : Real} (hA : 0 < A) (hx : 0 < x) (hl : 0 < l)
    (alpha : Real) (m : Nat) :
    ContinuousOn (fun t : Real =>
      (((t / (2 * Real.pi)) ^ alpha *
        (Real.log (t / (2 * Real.pi))) ^ m : Real) : Complex) *
      rightContourWave x l t) (Set.Icc A B) := by
  intro t ht
  have htp : 0 < t := lt_of_lt_of_le hA ht.1
  have hb : ContinuousAt (fun u : Real => u / (2 * Real.pi)) t :=
    continuousAt_id.div_const _
  have hpos : 0 < t / (2 * Real.pi) := by positivity
  have ha := (hb.rpow_const (p := alpha) (Or.inl hpos.ne')).mul ((hb.log hpos.ne').pow m)
  exact ((Complex.continuous_ofReal.continuousAt.comp ha).mul
    (rightContourWave_continuousAt hx hl htp)).continuousWithinAt

theorem rightContour_integrand_intervalIntegrable
    {A B x l : Real} (hA : 0 < A) (hAB : A <= B)
    (hx : 0 < x) (hl : 0 < l) (alpha : Real) (m : Nat) :
    IntervalIntegrable (fun t : Real =>
      (((t / (2 * Real.pi)) ^ alpha *
        (Real.log (t / (2 * Real.pi))) ^ m : Real) : Complex) *
      rightContourWave x l t) volume A B := by
  exact ContinuousOn.intervalIntegrable_of_Icc hAB
    (rightContour_integrand_continuousOn hA hx hl alpha m)

/-- Exact decomposition of the actual integral; not an assumed estimate. -/
theorem rightContourLogIntegral_eq
    {A B x : Real} (hA : 0 < A) (hAB : A <= B) (hx : 0 < x)
    (alpha : Real) :
    rightContourLogIntegral A B x alpha =
      (1 / 2 : Complex) * rightContourIntegral A B x 1 alpha 1 +
      (Complex.I * ((Real.pi / 4 : Real) : Complex)) *
        rightContourIntegral A B x 1 alpha 0 := by
  let f : Nat -> Real -> Complex := fun m t =>
    (((t / (2 * Real.pi)) ^ alpha *
      (Real.log (t / (2 * Real.pi))) ^ m : Real) : Complex) *
      rightContourWave x 1 t
  have hf (m : Nat) : IntervalIntegrable (f m) volume A B :=
    rightContour_integrand_intervalIntegrable hA hAB hx (by norm_num) alpha m
  have heq : rightContourLogIntegral A B x alpha =
      ∫ t in A..B, (1 / 2 : Complex) * f 1 t +
        (Complex.I * ((Real.pi / 4 : Real) : Complex)) * f 0 t := by
    unfold rightContourLogIntegral
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [f]
    push_cast
    ring
  rw [heq, intervalIntegral.integral_add
    ((hf 1).const_mul _) ((hf 0).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

end HardyNearZeros
end
end
