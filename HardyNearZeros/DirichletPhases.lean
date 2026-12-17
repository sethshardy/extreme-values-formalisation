import HardyNearZeros.Definitions
import HardySupport.AnalyticLogOnDisk
import HardySupport.SeriesInterchange

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.DirichletGRHAnalytic -/
section



/-! The actual pole-corrected Dirichlet L-function on the GRH half-plane.
No quantitative character-sum estimate is assumed in this module. -/
noncomputable section
namespace HardyNearZeros.DirichletGRHAnalytic
open DirichletCharacter Set Filter Topology

def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

def principalIndicator {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

def regularized {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction

theorem halfPlane_isOpen : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re

theorem LFunction_ne_zero {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ∈ halfPlane) (hp : s ≠ 1 ∨ χ ≠ 1) : χ.LFunction s ≠ 0 := by
  by_cases h1 : s.re < 1
  · intro hz
    have hh := hGRH.2 q χ s (by change 1 / 2 < s.re at hs; linarith) h1 hz
    change 1 / 2 < s.re at hs
    linarith
  · exact χ.LFunction_ne_zero_of_one_le_re hp.symm (le_of_not_gt h1)

theorem regularized_entire {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularized χ) := by
  classical
  by_cases hχ : χ = 1
  · simpa only [regularized, if_pos hχ] using differentiable_LFunctionTrivChar₁ q
  · simpa only [regularized, if_neg hχ] using differentiable_LFunction hχ

theorem regularized_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AnalyticAt ℂ (regularized χ) s := (regularized_entire χ).analyticAt s

theorem regularized_ne_zero {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ∈ halfPlane) : regularized χ s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have hreg : regularized (1 : DirichletCharacter ℂ q) = LFunctionTrivChar₁ q := by simp [regularized]
    rw [hreg]
    by_cases he : s = 1
    · subst s
      exact LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [LFunctionTrivChar₁, Function.update_of_ne he]
      exact mul_ne_zero (sub_ne_zero.mpr he) (LFunction_ne_zero hGRH 1 hs (Or.inl he))
  · simpa only [regularized, if_neg hχ] using LFunction_ne_zero hGRH χ hs (Or.inr hχ)

theorem regularized_logDeriv_analyticAt {q : ℕ} [NeZero q] (hGRH : GRH)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ∈ halfPlane) :
    AnalyticAt ℂ (logDeriv (regularized χ)) s :=
  (regularized_analyticAt χ s).deriv.div (regularized_analyticAt χ s) (regularized_ne_zero hGRH χ hs)

theorem regularized_logDeriv_identity {q : ℕ} [NeZero q] (hGRH : GRH)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ∈ halfPlane) (he : s ≠ 1) :
    logDeriv (regularized χ) s = logDeriv χ.LFunction s + principalIndicator χ / (s - 1) := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have hreg : regularized (1 : DirichletCharacter ℂ q) = LFunctionTrivChar₁ q := by simp [regularized]
    have heq : regularized (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        (fun z => (z - 1) * (1 : DirichletCharacter ℂ q).LFunction z) := by
      filter_upwards [eventually_ne_nhds he] with z hz
      rw [hreg]
      exact Function.update_of_ne hz ..
    have hd := heq.deriv_eq
    have hv : regularized (1 : DirichletCharacter ℂ q) s = (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s :=
      heq.self_of_nhds
    have hInd : principalIndicator (1 : DirichletCharacter ℂ q) = 1 := by simp [principalIndicator]
    rw [logDeriv_apply, hd, hv, hInd]
    rw [deriv_fun_mul (by fun_prop) (differentiableAt_LFunction _ s (Or.inl he)),
      deriv_sub_const, deriv_id'', one_mul]
    unfold logDeriv
    dsimp
    have hn := LFunction_ne_zero hGRH (1 : DirichletCharacter ℂ q) hs (Or.inl he)
    field_simp [sub_ne_zero.mpr he, hn]
    <;> ring
  · simp [regularized, principalIndicator, hχ]

theorem normalized_log_on_disk {q : ℕ} [NeZero q] (hGRH : GRH)
    (χ : DirichletCharacter ℂ q) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball c R ⊆ halfPlane) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧ g c = 0 ∧
      ∀ z ∈ Metric.ball c R,
        HasDerivAt g (logDeriv (regularized χ) z) z ∧
        Complex.exp (g z) = regularized χ z / regularized χ c := by
  exact HardySupport.AnalyticLogOnDisk.exists_normalized_log hR
    (fun z _ => regularized_analyticAt χ z) (fun z hz => regularized_ne_zero hGRH χ (hball hz))

end HardyNearZeros.DirichletGRHAnalytic
end
end

/-! ## HardyNearZeros.CharacterPartialSums -/
section


/-! Uniform elementary cancellation for nonprincipal characters. -/
noncomputable section
namespace HardyNearZeros.CharacterPartialSums
open Finset MeasureTheory Asymptotics Filter

def sumRange {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q)

def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ := sumRange χ ⌊t⌋₊

theorem full_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    sumRange χ q = ∑ j : ZMod q, χ j := by
  have h := Equiv.sum_comp (ZMod.finEquiv q).toEquiv (fun j : ZMod q => χ (j + 1))
  have ht := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) χ
  have he : ∀ i : Fin q, (ZMod.finEquiv q).toEquiv i = (i.val : ZMod q) := by
    intro i
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q =>
      apply Fin.ext
      change i.val = i.val % (q + 1)
      exact (Nat.mod_eq_of_lt i.isLt).symm
  simp only [he] at h
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => χ ((n : ZMod q) + 1)) q] at h
  simpa [sumRange, Nat.cast_add, Nat.cast_one] using h.trans ht

theorem full_period_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    sumRange χ q = 0 := by
  rw [full_period, χ.sum_eq_zero_of_ne_one hχ]

theorem periodic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Function.Periodic (sumRange χ) q := by
  intro N
  rw [add_comm N q, sumRange, sum_range_add]
  have hz := full_period_zero χ hχ
  unfold sumRange at hz
  rw [hz, zero_add]
  apply sum_congr rfl
  intro n _
  simp [Nat.cast_add, add_assoc]

theorem norm_sumRange_le_length {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖sumRange χ N‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range N) (fun n _ => χ.norm_le_one (n + 1))

theorem norm_sumRange_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) : ‖sumRange χ N‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N < q
    · exact (norm_sumRange_le_length χ N).trans (by exact_mod_cast hn.le)
    · have hq : q ≤ N := Nat.le_of_not_gt hn
      have he : N - q + q = N := Nat.sub_add_cancel hq
      rw [← he, periodic χ hχ (N - q)]
      exact ih (N - q) (by have := NeZero.pos q; omega)

theorem sumRange_eq_Icc {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    sumRange χ N = ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    rw [sumRange, sum_range_succ, ← sumRange, ih,
      sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

theorem measurable_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (amplitude χ) := by
  exact (measurable_of_countable (sumRange χ)).comp Nat.measurable_floor

theorem norm_amplitude_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (t : ℝ) : ‖amplitude χ t‖ ≤ q := norm_sumRange_le χ hχ _

theorem sum_isBigO_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod q)) =O[atTop] (fun _ => (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (q : ℝ)
  exact Filter.Eventually.of_forall (fun N => by
    simpa only [← sumRange_eq_Icc, norm_one, mul_one] using norm_sumRange_le χ hχ N)

end HardyNearZeros.CharacterPartialSums
end
end

/-! ## HardyNearZeros.DirichletInterchange -/
section


/-!
# Integration of actual Dirichlet series along a vertical line

Revision 9 draft, checked in the contour continuation. The only local dependency is the independent
SeriesInterchange module. In particular this file does not assume the older
Chebyshev, Abel, contour-estimate, or resonator drafts have been checked.
See scripts/verify_contour_progress.py for compiler and axiom checks.

For sigma > 1 the actual von Mangoldt series equals -zeta'/zeta by Mathlib.
A continuous real height path can be t-delta or delta-t. Each term has the
same norm at every height; the absolute series at sigma is a dominating series.
- Both the integrability of the limit and HasSum of its integrated terms are
  established. Equality of two totalized sums alone would not suffice.
- The function G can be any interval-integrable complex multiplier.
- No GRH or additional research estimate is a premise.
-/

noncomputable section
open MeasureTheory
namespace HardyNearZeros.DirichletInterchange

/-- Real part sigma, with no restriction on the imaginary coordinate. -/
def verticalPoint (sigma y : Real) : Complex :=
  (sigma : Complex) + Complex.I * (y : Complex)

@[simp] theorem verticalPoint_re (sigma y : Real) :
    (verticalPoint sigma y).re = sigma := by
  simp [verticalPoint]

/-- The majorant for a Dirichlet term is independent of height. -/
theorem verticalTerm_norm (a : Nat -> Complex) (sigma y : Real) (n : Nat) :
    norm (LSeries.term a (verticalPoint sigma y) n) =
      norm (LSeries.term a (sigma : Complex) n) := by
  simp only [LSeries.norm_term_eq, verticalPoint_re, Complex.ofReal_re]

/-- Fixed positive bases cause no complex-logarithm branch problem. -/
theorem continuous_verticalTerm (a : Nat -> Complex) (sigma : Real)
    {y : Real -> Real} (hy : Continuous y) (n : Nat) :
    Continuous (fun t => LSeries.term a (verticalPoint sigma (y t)) n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [LSeries.term_zero] using
      (continuous_const : Continuous (fun _ : Real => (0 : Complex)))
  · have hnC : (n : Complex) = 0 -> False := by exact_mod_cast hn
    simp_rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC]
    have hp : Continuous (fun t => verticalPoint sigma (y t)) := by
      unfold verticalPoint
      fun_prop
    exact continuous_const.div
      (Complex.continuous_exp.comp (continuous_const.mul hp))
      (fun _ => Complex.exp_ne_zero _)

/-- Absolute convergence at one point on a vertical line gives a uniform
majorant for the entire line. -/
theorem verticalTerm_norm_summable {a : Nat -> Complex} {sigma : Real}
    (ha : LSeriesSummable a (sigma : Complex)) :
    Summable (fun n => norm (LSeries.term a (sigma : Complex) n)) := by
  have ha' : Summable (LSeries.term a (sigma : Complex)) := ha
  exact ha'.norm

theorem verticalTerm_summable {a : Nat -> Complex} {sigma : Real}
    (ha : LSeriesSummable a (sigma : Complex)) (y : Real) :
    LSeriesSummable a (verticalPoint sigma y) := by
  exact (verticalTerm_norm_summable ha).of_norm_bounded
    (fun n => (verticalTerm_norm a sigma y n).le)

/-- Continuity of the genuine sum along any continuous height path. -/
theorem continuous_verticalLSeries {a : Nat -> Complex} {sigma : Real}
    (ha : LSeriesSummable a (sigma : Complex))
    {y : Real -> Real} (hy : Continuous y) :
    Continuous (fun t => LSeries a (verticalPoint sigma (y t))) := by
  exact continuous_tsum (continuous_verticalTerm a sigma hy)
    (verticalTerm_norm_summable ha)
    (fun n t => (verticalTerm_norm a sigma (y t) n).le)

/-- Limit integrability is a conclusion, not a premise hidden in the exchange. -/
theorem intervalIntegrable_mul_verticalLSeries
    {a : Nat -> Complex} {sigma A B : Real} {G : Real -> Complex}
    (ha : LSeriesSummable a (sigma : Complex))
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    IntervalIntegrable
      (fun t => G t * LSeries a (verticalPoint sigma (y t))) volume A B := by
  exact hG.mul_continuousOn (continuous_verticalLSeries ha hy).continuousOn

/-- Genuine term-by-term integration, including convergence of the result. -/
theorem hasSum_integral_verticalLSeries
    {a : Nat -> Complex} {sigma A B : Real} {G : Real -> Complex}
    (ha : LSeriesSummable a (sigma : Complex))
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    HasSum
      (fun n => intervalIntegral
        (fun t => G t * LSeries.term a (verticalPoint sigma (y t)) n) A B volume)
      (intervalIntegral
        (fun t => G t * LSeries a (verticalPoint sigma (y t))) A B volume) := by
  exact HardySupport.SeriesInterchange.hasSum_intervalIntegral_mul hG
    (fun n => (continuous_verticalTerm a sigma hy n).continuousOn)
    (verticalTerm_norm_summable ha)
    (fun n t _ => (verticalTerm_norm a sigma (y t) n).le)

/-- Equality form of the preceding HasSum statement. -/
theorem integral_verticalLSeries_eq_tsum
    {a : Nat -> Complex} {sigma A B : Real} {G : Real -> Complex}
    (ha : LSeriesSummable a (sigma : Complex))
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    intervalIntegral
        (fun t => G t * LSeries a (verticalPoint sigma (y t))) A B volume =
      tsum (fun n => intervalIntegral
        (fun t => G t * LSeries.term a (verticalPoint sigma (y t)) n) A B volume) := by
  exact (hasSum_integral_verticalLSeries ha hy hG).tsum_eq.symm

/-- Mathlib's actual von Mangoldt coefficients. -/
def mangoldtCoefficient (n : Nat) : Complex :=
  (ArithmeticFunction.vonMangoldt n : Complex)

def negativeZetaLogDerivative (s : Complex) : Complex :=
  -deriv riemannZeta s / riemannZeta s

/-- Convergence here is an existing Mathlib theorem for the actual coefficients. -/
theorem mangoldt_summable {sigma : Real} (hs : 1 < sigma) :
    LSeriesSummable mangoldtCoefficient (sigma : Complex) := by
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)

/-- Identity with the genuine zeta function and derivative. -/
theorem mangoldt_eq_negativeZetaLogDerivative
    {sigma : Real} (hs : 1 < sigma) (y : Real) :
    LSeries mangoldtCoefficient (verticalPoint sigma y) =
      negativeZetaLogDerivative (verticalPoint sigma y) := by
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by simpa using hs)

/-- Records that totalized division is not being used at a zero of zeta. -/
theorem zeta_nonzero_on_vertical {sigma : Real} (hs : 1 < sigma) (y : Real) :
    riemannZeta (verticalPoint sigma y) = 0 -> False := by
  exact riemannZeta_ne_zero_of_one_lt_re (by simpa using hs)

theorem intervalIntegrable_mul_negativeZetaLogDerivative
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    IntervalIntegrable
      (fun t => G t * negativeZetaLogDerivative (verticalPoint sigma (y t)))
      volume A B := by
  have h := intervalIntegrable_mul_verticalLSeries (mangoldt_summable hs) hy hG
  simpa only [mangoldt_eq_negativeZetaLogDerivative hs] using h

/-- The exact logarithmic-derivative interchange used on both vertical sides.
The hypotheses contain no approximation, contour identity, or zero formula. -/
theorem hasSum_integral_negativeZetaLogDerivative
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    HasSum
      (fun n => intervalIntegral
        (fun t => G t * LSeries.term mangoldtCoefficient
          (verticalPoint sigma (y t)) n) A B volume)
      (intervalIntegral
        (fun t => G t * negativeZetaLogDerivative (verticalPoint sigma (y t)))
        A B volume) := by
  have h := hasSum_integral_verticalLSeries (mangoldt_summable hs) hy hG
  simpa only [mangoldt_eq_negativeZetaLogDerivative hs] using h

/-- Absolute convergence of the integrated series on both contour sides. -/
theorem summable_norm_integral_mangoldt
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    Summable (fun n => norm (intervalIntegral
      (fun t => G t * LSeries.term mangoldtCoefficient
        (verticalPoint sigma (y t)) n) A B volume)) := by
  exact (hasSum_integral_negativeZetaLogDerivative hs hy hG).summable.norm

/-- The usual zeta'/zeta sign convention, with the minus outside the series. -/
theorem integral_zetaLogDerivative_eq_neg_tsum
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    {y : Real -> Real} (hy : Continuous y)
    (hG : IntervalIntegrable G volume A B) :
    intervalIntegral (fun t => G t *
        (deriv riemannZeta (verticalPoint sigma (y t)) /
          riemannZeta (verticalPoint sigma (y t)))) A B volume =
      -tsum (fun n => intervalIntegral
        (fun t => G t * LSeries.term mangoldtCoefficient
          (verticalPoint sigma (y t)) n) A B volume) := by
  rw [(hasSum_integral_negativeZetaLogDerivative hs hy hG).tsum_eq]
  simp only [negativeZetaLogDerivative, neg_div, mul_neg,
    intervalIntegral.integral_neg, neg_neg]

end HardyNearZeros.DirichletInterchange
end
end

/-! ## HardyNearZeros.DirichletPhases -/
section


/-!
# Exact coefficient and phase separation after the interchange

Revision 9 draft, repaired on Lean/Mathlib 4.24.0 in the contour continuation.
All coefficient equalities refer to Mathlib's LSeries.term.
Index zero is handled explicitly; it is not a reciprocal-power term at zero.
The height path delta + eta*t covers the right side (eta=1, offset=-delta)
and the reflected left side (eta=-1, offset=delta).
-/

noncomputable section
open MeasureTheory
namespace HardyNearZeros.DirichletInterchange

/-- Unit-norm oscillation n^(-i eta t). -/
def affinePhase (eta : Real) (n : Nat) (t : Real) : Complex :=
  Complex.exp (-Complex.I * (eta : Complex) * (t : Complex) *
    (Real.log (n : Real) : Complex))

theorem affinePhase_norm (eta : Real) (n : Nat) (t : Real) :
    norm (affinePhase eta n t) = 1 := by
  simp only [affinePhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    zero_add, neg_zero, Real.exp_zero]

theorem affinePhase_continuous (eta : Real) (n : Nat) :
    Continuous (affinePhase eta n) := by
  unfold affinePhase
  fun_prop

/-- Rewrite a nonzero-index L-series term using one complex exponential. -/
theorem term_eq_exp (a : Nat -> Complex) (s : Complex) {n : Nat}
    (hn : n = 0 -> False) :
    LSeries.term a s n = a n * Complex.exp (-(Complex.log (n : Complex) * s)) := by
  have hnC : (n : Complex) = 0 -> False := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC]
  simp only [Complex.exp_neg, div_eq_mul_inv]

/-- The imaginary-height factorization is valid also at index zero. -/
theorem term_add_imaginary (a : Nat -> Complex) (s : Complex) (y : Real) (n : Nat) :
    LSeries.term a (s + Complex.I * (y : Complex)) n =
      LSeries.term a s n *
        Complex.exp (-Complex.I * (y : Complex) * (Real.log (n : Real) : Complex)) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul]
  · rw [term_eq_exp a _ hn, term_eq_exp a _ hn]
    have he : -(Complex.log (n : Complex) * (s + Complex.I * (y : Complex))) =
        -(Complex.log (n : Complex) * s) +
          (-Complex.I * (y : Complex) * (Real.log (n : Real) : Complex)) := by
      rw [Complex.natCast_log]
      ring
    rw [he, Complex.exp_add]
    ring

/-- Coefficients at the fixed offset, with all t-dependence in a unit phase. -/
theorem term_affine (a : Nat -> Complex) (sigma delta eta t : Real) (n : Nat) :
    LSeries.term a (verticalPoint sigma (delta + eta * t)) n =
      LSeries.term a (verticalPoint sigma delta) n * affinePhase eta n t := by
  have he : verticalPoint sigma (delta + eta * t) =
      verticalPoint sigma delta + Complex.I * ((eta * t : Real) : Complex) := by
    unfold verticalPoint
    push_cast
    ring
  rw [he, term_add_imaginary]
  simp only [affinePhase, Complex.ofReal_mul, mul_assoc]

/-- Pulling out a coefficient is now an exact identity, not a formal convention. -/
theorem integral_term_affine (a : Nat -> Complex) (sigma delta eta A B : Real)
    (G : Real -> Complex) (n : Nat) :
    intervalIntegral
        (fun t => G t * LSeries.term a (verticalPoint sigma (delta + eta * t)) n)
        A B volume =
      LSeries.term a (verticalPoint sigma delta) n *
        intervalIntegral (fun t => G t * affinePhase eta n t) A B volume := by
  have he : (fun t => G t *
      LSeries.term a (verticalPoint sigma (delta + eta * t)) n) =
      (fun t => LSeries.term a (verticalPoint sigma delta) n *
        (G t * affinePhase eta n t)) := by
    funext t
    rw [term_affine]
    ring
  rw [he, intervalIntegral.integral_const_mul]

/-- Actual coefficients multiplying actual integrals, with HasSum convergence. -/
theorem hasSum_mangoldt_affine_integrals
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    (delta eta : Real) (hG : IntervalIntegrable G volume A B) :
    HasSum
      (fun n => LSeries.term mangoldtCoefficient (verticalPoint sigma delta) n *
        intervalIntegral (fun t => G t * affinePhase eta n t) A B volume)
      (intervalIntegral (fun t => G t * negativeZetaLogDerivative
        (verticalPoint sigma (delta + eta * t))) A B volume) := by
  have hy : Continuous (fun t : Real => delta + eta * t) := by fun_prop
  have h := hasSum_integral_negativeZetaLogDerivative hs hy hG
  simpa only [integral_term_affine] using h

/-- Absolute convergence survives coefficient extraction. -/
theorem summable_norm_mangoldt_affine_integrals
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    (delta eta : Real) (hG : IntervalIntegrable G volume A B) :
    Summable (fun n => norm (LSeries.term mangoldtCoefficient
      (verticalPoint sigma delta) n *
        intervalIntegral (fun t => G t * affinePhase eta n t) A B volume)) := by
  exact (hasSum_mangoldt_affine_integrals hs delta eta hG).summable.norm

/-- Standard sign convention for zeta'/zeta. -/
theorem integral_zetaLogDerivative_affine
    {sigma A B : Real} {G : Real -> Complex} (hs : 1 < sigma)
    (delta eta : Real) (hG : IntervalIntegrable G volume A B) :
    intervalIntegral (fun t => G t *
        (deriv riemannZeta (verticalPoint sigma (delta + eta * t)) /
          riemannZeta (verticalPoint sigma (delta + eta * t)))) A B volume =
      -tsum (fun n => LSeries.term mangoldtCoefficient
        (verticalPoint sigma delta) n *
          intervalIntegral (fun t => G t * affinePhase eta n t) A B volume) := by
  rw [(hasSum_mangoldt_affine_integrals hs delta eta hG).tsum_eq]
  simp only [negativeZetaLogDerivative, neg_div, mul_neg,
    intervalIntegral.integral_neg, neg_neg]

end HardyNearZeros.DirichletInterchange
end
end
