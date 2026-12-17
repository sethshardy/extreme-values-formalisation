import HardyNearZeros.DirichletPhases
import HardySupport.BoundedMellin
import HardyNearZeros.ZetaRegularParts
import HardySupport.RectangleResidues
import HardySupport.WeightedLogDerivativeRegularPart
import HardySupport.LogDerivativePole
import HardySupport.LocalLogDerivativeDisk
import HardySupport.AnalyticLogOnDisk
import HardySupport.RegularizedReciprocal
import HardySupport.MultiplicityEnumeration

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.CharacterPositiveGrowth -/
section




/-! Polynomial growth of the actual Dirichlet L-function on Re(s)>0.
The nonprincipal case is obtained from bounded partial sums and analytic
continuation; the principal case reuses Mathlib's finite Euler factors. -/
noncomputable section
namespace HardyNearZeros.CharacterPositiveGrowth
open Set Filter Topology MeasureTheory Complex DirichletCharacter
open CharacterPartialSums

def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * HardySupport.BoundedMellin.integral (amplitude χ) s

theorem transform_analytic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (transform χ) {s : ℂ | 0 < s.re} := by
  exact analyticOnNhd_id.mul (HardySupport.BoundedMellin.analyticOnNhd_integral
    (by positivity : 0 ≤ (q : ℝ)) (measurable_amplitude χ) (norm_amplitude_le χ hχ))

theorem transform_eq_LFunction_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) : transform χ s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  have ho := sum_isBigO_one χ hχ
  have ho' : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by simpa only [Real.rpow_zero] using ho
  rw [LSeries_eq_mul_integral (fun n : ℕ => χ (n : ZMod q)) (r := 0)
    le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs) ho']
  unfold transform HardySupport.BoundedMellin.integral
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [amplitude, sumRange_eq_Icc]

theorem transform_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : transform χ s = χ.LFunction s := by
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (χ.differentiable_LFunction hχ).analyticAt s
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (transform_analytic χ hχ) hL (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num) _ hs
  have he : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [he] with z hz using transform_eq_LFunction_right χ hχ hz

theorem nonprincipal_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [← transform_eq_LFunction χ hχ hs, transform, norm_mul]
  have hh := mul_le_mul_of_nonneg_left
    (HardySupport.BoundedMellin.norm_integral_le (by positivity : 0 ≤ (q : ℝ))
      (norm_amplitude_le χ hχ) hs) (norm_nonneg s)
  exact hh.trans_eq (by ring)

theorem euler_factor_bound {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖1 - (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) := by
  have hn : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by simpa)
  have hh := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-s))
  simp only [norm_one] at hh
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith

theorem euler_product_bound (q : ℕ) [NeZero q] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (q : ℝ) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun p hp => euler_factor_bound (Nat.prime_of_mem_primeFactors hp) hs)
    _ ≤ q := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

theorem principal_bound {q : ℕ} [NeZero q] {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ q).LFunction s‖ ≤
      (q : ℝ) * (1 / 2 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by
  rw [← LFunctionTrivChar, LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
  exact mul_le_mul (euler_product_bound q hs.le) (ZetaPositiveGrowth.norm_zeta_le hs hs1)
    (norm_nonneg _) (by positivity)

theorem bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * (1 / 2 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by
  by_cases hχ : χ = 1
  · subst χ
    exact principal_bound hs hs1
  · have hh := nonprincipal_bound χ hχ hs
    have hinv : 0 ≤ 1 / ‖s - 1‖ := by positivity
    have hq : 0 ≤ (q : ℝ) := by positivity
    apply hh.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hq

end HardyNearZeros.CharacterPositiveGrowth
end
end

/-! ## HardyNearZeros.DirichletMangoldtSeries -/
section



/-! The actual character-twisted Mangoldt series and a conductor-independent
majorant for L'/L on the right Perron line. No GRH is needed here. -/
noncomputable section
namespace HardyNearZeros.DirichletMangoldtSeries
open Filter Topology

def term {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun k => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) s (n + 1)

theorem norm_term_le {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    ‖term χ s n‖ ≤ mangoldtDirichletWeight s.re n := by
  unfold term
  rw [LSeries.norm_term_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simp only [Nat.add_one_ne_zero, if_false]
  have hh := mul_le_mul_of_nonneg_right (χ.norm_le_one ((n + 1 : ℕ) : ZMod q))
    (show 0 ≤ ArithmeticFunction.vonMangoldt (n + 1) from ArithmeticFunction.vonMangoldt_nonneg)
  simp only [one_mul] at hh
  unfold mangoldtDirichletWeight positiveDirichletWeight
  simpa only [div_eq_mul_inv, one_mul] using div_le_div_of_nonneg_right hh
    (Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) s.re)

theorem summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (term χ s) :=
  (mangoldt_mass_comparison hs).1.of_norm_bounded (norm_term_le χ s)

theorem tsum_eq_LSeries {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    (∑' n, term χ s n) =
      LSeries (fun k => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) s := by
  have hsum : LSeriesSummable
      (fun k => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) s :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hh := hsum.tsum_eq_zero_add
  simpa [term, LSeries] using hh.symm

theorem tsum_eq_neg_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : (∑' n, term χ s n) = -logDeriv χ.LFunction s := by
  rw [tsum_eq_LSeries χ hs]
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
  simpa only [neg_div] using χ.LSeries_twist_vonMangoldt_eq hs

theorem norm_logDeriv_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖logDeriv χ.LFunction s‖ ≤ mangoldtDirichletMass s.re := by
  have hh := tsum_of_norm_bounded (mangoldt_mass_comparison hs).1.hasSum (norm_term_le χ s)
  rw [tsum_eq_neg_logDeriv χ hs, norm_neg] at hh
  exact hh

theorem eventually_uniform_right_line : ∀ᶠ T : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ),
      let s : ℂ := ((1 + 1 / Real.log T : ℝ) : ℂ) + Complex.I * (y : ℂ)
      χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤
        (2 * mangoldtChebyshevConstant) * Real.log T := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log,
    eventually_gt_atTop (2 : ℝ)] with T hm hT
  intro q _ χ y
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hs : 1 < (((1 + 1 / Real.log T : ℝ) : ℂ) + Complex.I * (y : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    linarith [one_div_pos.mpr hlog]
  refine ⟨χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.one_re] at hh
    linarith)) hs.le, ?_⟩
  have hh := norm_logDeriv_le_mass χ hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at hh
  exact hh.trans hm.2

end HardyNearZeros.DirichletMangoldtSeries
end
end

/-! ## HardyNearZeros.DirichletPerronContour -/
section




/-! Exact GRH Perron contour identity for the actual Dirichlet L-function.
Quantitative truncation and contour-error estimates are not asserted here. -/
noncomputable section
namespace HardyNearZeros.DirichletPerronContour
open DirichletGRHAnalytic Filter Topology Set
open HardySupport.RectangleBoundary HardySupport.RectangleResidues

def weight (x : ℝ) (s : ℂ) : ℂ := Complex.exp (s * (Real.log x : ℂ)) / s
def integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  weight x s * (-logDeriv χ.LFunction s)

theorem weight_analyticAt (x : ℝ) {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℂ (weight x) s := by
  apply AnalyticAt.div _ analyticAt_id hs
  exact Complex.differentiable_exp.analyticAt _ |>.comp (analyticAt_id.mul analyticAt_const)

theorem weight_one {x : ℝ} (hx : 0 < x) : weight x 1 = (x : ℂ) := by
  simp only [weight, one_mul, div_one, ← Complex.ofReal_exp, Real.exp_log hx]

theorem transform_identity {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ∈ halfPlane) (he : s ≠ 1) :
    -logDeriv χ.LFunction s = -logDeriv (regularized χ) s + principalIndicator χ / (s - 1) := by
  rw [regularized_logDeriv_identity hGRH χ hs he]
  ring

theorem local_regular_part {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 < x) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧
      (fun s => integrand χ x s - (principalIndicator χ * (x : ℂ)) / (s - 1)) =ᶠ[𝓝[≠] 1] G := by
  let G := fun s => -(weight x s * logDeriv (regularized χ) s) +
    principalIndicator χ * dslope (weight x) 1 s
  have hw := weight_analyticAt x (by norm_num : (1 : ℂ) ≠ 0)
  refine ⟨G, (hw.mul (regularized_logDeriv_analyticAt hGRH χ (by norm_num [halfPlane]))).neg.add
    (analyticAt_const.mul (HardySupport.WeightedLogDerivativeRegularPart.analyticAt_dslope hw)), ?_⟩
  have hh : halfPlane ∈ 𝓝 (1 : ℂ) := halfPlane_isOpen.mem_nhds (by norm_num [halfPlane])
  have hH : ∀ᶠ s : ℂ in 𝓝 1, s ∈ halfPlane := hh
  filter_upwards [hH.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs he
  have hd : (s - 1) * dslope (weight x) 1 s = weight x s - (x : ℂ) := by
    simpa only [smul_eq_mul, weight_one hx] using sub_smul_dslope (weight x) 1 s
  unfold integrand G
  rw [transform_identity hGRH χ hs he]
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr he
  field_simp
  linear_combination -(principalIndicator χ) * hd

theorem contour_identity {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x a b c d : ℝ} (hx : 0 < x) (ha : 1 / 2 < a) (ha1 : a < 1) (hb : 1 < b)
    (hc : c < 0) (hd : 0 < d) :
    HardySupport.RectangleKernel.boundaryIntegral (integrand χ x) a b c d =
      (2 * Real.pi * Complex.I) * (principalIndicator χ * (x : ℂ)) := by
  let poles : Finset ℂ := {1}
  have hpos : ∀ s ∈ closedRect a b c d, 0 < s.re := by
    intro s hs
    have hh := hs.1.1
    linarith
  have hhalf : ∀ s ∈ closedRect a b c d, s ∈ halfPlane := by
    intro s hs
    exact ha.trans_le hs.1.1
  have hdiff : ∀ s ∈ closedRect a b c d, s ∉ poles → DifferentiableAt ℂ (integrand χ x) s := by
    intro s hs hnp
    have he : s ≠ 1 := by simpa [poles] using hnp
    have hL : AnalyticAt ℂ χ.LFunction s := by
      apply DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1})
      · intro z hz
        exact (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
      · exact isOpen_ne.mem_nhds he
    have hlog : AnalyticAt ℂ (logDeriv χ.LFunction) s :=
      hL.deriv.div hL (LFunction_ne_zero hGRH χ (hhalf s hs) (Or.inl he))
    simpa only [integrand, Pi.mul_apply, Pi.neg_apply] using
      ((weight_analyticAt x (Complex.ne_zero_of_re_pos (hpos s hs))).mul hlog.neg).differentiableAt
  have hreg : ∀ p ∈ poles, ∃ G : ℂ → ℂ, ContinuousAt G p ∧
      (fun w => integrand χ x w - (principalIndicator χ * (x : ℂ)) / (w - p)) =ᶠ[𝓝[≠] p] G := by
    intro p hp
    have hp1 : p = 1 := by simpa [poles] using hp
    subst p
    obtain ⟨G, hg, heq⟩ := local_regular_part hGRH χ hx
    exact ⟨G, hg.continuousAt, heq⟩
  have hh := integral_eq_sum_residues (s := poles) (fun _ => principalIndicator χ * (x : ℂ))
    (show a ≤ b by linarith) (show c ≤ d by linarith)
    (by
      intro p hp
      have he : p = 1 := by simpa only [poles, Finset.mem_singleton] using hp
      subst p
      simpa only [Complex.one_re, Complex.one_im] using And.intro ha1 ⟨hb, hc, hd⟩)
    hdiff hreg
  simpa [poles] using hh

end HardyNearZeros.DirichletPerronContour
end
end

/-! ## HardyNearZeros.DirichletRightBounds -/
section


/-! Uniform upper and lower L-function bounds on the initial Perron line.
The inverse bound uses the actual Moebius-twisted series, not nonvanishing
alone. Every constant here is independent of the conductor and character. -/
noncomputable section
namespace HardyNearZeros.DirichletRightBounds
open scoped LSeries.notation ArithmeticFunction.Moebius
open DirichletCharacter

def majorant (σ : ℝ) : ℝ := ∑' n, positiveDirichletWeight σ n

theorem norm_LSeries_le {f : ℕ → ℂ} (hf : ∀ n ≠ 0, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : ‖LSeries f s‖ ≤ majorant s.re := by
  have hterm : ∀ n : ℕ, ‖LSeries.term f s (n + 1)‖ ≤ positiveDirichletWeight s.re n := by
    intro n
    rw [LSeries.norm_term_eq]
    simp only [Nat.add_one_ne_zero, if_false]
    unfold positiveDirichletWeight
    exact div_le_div_of_nonneg_right (hf (n + 1) (by omega)) (by positivity)
  have hsum := LSeriesSummable_of_bounded_of_one_lt_re hf hs
  have he := hsum.tsum_eq_zero_add
  have hh := tsum_of_norm_bounded (positiveDirichletWeight_summable hs).hasSum hterm
  have hshift : (∑' n, LSeries.term f s (n + 1)) = LSeries f s := by
    simpa only [LSeries.term_zero, zero_add, LSeries] using he.symm
  rw [hshift] at hh
  exact hh

theorem majorant_pos {σ : ℝ} (hσ : 1 < σ) : 0 < majorant σ := by
  have hh := (positiveDirichletWeight_summable hσ).le_tsum 0
    (fun _ _ => positiveDirichletWeight_nonneg σ _)
  have he : positiveDirichletWeight σ 0 = 1 := by simp [positiveDirichletWeight]
  rw [he] at hh
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh

theorem majorant_antitone {σ τ : ℝ} (hσ : 1 < σ) (hστ : σ ≤ τ) : majorant τ ≤ majorant σ := by
  apply Summable.tsum_le_tsum _ (positiveDirichletWeight_summable (hσ.trans_le hστ))
    (positiveDirichletWeight_summable hσ)
  intro n
  unfold positiveDirichletWeight
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) hστ

theorem norm_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖χ.LFunction s‖ ≤ majorant s.re := by
  rw [χ.LFunction_eq_LSeries hs]
  exact norm_LSeries_le (fun n _ => χ.norm_le_one (n : ZMod q)) hs

theorem norm_inverse_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖(χ.LFunction s)⁻¹‖ ≤ majorant s.re := by
  have hcoeff : ∀ n : ℕ, n ≠ 0 → ‖(χ (n : ZMod q)) * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    intro n _
    rw [norm_mul]
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) hm
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have he : (χ.LFunction s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ)) s := by
    rw [χ.LFunction_eq_LSeries hs]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [he]
  exact norm_LSeries_le hcoeff hs

theorem two_sided_uniform_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 ≤ s.re) :
    1 / majorant 2 ≤ ‖χ.LFunction s‖ ∧ ‖χ.LFunction s‖ ≤ majorant 2 := by
  have hs1 : 1 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hM := majorant_pos (by norm_num : (1 : ℝ) < 2)
  have hmon := majorant_antitone (by norm_num : (1 : ℝ) < 2) hs
  have hl := (norm_inverse_LFunction_le χ hs1).trans hmon
  rw [norm_inv] at hl
  have hn : 0 < ‖χ.LFunction s‖ := norm_pos_iff.mpr
    (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hh := congrArg Complex.re he; simp only [Complex.one_re] at hh; linarith)) hs1.le)
  refine ⟨?_, (norm_LFunction_le χ hs1).trans hmon⟩
  exact (one_div_le hn hM).mp (by simpa only [one_div] using hl)

end HardyNearZeros.DirichletRightBounds
end
end

/-! ## HardyNearZeros.CharacterRegularizedGrowth -/
section



/-! Uniform polynomial bounds for the entire pole-corrected L-function,
including its value at the removed principal pole. -/
noncomputable section
namespace HardyNearZeros.CharacterRegularizedGrowth
open DirichletCharacter DirichletGRHAnalytic Complex

theorem principal_bound (q : ℕ) [NeZero q] {s : ℂ} (hs : 0 < s.re) :
    ‖LFunctionTrivChar₁ q s‖ ≤
      (q : ℝ) * (1 + ‖s - 1‖) * (1 + ‖s‖ / s.re) := by
  have hq : 0 ≤ (q : ℝ) := by positivity
  by_cases he : s = 1
  · subst s
    have hh := CharacterPositiveGrowth.euler_product_bound q (s := (1 : ℂ)) (by norm_num)
    norm_num only [LFunctionTrivChar₁, Function.update_self, cpow_neg_one,
      sub_self, norm_zero, norm_one, Complex.one_re, div_one] at hh ⊢
    exact hh.trans (by linarith)
  · rw [LFunctionTrivChar₁, Function.update_of_ne he, norm_mul]
    have hh := mul_le_mul_of_nonneg_left (CharacterPositiveGrowth.principal_bound (q := q) hs he)
      (norm_nonneg (s - 1))
    have hn : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
    have hc : ‖s - 1‖ * ((q : ℝ) * (1 / 2 + 1 / ‖s - 1‖ + ‖s‖ / s.re)) =
        (q : ℝ) * (‖s - 1‖ / 2 + 1 + ‖s - 1‖ * (‖s‖ / s.re)) := by
      field_simp
      <;> ring
    rw [hc] at hh
    have hfrac : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
    have hb : ‖s - 1‖ / 2 + 1 + ‖s - 1‖ * (‖s‖ / s.re) ≤
        (1 + ‖s - 1‖) * (1 + ‖s‖ / s.re) := by nlinarith [norm_nonneg (s - 1)]
    exact hh.trans (by convert mul_le_mul_of_nonneg_left hb hq using 1 <;> ring)

theorem bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    ‖regularized χ s‖ ≤ (q : ℝ) * (1 + ‖s - 1‖) * (1 + ‖s‖ / s.re) := by
  classical
  by_cases hχ : χ = 1
  · simpa only [regularized, if_pos hχ] using principal_bound q hs
  · simp only [regularized, if_neg hχ]
    have hh := CharacterPositiveGrowth.nonprincipal_bound χ hχ hs
    have hfrac : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
    have hn : 0 ≤ ‖s - 1‖ := norm_nonneg _
    have hq : 0 ≤ (q : ℝ) := by positivity
    have hb : ‖s‖ / s.re ≤ (1 + ‖s - 1‖) * (1 + ‖s‖ / s.re) := by
      nlinarith [mul_nonneg hn hfrac]
    exact hh.trans (by convert mul_le_mul_of_nonneg_left hb hq using 1 <;> ring)

theorem disk_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) {s : ℂ}
    (hs : s ∈ Metric.closedBall ((2 : ℂ) + (T : ℂ) * Complex.I) (7 / 4)) :
    ‖regularized χ s‖ ≤ 4 * (q : ℝ) * (|T| + 6) ^ 2 := by
  have hd : ‖s - ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ 7 / 4 := hs
  have hr := (Complex.abs_re_le_norm _).trans hd
  have hσ : (1 / 4 : ℝ) ≤ s.re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero, Complex.re_ofNat] at hr
    linarith [(abs_le.mp hr).1]
  have hs0 : 0 < s.re := by linarith
  have hc : ‖(2 : ℂ) + (T : ℂ) * Complex.I‖ ≤ 2 + |T| := by
    simpa using norm_add_le (2 : ℂ) ((T : ℂ) * Complex.I)
  have hsn : ‖s‖ ≤ |T| + 15 / 4 := by
    have hh := norm_add_le (s - ((2 : ℂ) + (T : ℂ) * Complex.I))
      ((2 : ℂ) + (T : ℂ) * Complex.I)
    rw [sub_add_cancel] at hh
    linarith
  have hu : 1 + ‖s - 1‖ ≤ |T| + 6 := by
    have hh := norm_sub_le s (1 : ℂ)
    simp only [norm_one] at hh
    linarith
  have hi : 1 / s.re ≤ 4 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hσ
    norm_num at hh
    simpa only [one_div] using hh
  have hv : 1 + ‖s‖ / s.re ≤ 4 * (|T| + 6) := by
    have hh := mul_le_mul_of_nonneg_left hi (norm_nonneg s)
    simp only [mul_one_div] at hh
    linarith
  have hp := mul_le_mul hu hv (by positivity : 0 ≤ 1 + ‖s‖ / s.re) (by positivity : 0 ≤ |T| + 6)
  exact (bound χ hs0).trans (by
    convert mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (q : ℝ)) using 1 <;> ring)

theorem center_lower_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    1 / DirichletRightBounds.majorant 2 ≤ ‖regularized χ ((2 : ℂ) + (T : ℂ) * Complex.I)‖ := by
  classical
  let s : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  have hs : s.re = 2 := by simp [s]
  have hh := (DirichletRightBounds.two_sided_uniform_bound χ (by rw [hs])).1
  by_cases hχ : χ = 1
  · have he : s ≠ 1 := by intro he; have he' := congrArg Complex.re he; rw [hs] at he'; norm_num at he'
    have hr : 1 ≤ ‖s - 1‖ := by
      have h := Complex.abs_re_le_norm (s - 1)
      norm_num [Complex.sub_re, hs] at h
      exact h
    change 1 / DirichletRightBounds.majorant 2 ≤ ‖regularized χ s‖
    rw [regularized, if_pos hχ]
    change 1 / DirichletRightBounds.majorant 2 ≤ ‖LFunctionTrivChar₁ q s‖
    rw [LFunctionTrivChar₁, Function.update_of_ne he, norm_mul]
    have heq : χ.LFunction s = LFunctionTrivChar q s := by rw [hχ]
    rw [heq] at hh
    exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) hr)
  · simpa only [regularized, if_neg hχ] using hh

end HardyNearZeros.CharacterRegularizedGrowth
end
end

/-! ## HardyNearZeros.CharacterAnalyticZeros -/
section



/-! Actual finite zero sets and analytic multiplicities for the entire
pole-corrected Dirichlet L-function. No GRH or zero-count estimate is assumed. -/
noncomputable section
namespace HardyNearZeros.CharacterAnalyticZeros
open Set Filter Topology Metric DirichletGRHAnalytic

def center (T : ℝ) : ℂ := 2 + (T : ℂ) * Complex.I

theorem center_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    regularized χ (center T) ≠ 0 := by
  have hh := CharacterRegularizedGrowth.center_lower_bound χ T
  have hp := DirichletRightBounds.majorant_pos (by norm_num : (1 : ℝ) < 2)
  intro he
  rw [show (2 : ℂ) + (T : ℂ) * Complex.I = center T from rfl, he, norm_zero] at hh
  linarith [one_div_pos.mpr hp]

theorem order_ne_top {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    analyticOrderAt (regularized χ) s ≠ ⊤ := by
  intro htop
  have ha : AnalyticOnNhd ℂ (regularized χ) univ := fun z _ => regularized_analyticAt χ z
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ s) (analyticOrderAt_eq_top.mp htop)
  exact center_ne_zero χ 0 (hz (mem_univ _))

theorem multiplicity_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : regularized χ s = 0) : 0 < (analyticOrderAt (regularized χ) s).toNat := by
  apply Nat.pos_of_ne_zero
  intro hh
  rcases ENat.toNat_eq_zero.mp hh with hz | htop
  · exact (analyticOrderAt_ne_zero.mpr ⟨regularized_analyticAt χ s, hs⟩) hz
  · exact order_ne_top χ s htop

theorem finite_zeros_in_compact {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) : {z : ℂ | z ∈ K ∧ regularized χ z = 0}.Finite := by
  by_contra hinf
  have hi : {z : ℂ | z ∈ K ∧ regularized χ z = 0}.Infinite := hinf
  obtain ⟨z, _, hacc⟩ := hi.exists_accPt_of_subset_isCompact hK (fun _ hz => hz.1)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, regularized χ w = 0 :=
    (frequently_mem_iff_neBot.mpr hacc).mono (fun w hw => hw.2)
  have ha : AnalyticOnNhd ℂ (regularized χ) univ := fun z _ => regularized_analyticAt χ z
  have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z) hfreq
  exact center_ne_zero χ 0 (hz (mem_univ _))

def zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  (finite_zeros_in_compact χ (isCompact_closedBall (center T) (27 / 16))).toFinset

theorem mem_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) :
    s ∈ zeros χ T ↔ s ∈ closedBall (center T) (27 / 16) ∧ regularized χ s = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, mem_setOf_eq]

theorem card_le_multiplicity_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (zeros χ T).card ≤ ∑ z ∈ zeros χ T, (analyticOrderAt (regularized χ) z).toNat := by
  calc
    _ = ∑ _z ∈ zeros χ T, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun z hz => multiplicity_pos χ ((mem_zeros χ T z).1 hz).2)

theorem box_in_disk {T : ℝ} {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re) (hre1 : s.re ≤ 1)
    (him : |s.im - T| ≤ 1 / 2) : s ∈ closedBall (center T) (27 / 16) := by
  have hr : |s.re - 2| ≤ (3 / 2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr2 : (s.re - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := (sq_le_sq).mpr (by norm_num; exact hr)
  have hi2 : (s.im - T) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq).mpr (by simpa using him)
  change ‖s - center T‖ ≤ 27 / 16
  rw [Complex.norm_def]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num, ?_⟩
  norm_num only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, center,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, add_zero, zero_add, mul_one]
  nlinarith

theorem logDerivative_residue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Tendsto (fun w => (w - s) * logDeriv (regularized χ) w) (𝓝[≠] s)
      (𝓝 ((analyticOrderAt (regularized χ) s).toNat : ℂ)) :=
  HardySupport.LogDerivativePole.limit_of_finite_order (regularized_analyticAt χ s) (order_ne_top χ s)

end HardyNearZeros.CharacterAnalyticZeros
end
end

/-! ## HardyNearZeros.CharacterNormalizedLocalLog -/
section



/-! Uniform local partial fractions in normalized disk coordinates.
Every analytic and growth hypothesis is proved for the actual L-function. -/
noncomputable section
namespace HardyNearZeros.CharacterNormalizedLocalLog
open Metric DirichletGRHAnalytic CharacterAnalyticZeros

def affine (T : ℝ) (w : ℂ) : ℂ := center T + (7 / 4 : ℂ) * w
def normalized {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ) : ℂ :=
  regularized χ (affine T w) / regularized χ (center T)
def scale (q : ℕ) (T : ℝ) : ℝ := (q : ℝ) * (|T| + 6)
def growthConstant : ℝ := 4 * (DirichletRightBounds.majorant 2 + 1)
def majorant (q : ℕ) (T : ℝ) : ℝ := growthConstant * (scale q T) ^ 2
def logConstant : ℝ := 2 + 2 * Real.log growthConstant

theorem growthConstant_gt_one : 1 < growthConstant := by
  have hp := DirichletRightBounds.majorant_pos (by norm_num : (1 : ℝ) < 2)
  unfold growthConstant
  linarith

theorem scale_ge_six (q : ℕ) [NeZero q] (T : ℝ) : 6 ≤ scale q T := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hh := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ |T| + 6)
  dsimp [scale]
  linarith [abs_nonneg T]

theorem majorant_gt_one (q : ℕ) [NeZero q] (T : ℝ) : 1 < majorant q T := by
  have hs := scale_ge_six q T
  have hg := growthConstant_gt_one
  unfold majorant
  nlinarith [mul_pos (by linarith : 0 < growthConstant) (sq_pos_of_pos (by linarith : 0 < scale q T))]

theorem logConstant_pos : 0 < logConstant := by
  have hp := Real.log_pos growthConstant_gt_one
  unfold logConstant
  linarith

theorem log_majorant_le (q : ℕ) [NeZero q] (T : ℝ) :
    Real.log (majorant q T) ≤ logConstant * Real.log (scale q T) := by
  have hs := scale_ge_six q T
  have hs0 : 0 < scale q T := by linarith
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hl : (1 / 2 : ℝ) ≤ Real.log (scale q T) :=
    htwo.trans (Real.log_le_log (by norm_num) (by linarith))
  have hg := (Real.log_pos growthConstant_gt_one).le
  rw [majorant, Real.log_mul (by linarith [growthConstant_gt_one] : growthConstant ≠ 0)
    (pow_ne_zero 2 hs0.ne'), Real.log_pow]
  unfold logConstant
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hl hg]

theorem affine_mem_disk (T : ℝ) {w : ℂ} (hw : w ∈ closedBall 0 1) :
    affine T w ∈ closedBall (center T) (7 / 4) := by
  have hn : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
  change ‖affine T w - center T‖ ≤ 7 / 4
  simp only [affine, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_ofNat]
  nlinarith

theorem analytic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    AnalyticOnNhd ℂ (normalized χ T) (closedBall 0 1) := by
  intro w _
  exact ((regularized_analyticAt χ (affine T w)).comp
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).div analyticAt_const (center_ne_zero χ T)

theorem at_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : normalized χ T 0 = 1 := by
  simp only [normalized, affine, mul_zero, add_zero, div_self (center_ne_zero χ T)]

theorem norm_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {w : ℂ} (hw : w ∈ closedBall 0 1) : ‖normalized χ T w‖ ≤ majorant q T := by
  have hB := DirichletRightBounds.majorant_pos (by norm_num : (1 : ℝ) < 2)
  have hc := CharacterRegularizedGrowth.center_lower_bound χ T
  have hn : 0 < ‖regularized χ (center T)‖ := norm_pos_iff.mpr (center_ne_zero χ T)
  have hnum := CharacterRegularizedGrowth.disk_bound χ T (affine_mem_disk T hw)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hG : 0 ≤ growthConstant := by linarith [growthConstant_gt_one]
  have hBG : 4 * DirichletRightBounds.majorant 2 ≤ growthConstant := by unfold growthConstant; linarith
  rw [normalized, norm_div]
  calc
    _ ≤ (4 * (q : ℝ) * (|T| + 6) ^ 2) / ‖regularized χ (center T)‖ :=
      div_le_div_of_nonneg_right hnum hn.le
    _ ≤ (4 * (q : ℝ) * (|T| + 6) ^ 2) / (1 / DirichletRightBounds.majorant 2) :=
      div_le_div_of_nonneg_left (by positivity) (one_div_pos.mpr hB) hc
    _ = 4 * DirichletRightBounds.majorant 2 * (q : ℝ) * (|T| + 6) ^ 2 := by field_simp <;> ring
    _ ≤ growthConstant * (q : ℝ) * (|T| + 6) ^ 2 := by
      convert mul_le_mul_of_nonneg_right hBG (by positivity : 0 ≤ (q : ℝ) * (|T| + 6) ^ 2) using 1 <;> ring
    _ ≤ growthConstant * (q : ℝ) ^ 2 * (|T| + 6) ^ 2 := by
      convert mul_le_mul_of_nonneg_left hq2 (mul_nonneg hG (sq_nonneg (|T| + 6))) using 1 <;> ring
    _ = majorant q T := by unfold majorant scale; ring

def zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  (HardySupport.LocalLogDerivative.finiteSetOfZeros_mono (by norm_num : (27 / 28 : ℝ) < 1)
    (HardySupport.LocalLogDerivativeDisk.finite_zeros (analytic χ T)
      (by rw [at_zero]; exact one_ne_zero))).toFinset

theorem mem_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ) :
    w ∈ zeros χ T ↔ ‖w‖ ≤ 27 / 28 ∧ regularized χ (affine T w) = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, HardySupport.LocalLogDerivative.SetOfZeros,
    Set.mem_setOf_eq, normalized, div_eq_zero_iff, center_ne_zero, or_false]

def errorConstant : ℝ :=
  16 * (27 / 28 : ℝ) ^ 2 / (27 / 28 - 13 / 14) ^ 3 +
    1 / (((111 / 112 : ℝ) ^ 2 / (55 / 56) - 55 / 56) * Real.log ((111 / 112) / (55 / 56)))

theorem errorConstant_pos : 0 < errorConstant := by
  have hl : 0 < Real.log ((111 / 112 : ℝ) / (55 / 56)) := Real.log_pos (by norm_num)
  unfold errorConstant
  positivity

theorem raw_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 13 / 14) (hne : regularized χ (affine T w) ≠ 0) :
    ‖logDeriv (normalized χ T) w - ∑ ρ ∈ zeros χ T,
      (analyticOrderNatAt (normalized χ T) ρ : ℂ) / (w - ρ)‖ ≤
        errorConstant * Real.log (majorant q T) := by
  exact HardySupport.LocalLogDerivativeDisk.bound (r' := 13 / 14) (r := 27 / 28)
    (R' := 55 / 56) (R := 111 / 112) (majorant_gt_one q T)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (27 / 28 : ℝ) < 55 / 56)
    (by norm_num : (55 / 56 : ℝ) < 111 / 112) (by norm_num)
    (analytic χ T) (at_zero χ T)
    (fun z hz => norm_bound χ T (by
      simpa only [mem_closedBall, dist_zero_right] using hz.trans (by norm_num : (111 / 112 : ℝ) ≤ 1)))
    (by simpa only [mem_closedBall, dist_zero_right] using hw)
    (div_ne_zero hne (center_ne_zero χ T))

theorem bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 13 / 14) (hne : regularized χ (affine T w) ≠ 0) :
    ‖logDeriv (normalized χ T) w - ∑ ρ ∈ zeros χ T,
      (analyticOrderNatAt (normalized χ T) ρ : ℂ) / (w - ρ)‖ ≤
        (errorConstant * logConstant) * Real.log (scale q T) := by
  exact (raw_bound χ T hw hne).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (log_majorant_le q T) errorConstant_pos.le)

end HardyNearZeros.CharacterNormalizedLocalLog
end
end

/-! ## HardyNearZeros.CharacterDiskEstimates -/
section




/-! Uniform zero counts and local partial fractions for the actual entire
pole-corrected character L-function, in the original complex coordinates. -/
noncomputable section
namespace HardyNearZeros.CharacterDiskEstimates
open Metric DirichletGRHAnalytic CharacterNormalizedLocalLog

theorem affine_injective (T : ℝ) : Function.Injective (affine T) := by
  intro w v h
  have hh : (7 / 4 : ℂ) * w = (7 / 4 : ℂ) * v := add_left_cancel h
  exact mul_left_cancel₀ (by norm_num : (7 / 4 : ℂ) ≠ 0) hh

def coordinate (T : ℝ) (s : ℂ) : ℂ := (s - CharacterAnalyticZeros.center T) / (7 / 4 : ℂ)

theorem affine_coordinate (T : ℝ) (s : ℂ) : affine T (coordinate T s) = s := by
  dsimp [affine, coordinate]
  field_simp
  <;> ring

theorem order_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ) :
    analyticOrderAt (normalized χ T) w = analyticOrderAt (regularized χ) (affine T w) :=
  HardySupport.AffineAnalyticOrder.order_eq (by norm_num : (7 / 4 : ℂ) ≠ 0)
    (CharacterAnalyticZeros.center_ne_zero χ T) (regularized_analyticAt χ _)
    (CharacterAnalyticZeros.order_ne_top χ _)

theorem multiplicity_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ) :
    analyticOrderNatAt (normalized χ T) w = (analyticOrderAt (regularized χ) (affine T w)).toNat :=
  congrArg ENat.toNat (order_eq χ T w)

theorem logDeriv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ) :
    logDeriv (normalized χ T) w = (7 / 4 : ℂ) * logDeriv (regularized χ) (affine T w) := by
  change logDeriv (fun z => regularized χ (affine T z) *
    (regularized χ (CharacterAnalyticZeros.center T))⁻¹) w = _
  rw [logDeriv_mul_const _ _ (inv_ne_zero (CharacterAnalyticZeros.center_ne_zero χ T))]
  have hd : HasDerivAt (affine T) (7 / 4 : ℂ) w := by
    simpa only [mul_one, affine] using
      ((hasDerivAt_id w).const_mul (7 / 4 : ℂ)).const_add (CharacterAnalyticZeros.center T)
  change logDeriv (regularized χ ∘ affine T) w = _
  rw [logDeriv_comp (regularized_analyticAt χ _).differentiableAt hd.differentiableAt, hd.deriv, mul_comm]

theorem image_zeros_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (CharacterNormalizedLocalLog.zeros χ T).image (affine T) = CharacterAnalyticZeros.zeros χ T := by
  classical
  ext s
  rw [Finset.mem_image, CharacterAnalyticZeros.mem_zeros]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hh := (CharacterNormalizedLocalLog.mem_zeros χ T w).mp hw
    refine ⟨?_, hh.2⟩
    change ‖affine T w - CharacterAnalyticZeros.center T‖ ≤ 27 / 16
    simp only [affine, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_ofNat]
    nlinarith [hh.1]
  · intro hs
    refine ⟨coordinate T s, (CharacterNormalizedLocalLog.mem_zeros χ T _).mpr ?_, affine_coordinate T s⟩
    rw [affine_coordinate]
    refine ⟨?_, hs.2⟩
    have hn : ‖s - CharacterAnalyticZeros.center T‖ ≤ 27 / 16 := hs.1
    simp only [coordinate, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 4)).mpr
    linarith

theorem sum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ) :
    (∑ ρ ∈ CharacterNormalizedLocalLog.zeros χ T,
      (analyticOrderNatAt (normalized χ T) ρ : ℂ) / (w - ρ)) =
    (7 / 4 : ℂ) * ∑ s ∈ CharacterAnalyticZeros.zeros χ T,
      ((analyticOrderAt (regularized χ) s).toNat : ℂ) / (affine T w - s) := by
  classical
  rw [← image_zeros_eq χ T, Finset.sum_image (fun a _ b _ h => affine_injective T h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [multiplicity_eq, show affine T w - affine T ρ = (7 / 4 : ℂ) * (w - ρ) by dsimp [affine]; ring]
  field_simp

theorem multiplicity_sum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑ ρ ∈ CharacterNormalizedLocalLog.zeros χ T, (analyticOrderAt (normalized χ T) ρ).toNat) =
      ∑ s ∈ CharacterAnalyticZeros.zeros χ T, (analyticOrderAt (regularized χ) s).toNat := by
  classical
  rw [← image_zeros_eq χ T, Finset.sum_image (fun a _ b _ h => affine_injective T h)]
  apply Finset.sum_congr rfl
  intro ρ _
  exact congrArg ENat.toNat (order_eq χ T ρ)

def derivativeConstant : ℝ := errorConstant * logConstant / (7 / 4)
def countConstant : ℝ := logConstant / Real.log (28 / 27)

theorem derivativeConstant_pos : 0 < derivativeConstant := by
  unfold derivativeConstant
  exact div_pos (mul_pos errorConstant_pos logConstant_pos) (by norm_num)

theorem countConstant_pos : 0 < countConstant := by
  unfold countConstant
  exact div_pos logConstant_pos (Real.log_pos (by norm_num))

theorem logDerivative_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ)
    (hs : s ∈ closedBall (CharacterAnalyticZeros.center T) (13 / 8)) (hne : regularized χ s ≠ 0) :
    ‖logDeriv (regularized χ) s - ∑ ρ ∈ CharacterAnalyticZeros.zeros χ T,
      ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (s - ρ)‖ ≤
        derivativeConstant * Real.log (scale q T) := by
  have hw : ‖coordinate T s‖ ≤ 13 / 14 := by
    have hn : ‖s - CharacterAnalyticZeros.center T‖ ≤ 13 / 8 := hs
    simp only [coordinate, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 4)).mpr
    linarith
  have hh := CharacterNormalizedLocalLog.bound χ T hw (by simpa only [affine_coordinate] using hne)
  rw [logDeriv_eq, sum_eq, affine_coordinate, ← mul_sub, norm_mul] at hh
  norm_num only [norm_div, Complex.norm_ofNat] at hh
  unfold derivativeConstant
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 4)).mpr
  nlinarith [hh]

theorem weighted_count_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ((∑ ρ ∈ CharacterAnalyticZeros.zeros χ T, (analyticOrderAt (regularized χ) ρ).toNat : ℕ) : ℝ) *
      Real.log (28 / 27) ≤ Real.log (majorant q T) := by
  have hh := HardySupport.JensenFiniteZeros.weighted_count_le
    (by norm_num : (0 : ℝ) < 27 / 28) (by norm_num : (27 / 28 : ℝ) < 1)
    (analytic χ T) (by rw [at_zero]; exact one_ne_zero) (majorant_gt_one q T).le
    (fun w hw => norm_bound χ T (sphere_subset_closedBall hw))
    (CharacterNormalizedLocalLog.zeros χ T)
    (by
      intro w hw
      have hz := (CharacterNormalizedLocalLog.mem_zeros χ T w).mp hw
      exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz.1,
        by simp only [normalized, hz.2, zero_div]⟩)
    (by intro w _; rw [order_eq]; exact CharacterAnalyticZeros.order_ne_top χ _)
  rw [multiplicity_sum_eq] at hh
  norm_num only [show (1 : ℝ) / (27 / 28) = 28 / 27 by norm_num, at_zero, norm_one,
    Real.log_one, sub_zero] at hh
  exact hh

theorem count_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ((∑ ρ ∈ CharacterAnalyticZeros.zeros χ T, (analyticOrderAt (regularized χ) ρ).toNat : ℕ) : ℝ) ≤
      countConstant * Real.log (scale q T) := by
  have hh := (weighted_count_bound χ T).trans (log_majorant_le q T)
  have hd : 0 < Real.log (28 / 27 : ℝ) := Real.log_pos (by norm_num)
  have h := (le_div_iff₀ hd).mpr hh
  unfold countConstant
  convert h using 1 <;> ring

theorem card_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ((CharacterAnalyticZeros.zeros χ T).card : ℝ) ≤ countConstant * Real.log (scale q T) := by
  have hh : ((CharacterAnalyticZeros.zeros χ T).card : ℝ) ≤
      ((∑ ρ ∈ CharacterAnalyticZeros.zeros χ T, (analyticOrderAt (regularized χ) ρ).toNat : ℕ) : ℝ) :=
    by exact_mod_cast CharacterAnalyticZeros.card_le_multiplicity_sum χ T
  exact hh.trans (count_bound χ T)

theorem window_count_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - T| ≤ 1 / 2 ∧ regularized χ z = 0) :
    ((∑ z ∈ S, (analyticOrderAt (regularized χ) z).toNat : ℕ) : ℝ) ≤
      countConstant * Real.log (scale q T) := by
  have hsub : S ⊆ CharacterAnalyticZeros.zeros χ T := by
    intro z hz
    obtain ⟨h0, h1, him, he⟩ := hS z hz
    exact (CharacterAnalyticZeros.mem_zeros χ T z).mpr ⟨CharacterAnalyticZeros.box_in_disk h0 h1 him, he⟩
  have hh : (∑ z ∈ S, (analyticOrderAt (regularized χ) z).toNat) ≤
      ∑ z ∈ CharacterAnalyticZeros.zeros χ T, (analyticOrderAt (regularized χ) z).toNat :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact (show ((∑ z ∈ S, (analyticOrderAt (regularized χ) z).toNat : ℕ) : ℝ) ≤ _ from
    by exact_mod_cast hh).trans (count_bound χ T)

end HardyNearZeros.CharacterDiskEstimates
end
end

/-! ## HardyNearZeros.CharacterGRHLogDerivative -/
section


/-! GRH consequences of the proved local partial fractions. The GRH premise
is the original zero-location hypothesis, not a quantitative estimate. -/
noncomputable section
namespace HardyNearZeros.CharacterGRHLogDerivative
open DirichletCharacter DirichletGRHAnalytic CharacterNormalizedLocalLog CharacterDiskEstimates
open Set Filter Topology Metric

theorem regularized_at_one_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularized χ 1 ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simpa only [regularized, if_pos hχ] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa only [regularized, if_neg hχ] using
      χ.LFunction_ne_zero_of_one_le_re (s := 1) (Or.inl hχ) (by norm_num)

theorem regularized_ne_zero_of_LFunction_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hne : χ.LFunction s ≠ 0) : regularized χ s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simp only [regularized, if_pos hχ, LFunctionTrivChar₁, Function.update_of_ne hs]
    apply mul_ne_zero (sub_ne_zero.mpr hs)
    simpa only [hχ] using hne
  · simpa only [regularized, if_neg hχ] using hne

theorem regularized_logDeriv_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hne : χ.LFunction s ≠ 0) :
    logDeriv (regularized χ) s = logDeriv χ.LFunction s + principalIndicator χ / (s - 1) := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have heq : regularized (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        (fun z => (z - 1) * (1 : DirichletCharacter ℂ q).LFunction z) := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      rw [show regularized (1 : DirichletCharacter ℂ q) = LFunctionTrivChar₁ q by simp [regularized]]
      exact Function.update_of_ne hz ..
    have hd := heq.deriv_eq
    rw [logDeriv_apply, hd, heq.self_of_nhds]
    rw [deriv_fun_mul (by fun_prop) (differentiableAt_LFunction _ s (Or.inl hs)),
      deriv_sub_const, deriv_id'', one_mul]
    simp only [principalIndicator, if_pos rfl]
    unfold logDeriv
    dsimp
    field_simp [sub_ne_zero.mpr hs, hne]
    <;> ring
  · simp [regularized, principalIndicator, hχ]

theorem LFunction_ne_zero_off_critical {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) (hc : s.re ≠ 1 / 2) (hp : s ≠ 1 ∨ χ ≠ 1) : χ.LFunction s ≠ 0 := by
  by_cases h1 : s.re < 1
  · intro hz
    exact hc (hGRH.2 q χ s hs h1 hz)
  · exact χ.LFunction_ne_zero_of_one_le_re hp.symm (le_of_not_gt h1)

theorem regularized_ne_zero_off_critical {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) (hc : s.re ≠ 1 / 2) : regularized χ s ≠ 0 := by
  by_cases he : s = 1
  · simpa only [he] using regularized_at_one_ne_zero χ
  · exact regularized_ne_zero_of_LFunction_ne_zero χ he
      (LFunction_ne_zero_off_critical hGRH χ hs hc (Or.inl he))

theorem zero_location {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) (hz : regularized χ s = 0) : s.re = 1 / 2 := by
  by_contra he
  exact regularized_ne_zero_off_critical hGRH χ hs he hz

theorem disk_re_pos {T : ℝ} {s : ℂ}
    (hs : s ∈ closedBall (CharacterAnalyticZeros.center T) (27 / 16)) : 0 < s.re := by
  have hh := (Complex.abs_re_le_norm (s - CharacterAnalyticZeros.center T)).trans hs
  norm_num only [CharacterAnalyticZeros.center, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero] at hh
  linarith [(abs_le.mp hh).1]

theorem reciprocal_sum_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (T : ℝ) (s : ℂ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ |s.re - 1 / 2|) :
    ‖∑ ρ ∈ CharacterAnalyticZeros.zeros χ T,
      ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (s - ρ)‖ ≤
        (countConstant / δ) * Real.log (scale q T) := by
  have hterm : ∀ ρ ∈ CharacterAnalyticZeros.zeros χ T,
      ‖((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (s - ρ)‖ ≤
        ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / δ := by
    intro ρ hρ
    have hz := (CharacterAnalyticZeros.mem_zeros χ T ρ).mp hρ
    have hr := zero_location hGRH χ (disk_re_pos hz.1) hz.2
    have hn : δ ≤ ‖s - ρ‖ := hd.trans (by
      simpa only [Complex.sub_re, hr] using Complex.abs_re_le_norm (s - ρ))
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ hn
  have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.sum_div, ← Nat.cast_sum] at hh
  apply hh.trans
  have hb := div_le_div_of_nonneg_right (count_bound χ T) hδ.le
  convert hb using 1 <;> ring

theorem logDerivative_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (T : ℝ) (s : ℂ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ |s.re - 1 / 2|)
    (hs : s ∈ closedBall (CharacterAnalyticZeros.center T) (13 / 8)) :
    ‖logDeriv (regularized χ) s‖ ≤
      (derivativeConstant + countConstant / δ) * Real.log (scale q T) := by
  have hs0 := disk_re_pos (closedBall_subset_closedBall (by norm_num : (13 / 8 : ℝ) ≤ 27 / 16) hs)
  have hc : s.re ≠ 1 / 2 := by intro he; rw [he, sub_self, abs_zero] at hd; linarith
  have hne := regularized_ne_zero_off_critical hGRH χ hs0 hc
  have hh := norm_add_le
    (logDeriv (regularized χ) s - ∑ ρ ∈ CharacterAnalyticZeros.zeros χ T,
      ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (s - ρ))
    (∑ ρ ∈ CharacterAnalyticZeros.zeros χ T, ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (s - ρ))
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add (CharacterDiskEstimates.logDerivative_bound χ T s hs hne)
    (reciprocal_sum_bound hGRH χ T s hδ hd)).trans_eq (by ring))

theorem indicator_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖principalIndicator χ‖ ≤ 1 := by
  classical
  by_cases hχ : χ = 1 <;> simp [principalIndicator, hχ]

theorem LFunction_logDerivative_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (T : ℝ) (s : ℂ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ |s.re - 1 / 2|)
    (hs : s ∈ closedBall (CharacterAnalyticZeros.center T) (13 / 8)) (hs1 : s ≠ 1) :
    ‖logDeriv χ.LFunction s‖ ≤
      (derivativeConstant + countConstant / δ) * Real.log (scale q T) + 1 / ‖s - 1‖ := by
  have hs0 := disk_re_pos (closedBall_subset_closedBall (by norm_num : (13 / 8 : ℝ) ≤ 27 / 16) hs)
  have hc : s.re ≠ 1 / 2 := by intro he; rw [he, sub_self, abs_zero] at hd; linarith
  have hne := LFunction_ne_zero_off_critical hGRH χ hs0 hc (Or.inl hs1)
  have he : logDeriv χ.LFunction s = logDeriv (regularized χ) s - principalIndicator χ / (s - 1) := by
    rw [regularized_logDeriv_identity χ hs1 hne]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add (logDerivative_bound hGRH χ T s hδ hd hs)
  rw [norm_div]
  exact div_le_div_of_nonneg_right (indicator_norm_le_one χ) (norm_nonneg _)

theorem left_line_logDerivative_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (T : ℝ) : ‖logDeriv χ.LFunction ((3 / 8 : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      (derivativeConstant + 8 * countConstant + 4) * Real.log (scale q T) := by
  let s : ℂ := (3 / 8 : ℂ) + (T : ℂ) * Complex.I
  have hsre : s.re = 3 / 8 := by simp [s, Complex.mul_re]
  have hs : s ∈ closedBall (CharacterAnalyticZeros.center T) (13 / 8) := by
    change ‖s - CharacterAnalyticZeros.center T‖ ≤ 13 / 8
    have he : s - CharacterAnalyticZeros.center T = (-(13 / 8) : ℂ) := by dsimp [s, CharacterAnalyticZeros.center]; ring
    rw [he]
    norm_num
  have hs1 : s ≠ 1 := by intro he; have hh := congrArg Complex.re he; rw [hsre] at hh; norm_num at hh
  have hh := LFunction_logDerivative_bound hGRH χ T s (δ := 1 / 8)
    (by norm_num) (by rw [hsre]; norm_num) hs hs1
  have hn : (5 / 8 : ℝ) ≤ ‖s - 1‖ := by
    have hb := Complex.abs_re_le_norm (s - 1)
    norm_num [Complex.sub_re, hsre] at hb
    exact hb
  have hi : 1 / ‖s - 1‖ ≤ 8 / 5 := by
    have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 8) hn
    norm_num at hb
    simpa only [one_div] using hb
  have hl : (1 / 2 : ℝ) ≤ Real.log (scale q T) := by
    have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hb
    exact hb.trans (Real.log_le_log (by norm_num) (by linarith [scale_ge_six q T]))
  change ‖logDeriv χ.LFunction s‖ ≤ _
  norm_num only [div_eq_mul_inv, one_div, inv_div, div_one] at hh
  simp only [one_div, one_mul] at hi hh
  nlinarith

end HardyNearZeros.CharacterGRHLogDerivative
end
end

/-! ## HardyNearZeros.CharacterGoodHeights -/
section



/-! One height avoiding zeros on both horizontal sides of a character
Perron contour. Absolute ordinates treat nonreal characters as well. -/
noncomputable section
namespace HardyNearZeros.CharacterGoodHeights
open Set DirichletGRHAnalytic CharacterNormalizedLocalLog CharacterDiskEstimates
open HardySupport

def logHeight (q : ℕ) (T : ℝ) : ℝ := Real.log ((q : ℝ) * (T + 8))
def gapConstant : ℝ := 1 / (8 * (countConstant + 1))
def gapInverseConstant : ℝ := 8 * (countConstant + 1)

def ordinates {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℝ :=
  ((CharacterAnalyticZeros.zeros χ (T + 1 / 2)) ∪
    (CharacterAnalyticZeros.zeros χ (-(T + 1 / 2)))).image (fun z : ℂ => |z.im|)

def gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  FiniteHeightGap.radius (ordinates χ T) T (T + 1)

theorem logHeight_ge_half (q : ℕ) [NeZero q] {T : ℝ} (hT : 2 ≤ T) :
    (1 / 2 : ℝ) ≤ logHeight q T := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hscale : 2 ≤ (q : ℝ) * (T + 8) := by
    have hh := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ T + 8)
    linarith
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hh
  exact hh.trans (Real.log_le_log (by norm_num) hscale)

theorem gapConstant_pos : 0 < gapConstant := by
  unfold gapConstant
  have hh := countConstant_pos
  positivity

theorem gapInverseConstant_pos : 0 < gapInverseConstant := by
  unfold gapInverseConstant
  linarith [countConstant_pos]

theorem log_scale_le (q : ℕ) [NeZero q] {T y : ℝ} (hT : 2 ≤ T) (hy : |y| ≤ T + 1) :
    Real.log (scale q y) ≤ logHeight q T := by
  apply Real.log_le_log (by linarith [scale_ge_six q y])
  unfold scale
  exact mul_le_mul_of_nonneg_left (by linarith : |y| + 6 ≤ T + 8) (Nat.cast_nonneg q)

theorem ordinate_card_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 2 ≤ T) :
    ((ordinates χ T).card : ℝ) ≤ 2 * countConstant * logHeight q T := by
  classical
  have hc : (ordinates χ T).card ≤
      (CharacterAnalyticZeros.zeros χ (T + 1 / 2)).card +
        (CharacterAnalyticZeros.zeros χ (-(T + 1 / 2))).card :=
    Finset.card_image_le.trans (Finset.card_union_le _ _)
  have hp := (card_bound χ (T + 1 / 2)).trans
    (mul_le_mul_of_nonneg_left (log_scale_le q hT (by rw [abs_of_pos (by linarith)]; linarith)) countConstant_pos.le)
  have hn := (card_bound χ (-(T + 1 / 2))).trans
    (mul_le_mul_of_nonneg_left (log_scale_le q hT (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)) countConstant_pos.le)
  have hc' : ((ordinates χ T).card : ℝ) ≤
      ((CharacterAnalyticZeros.zeros χ (T + 1 / 2)).card : ℝ) +
        ((CharacterAnalyticZeros.zeros χ (-(T + 1 / 2))).card : ℝ) := by exact_mod_cast hc
  linarith

theorem gap_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : 0 < gap χ T :=
  FiniteHeightGap.radius_pos _ (by linarith)

theorem inverse_gap_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 2 ≤ T) :
    1 / gap χ T ≤ gapInverseConstant * logHeight q T := by
  have hc := ordinate_card_bound χ hT
  have hl := logHeight_ge_half q hT
  unfold gap FiniteHeightGap.radius gapInverseConstant
  rw [show T + 1 - T = 1 by ring, one_div_one_div]
  nlinarith

theorem gap_lower_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 2 ≤ T) :
    gapConstant / logHeight q T ≤ gap χ T := by
  have hg := gap_pos χ T
  have hl : 0 < logHeight q T := by linarith [logHeight_ge_half q hT]
  have hK := gapInverseConstant_pos
  have hh := inverse_gap_bound χ hT
  have hm := (div_le_iff₀ hg).mp hh
  apply (div_le_iff₀ hl).mpr
  unfold gapConstant gapInverseConstant at *
  have hden : 0 < 8 * (countConstant + 1) := by linarith [countConstant_pos]
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem zero_ordinate_mem {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) {z : ℂ} (hzre : 0 < z.re) (hz : regularized χ z = 0)
    (hlo : T ≤ |z.im|) (hhi : |z.im| ≤ T + 1) : |z.im| ∈ ordinates χ T := by
  classical
  have hr := CharacterGRHLogDerivative.zero_location hGRH χ hzre hz
  unfold ordinates
  apply Finset.mem_image.mpr
  refine ⟨z, ?_, rfl⟩
  by_cases hi : 0 ≤ z.im
  · apply Finset.mem_union_left
    apply (CharacterAnalyticZeros.mem_zeros χ _ z).mpr
    refine ⟨CharacterAnalyticZeros.box_in_disk (by rw [hr]) (by rw [hr]; norm_num) ?_, hz⟩
    rw [abs_of_nonneg hi] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · apply Finset.mem_union_right
    apply (CharacterAnalyticZeros.mem_zeros χ _ z).mpr
    refine ⟨CharacterAnalyticZeros.box_in_disk (by rw [hr]) (by rw [hr]; norm_num) ?_, hz⟩
    rw [abs_of_neg (lt_of_not_ge hi)] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exists_separated_height {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) : ∃ t ∈ Ioo T (T + 1),
      ∀ z : ℂ, 0 < z.re → regularized χ z = 0 →
        gap χ T ≤ |t - z.im| ∧ gap χ T ≤ |-t - z.im| := by
  obtain ⟨t, htlo, hthi, havoid⟩ := FiniteHeightGap.exists_gap (ordinates χ T) (by linarith : T < T + 1)
  change T + gap χ T ≤ t at htlo
  change t ≤ T + 1 - gap χ T at hthi
  have hg := gap_pos χ T
  have ht0 : 0 < t := by linarith
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  intro z hzre hz
  have ha : gap χ T ≤ |t - (|z.im|)| := by
    by_cases hlo : T ≤ |z.im|
    · by_cases hhi : |z.im| ≤ T + 1
      · exact havoid _ (zero_ordinate_mem hGRH χ hT hzre hz hlo hhi)
      · have hh := neg_le_abs (t - |z.im|)
        linarith
    · have hh := le_abs_self (t - |z.im|)
      linarith
  have hp := abs_abs_sub_abs_le_abs_sub t z.im
  have hn := abs_abs_sub_abs_le_abs_sub (-t) z.im
  rw [abs_of_pos ht0] at hp
  rw [abs_neg, abs_of_pos ht0] at hn
  exact ⟨ha.trans hp, ha.trans hn⟩

theorem exists_quantitative_height {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) : ∃ t ∈ Ioo T (T + 1),
      ∀ z : ℂ, 0 < z.re → regularized χ z = 0 →
        gapConstant / logHeight q T ≤ |t - z.im| ∧ gapConstant / logHeight q T ≤ |-t - z.im| := by
  obtain ⟨t, ht, hsep⟩ := exists_separated_height hGRH χ hT
  exact ⟨t, ht, fun z hzre hz => ⟨(gap_lower_bound χ hT).trans (hsep z hzre hz).1,
    (gap_lower_bound χ hT).trans (hsep z hzre hz).2⟩⟩

end HardyNearZeros.CharacterGoodHeights
end
end
