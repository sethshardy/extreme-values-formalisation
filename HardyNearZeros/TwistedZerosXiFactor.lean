import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import HardyNearZeros.Definitions
import HardyNearZeros.GammaSectorConsequences

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.TwistCalculus -/
section




/-! Elementary calculus for partial summation with the paper's +it twist.
The estimates hold for every real t, including t = 0. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace HardyNearZeros.TwistCalculus

def phase (t u : ℝ) : ℂ := (u : ℂ) ^ ((t : ℂ) * Complex.I)
def phaseDeriv (t u : ℝ) : ℂ :=
  ((t : ℂ) * Complex.I) * (u : ℂ) ^ ((t : ℂ) * Complex.I - 1)

theorem phase_norm (t : ℝ) {u : ℝ} (hu : 0 < u) : ‖phase t u‖ = 1 := by
  simp [phase, Complex.norm_cpow_eq_rpow_re_of_pos hu]

theorem phase_hasDerivAt (t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (phase t) (phaseDeriv t u) u := by
  by_cases ht : t = 0
  · subst t
    change HasDerivAt (fun v : ℝ => (v : ℂ) ^ ((0 : ℂ) * Complex.I)) _ u
    simpa [phaseDeriv] using hasDerivAt_const u (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const hu.ne' (mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero)

theorem phaseDeriv_norm (t : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖phaseDeriv t u‖ = |t| / u := by
  rw [phaseDeriv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [Real.rpow_neg_one, div_eq_mul_inv]

theorem phaseDeriv_continuousOn (t : ℝ) {x : ℝ} :
    ContinuousOn (phaseDeriv t) (Set.Icc 1 x) := by
  apply continuousOn_const.mul
  intro u hu
  exact (Complex.continuousAt_ofReal_cpow_const u _ (Or.inr (by linarith [hu.1]))).continuousWithinAt

theorem phase_abel (w : ℕ → ℂ) (h0 : w 0 = 0) (t x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, phase t n * w n) =
      phase t x * (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, w n) -
        ∫ u in 1..x, phaseDeriv t u * (∑ n ∈ Finset.Icc 0 ⌊u⌋₊, w n) := by
  have hd : ∀ u ∈ Set.Icc 1 x, deriv (phase t) u = phaseDeriv t u :=
    fun u hu => (phase_hasDerivAt t (by linarith [hu.1])).deriv
  have hi : IntegrableOn (deriv (phase t)) (Set.Icc 1 x) :=
    (phaseDeriv_continuousOn t).integrableOn_Icc.congr_fun (fun u hu => (hd u hu).symm)
      measurableSet_Icc
  have he := sum_mul_eq_sub_integral_mul₀ w h0 x
    (fun u hu => (phase_hasDerivAt t (by linarith [hu.1])).differentiableAt) hi
  rw [← intervalIntegral.integral_of_le hx] at he
  rw [he]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hx] at hu
  dsimp only
  rw [hd u hu]

end HardyNearZeros.TwistCalculus
end
end

/-! ## HardyNearZeros.TwistMainTerm -/
section


/-! The principal main term and integrable majorant for partial summation.
All statements here are elementary and use no classical analytic admission. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistMainTerm
open TwistCalculus

theorem one_add_it_ne_zero (t : ℝ) : 1 + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem boundary_norm_le_one (t : ℝ) :
    ‖((t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)‖ ≤ 1 := by
  have hp : 0 < ‖1 + (t : ℂ) * Complex.I‖ := norm_pos_iff.mpr (one_add_it_ne_zero t)
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, div_le_one hp]
  simpa using Complex.abs_im_le_norm (1 + (t : ℂ) * Complex.I)

theorem linear_abel_main (t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    phase t x * (x : ℂ) - ∫ u in 1..x, phaseDeriv t u * (u : ℂ) =
      (x : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) +
        ((t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) := by
  have hxn : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
  have he : (∫ u in 1..x, phaseDeriv t u * (u : ℂ)) =
      ((t : ℂ) * Complex.I) * ∫ u in 1..x, (u : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hun : (u : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hu.1] : u ≠ 0)
    dsimp only
    rw [phaseDeriv, Complex.cpow_sub _ _ hun, Complex.cpow_one]
    field_simp
  rw [he, integral_cpow (Or.inl (by simp : (-1 : ℝ) < ((t : ℂ) * Complex.I).re))]
  have hpow : phase t x * (x : ℂ) = (x : ℂ) ^ (1 + (t : ℂ) * Complex.I) := by
    rw [Complex.cpow_add _ _ hxn, Complex.cpow_one]
    exact mul_comm _ _
  rw [hpow, add_comm ((t : ℂ) * Complex.I) 1]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  field_simp [one_add_it_ne_zero t]
  <;> ring

theorem inverse_sqrt_integral_le {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in 1..x, u ^ (-(1 / 2 : ℝ))) ≤ 2 * Real.sqrt x := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  linarith

theorem derivative_error_integral_le (t E : ℝ) (hE : 0 ≤ E)
    {x : ℝ} (hx : 1 ≤ x) (R : ℝ → ℂ)
    (hR : ∀ u ∈ Set.Icc 1 x, ‖R u‖ ≤ E * Real.sqrt u) :
    ‖∫ u in 1..x, phaseDeriv t u * R u‖ ≤
      2 * |t| * E * Real.sqrt x := by
  have hi : IntervalIntegrable (fun u : ℝ => |t| * E * u ^ (-(1 / 2 : ℝ)))
      volume 1 x :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  have hb : ∀ u ∈ Set.Icc 1 x,
      ‖phaseDeriv t u * R u‖ ≤ |t| * E * u ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    have hup : 0 < u := by linarith [hu.1]
    calc
      _ = (|t| / u) * ‖R u‖ := by rw [norm_mul, phaseDeriv_norm t hup]
      _ ≤ (|t| / u) * (E * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left (hR u hu) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow,
          show -(1 / 2 : ℝ) = 1 / 2 - 1 by ring, Real.rpow_sub_one hup.ne']
        ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall (fun u hu => hb u ⟨hu.1.le, hu.2⟩)) hi
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans (by
    have h := mul_le_mul_of_nonneg_left (inverse_sqrt_integral_le hx)
      (mul_nonneg (abs_nonneg t) hE)
    nlinarith)

end HardyNearZeros.TwistMainTerm
end
end

/-! ## HardyNearZeros.TwistPartialSummation -/
section


/-! Quantitative partial summation. This is a finite-sum deduction with an
explicit prefix-error hypothesis, not an assumed progression formula. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace HardyNearZeros.TwistPartialSummation
open TwistCalculus TwistMainTerm

def prefixSum (w : ℕ → ℂ) (u : ℝ) : ℂ := ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, w n

theorem twist_error_le (w : ℕ → ℂ) (h0 : w 0 = 0) (b : ℂ)
    (E : ℝ) (hE : 0 ≤ E) (hb : ‖b‖ ≤ E) (t : ℝ) {x : ℝ} (hx : 1 ≤ x)
    (hprefix : ∀ u ∈ Set.Icc 1 x, ‖prefixSum w u - b * (u : ℂ)‖ ≤ E * Real.sqrt u) :
    ‖(∑ n ∈ Finset.Icc 0 ⌊x⌋₊, phase t n * w n) -
      b * (x : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)‖ ≤
        3 * E * (1 + |t|) * Real.sqrt x := by
  have hc := phaseDeriv_continuousOn t (x := x)
  have hiA : IntervalIntegrable (fun u => phaseDeriv t u * prefixSum w u) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact integrableOn_mul_sum_Icc w (by norm_num) hc.integrableOn_Icc
  have hcU : ContinuousOn (fun u : ℝ => phaseDeriv t u * (u : ℂ)) (Set.Icc 1 x) :=
    hc.mul Complex.continuous_ofReal.continuousOn
  have hiU : IntervalIntegrable (fun u : ℝ => phaseDeriv t u * (u : ℂ)) volume 1 x :=
    hcU.intervalIntegrable_of_Icc hx
  have hiB : IntervalIntegrable (fun u : ℝ => b * (phaseDeriv t u * (u : ℂ))) volume 1 x :=
    hiU.const_mul b
  have herr : (∫ u in 1..x, phaseDeriv t u * (prefixSum w u - b * (u : ℂ))) =
      (∫ u in 1..x, phaseDeriv t u * prefixSum w u) -
        b * ∫ u in 1..x, phaseDeriv t u * (u : ℂ) := by
    calc
      _ = ∫ u in 1..x, (phaseDeriv t u * prefixSum w u -
          b * (phaseDeriv t u * (u : ℂ))) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        ring
      _ = _ := by rw [intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul]
  have he : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, phase t n * w n) -
      b * (x : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) =
        phase t x * (prefixSum w x - b * (x : ℂ)) -
          (∫ u in 1..x, phaseDeriv t u * (prefixSum w u - b * (u : ℂ))) +
            b * (((t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) := by
    rw [phase_abel w h0 t x hx, herr]
    have hm := linear_abel_main t hx
    dsimp only [prefixSum]
    linear_combination b * hm
  rw [he]
  have he0 : ‖phase t x * (prefixSum w x - b * (x : ℂ))‖ ≤ E * Real.sqrt x := by
    rw [norm_mul, phase_norm t (by linarith), one_mul]
    exact hprefix x ⟨hx, le_rfl⟩
  have he1 := derivative_error_integral_le t E hE hx
    (fun u => prefixSum w u - b * (u : ℂ)) hprefix
  have he2 : ‖b * (((t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I))‖ ≤ E := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (boundary_norm_le_one t) (norm_nonneg b)).trans
      (by simpa using hb)
  calc
    _ ≤ ‖phase t x * (prefixSum w x - b * (x : ℂ))‖ +
        ‖∫ u in 1..x, phaseDeriv t u * (prefixSum w u - b * (u : ℂ))‖ +
        ‖b * (((t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I))‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ E * Real.sqrt x + 2 * |t| * E * Real.sqrt x + E :=
      add_le_add (add_le_add he0 he1) he2
    _ ≤ _ := by
      have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
      have heE := mul_le_mul_of_nonneg_left hs hE
      have hpos : 0 ≤ |t| * E * Real.sqrt x := by positivity
      nlinarith

end HardyNearZeros.TwistPartialSummation
end
end

/-! ## HardyNearZeros.TwistedZerosXi -/
section


/-! The paper's entire xi function from Mathlib's completed zeta function.
Functional-equation differentiation and the Gamma factor use library results;
no asymptotic estimate or zero formula is assumed. -/
noncomputable section
open scoped Topology
namespace HardyNearZeros.TwistedZerosXi

def xi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem differentiable_xi : Differentiable ℂ xi := by
  have hd := differentiable_completedZeta₀
  unfold xi
  fun_prop

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq]
  unfold xi
  field_simp [hs0, sub_ne_zero.mpr hs1, sub_ne_zero.mpr hs1.symm]
  <;> ring

theorem xi_eq_gamma_product {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) / 2) * Complex.Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro hh; simp [hh] at hs
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
  rw [xi_eq_completed hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp [hG]

theorem logDeriv_reflection (s : ℂ) : logDeriv xi (1 - s) = -logDeriv xi s := by
  have hh := (differentiable_xi (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)
  have he : (fun z : ℂ => xi (1 - z)) = xi := funext xi_one_sub
  change HasDerivAt (fun z : ℂ => xi (1 - z)) (deriv xi (1 - s) * (-1)) s at hh
  rw [he] at hh
  have hd := hh.deriv
  simp only [logDeriv_apply, xi_one_sub]
  rw [hd]
  ring

theorem gammaR_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : Differentiable ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) := by
    simp_rw [Complex.cpow_def_of_ne_zero hpi]
    fun_prop
  have hn : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m he
    have hh := congrArg Complex.re he
    norm_num [Complex.div_re] at hh
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have ha : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
  exact (hp s).mul ((Complex.differentiableAt_Gamma _ hn).comp s ha)

theorem gammaR_logDeriv {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s = -Complex.log (Real.pi : ℂ) / 2 +
      logDeriv Complex.Gamma (s / 2) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hn : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m he
    have hh := congrArg Complex.re he
    norm_num [Complex.div_re] at hh
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hGamma := Complex.Gamma_ne_zero hn
  have hlinear : HasDerivAt (fun z : ℂ => -z / 2) (-(1 : ℂ) / 2) s := by
    convert (hasDerivAt_id s).neg.div_const (2 : ℂ) using 1
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (Real.pi : ℂ)) (y := -s / 2)
    (Or.inl hpi)).hasDerivAt.comp s hlinear
  have hhalf : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
    convert (hasDerivAt_id s).div_const (2 : ℂ) using 1
  have hg := (Complex.differentiableAt_Gamma _ hn).hasDerivAt.comp s hhalf
  simp only [Function.comp_def] at hp hg
  have hh := logDeriv_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Complex.Gamma (z / 2)) s hpow hGamma hp.differentiableAt hg.differentiableAt
  change logDeriv Complex.Gammaℝ s = _ at hh
  rw [hh]
  simp only [logDeriv_apply, hp.deriv, hg.deriv]
  field_simp [hpow, hGamma]
  <;> ring

theorem xi_logDeriv {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv xi s = 1 / s + 1 / (s - 1) - Complex.log (Real.pi : ℂ) / 2 +
      logDeriv Complex.Gamma (s / 2) / 2 + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hγ := Complex.Gammaℝ_ne_zero_of_re_pos hs
  let P : ℂ → ℂ := fun z => z * (z - 1) / 2
  have hP : P s ≠ 0 := div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (by norm_num)
  have hdP : HasDerivAt P ((2 * s - 1) / 2) s := by
    convert ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).div_const (2 : ℂ) using 1 <;> dsimp [P] <;> ring
  have hloc : xi =ᶠ[𝓝 s] (fun z => P z * Complex.Gammaℝ z * riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
      eventually_ne_nhds hs1] with z hz0 hz1
    exact xi_eq_gamma_product hz0 hz1
  have hlog : logDeriv xi s = logDeriv (fun z => P z * Complex.Gammaℝ z * riemannZeta z) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  rw [hlog, logDeriv_mul (f := fun z : ℂ => P z * Complex.Gammaℝ z) (g := riemannZeta) s (mul_ne_zero hP hγ) hz
    (hdP.differentiableAt.mul (gammaR_differentiableAt hs)) (differentiableAt_riemannZeta hs1)]
  rw [logDeriv_mul (f := P) (g := Complex.Gammaℝ) s hP hγ hdP.differentiableAt (gammaR_differentiableAt hs), gammaR_logDeriv hs]
  have hPlog : logDeriv P s = 1 / s + 1 / (s - 1) := by
    rw [logDeriv_apply, hdP.deriv]
    dsimp [P]
    field_simp [hs0, sub_ne_zero.mpr hs1]
    <;> ring
  rw [hPlog]
  ring

end HardyNearZeros.TwistedZerosXi
end
end

/-! ## HardyNearZeros.TwistedZerosXiEstimate -/
section



/-! The xi logarithmic-derivative expansion used on the reflected and right
vertical sides, deduced from the registered differentiated Stirling input C02. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosXiEstimate
open TwistedZerosXi

theorem half_norm (s : ℂ) : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div]; norm_num

theorem expansion : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 0 < s.re → 4 ≤ ‖s‖ → riemannZeta s ≠ 0 →
    ‖logDeriv xi s - logDeriv riemannZeta s - Complex.log (s / 2) / 2 +
      Complex.log (Real.pi : ℂ) / 2‖ ≤ K / ‖s‖ := by
  obtain ⟨C, hC, hb⟩ := GammaHalfPlaneInput.estimate
  refine ⟨C + 4, by positivity, ?_⟩
  intro s hs hn hz
  have hn0 : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hn0
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at hn
  have hhalf : 2 ≤ ‖s / 2‖ := by rw [half_norm]; linarith
  have harg : |(s / 2).arg| ≤ Real.pi - Real.pi / 2 := by
    have hh := Complex.abs_arg_le_pi_div_two_iff.mpr
      (show 0 ≤ (s / 2).re by simpa only [Complex.div_ofNat_re] using (div_pos hs (by norm_num : (0 : ℝ) < 2)).le)
    linarith
  have hg := hb (s / 2) hhalf harg
  rw [half_norm] at hg
  have hsplit : logDeriv xi s - logDeriv riemannZeta s - Complex.log (s / 2) / 2 +
      Complex.log (Real.pi : ℂ) / 2 =
      (1 / (2 * s) + 1 / (s - 1)) +
        (logDeriv Complex.Gamma (s / 2) - Complex.log (s / 2) + 1 / (2 * (s / 2))) / 2 := by
    rw [xi_logDeriv hs hs1 hz]
    field_simp [hs0, sub_ne_zero.mpr hs1]
    <;> ring
  have hd : ‖s‖ / 2 ≤ ‖s - 1‖ := by
    have hh := norm_add_le (s - 1) (1 : ℂ)
    simp only [sub_add_cancel, norm_one] at hh
    linarith
  have hden : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hi : ‖(1 : ℂ) / (s - 1)‖ ≤ 2 / ‖s‖ := by
    rw [norm_div, norm_one]
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < ‖s‖ / 2) hd
    convert hh using 1 <;> ring
  have hcsmall : (C / (‖s‖ / 2) ^ 2) / 2 ≤ C / ‖s‖ := by
    have hdenle : 2 * ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
    have hh := div_le_div_of_nonneg_left hC.le (show 0 < 2 * ‖s‖ by positivity) hdenle
    calc
      _ = 2 * (C / ‖s‖ ^ 2) := by ring
      _ ≤ 2 * (C / (2 * ‖s‖)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hΓ : ‖(logDeriv Complex.Gamma (s / 2) - Complex.log (s / 2) + 1 / (2 * (s / 2))) / 2‖ ≤ C / ‖s‖ := by
    rw [norm_div]
    rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    exact (div_le_div_of_nonneg_right hg (by norm_num : (0 : ℝ) ≤ 2)).trans hcsmall
  have hfirst : ‖(1 : ℂ) / (2 * s)‖ = 1 / (2 * ‖s‖) := by simp [norm_div, norm_mul]
  rw [hsplit]
  calc
    _ ≤ ‖(1 : ℂ) / (2 * s)‖ + ‖(1 : ℂ) / (s - 1)‖ +
        ‖(logDeriv Complex.Gamma (s / 2) - Complex.log (s / 2) + 1 / (2 * (s / 2))) / 2‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ 1 / (2 * ‖s‖) + 2 / ‖s‖ + C / ‖s‖ := by rw [hfirst]; gcongr
    _ = (C + 5 / 2) / ‖s‖ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn0.le

end HardyNearZeros.TwistedZerosXiEstimate
end
end

/-! ## HardyNearZeros.TwistedZerosXiFactor -/
section


/-! The nonvanishing archimedean factor of xi off the real axis.
Mathlib's entire reciprocal Gamma factor supplies the local analyticity.
These identities hold on the full nonreal region, including Re(s)<0. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.TwistedZerosXiFactor
open TwistedZerosXi

def factor (s : ℂ) : ℂ := s * (s - 1) / 2 * Complex.Gammaℝ s

theorem gammaR_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Complex.Gammaℝ s ≠ 0 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  apply hs
  rw [hn]
  simp

theorem gammaR_differentiableAt {s : ℂ} (hs : s.im ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hh := (Complex.differentiable_Gammaℝ_inv s).inv (inv_ne_zero (gammaR_ne_zero hs))
  have he : (fun z : ℂ => (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ := by
    funext z
    exact inv_inv _
  rw [he] at hh
  exact hh

theorem gammaR_analyticAt {s : ℂ} (hs : s.im ≠ 0) : AnalyticAt ℂ Complex.Gammaℝ s := by
  have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  exact (show DifferentiableOn ℂ Complex.Gammaℝ {z : ℂ | z.im ≠ 0} from
    fun z hz => (gammaR_differentiableAt hz).differentiableWithinAt).analyticAt (ho.mem_nhds hs)

theorem factor_analyticAt {s : ℂ} (hs : s.im ≠ 0) : AnalyticAt ℂ factor s := by
  have hp : AnalyticAt ℂ (fun z : ℂ => z * (z - 1)) s :=
    analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
  exact (hp.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)).mul (gammaR_analyticAt hs)

theorem factor_ne_zero {s : ℂ} (hs : s.im ≠ 0) : factor s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro he; exact hs (by simp [he])
  have hs1 : s ≠ 1 := by intro he; exact hs (by simp [he])
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (by norm_num))
    (gammaR_ne_zero hs)

theorem xi_eq_factor_zeta {s : ℂ} (hs : s.im ≠ 0) : xi s = factor s * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro he; exact hs (by simp [he])
  have hs1 : s ≠ 1 := by intro he; exact hs (by simp [he])
  rw [xi_eq_completed hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  unfold factor
  field_simp [gammaR_ne_zero hs]

theorem xi_ne_zero_iff {s : ℂ} (hs : s.im ≠ 0) : xi s ≠ 0 ↔ riemannZeta s ≠ 0 := by
  rw [xi_eq_factor_zeta hs, mul_ne_zero_iff]
  exact and_iff_right (factor_ne_zero hs)

theorem xi_logDeriv {s : ℂ} (hs : s.im ≠ 0) (hz : riemannZeta s ≠ 0) :
    logDeriv xi s = logDeriv factor s + logDeriv riemannZeta s := by
  have hs1 : s ≠ 1 := by intro he; exact hs (by simp [he])
  have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have he : xi =ᶠ[𝓝 s] (fun z => factor z * riemannZeta z) := by
    filter_upwards [ho.mem_nhds hs] with z hz
    exact xi_eq_factor_zeta hz
  have hl : logDeriv xi s = logDeriv (fun z => factor z * riemannZeta z) s := by
    simp only [logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
  rw [hl, logDeriv_mul s (factor_ne_zero hs) hz
    (factor_analyticAt hs).differentiableAt (differentiableAt_riemannZeta hs1)]

theorem factor_logDeriv_analyticAt {s : ℂ} (hs : s.im ≠ 0) :
    AnalyticAt ℂ (logDeriv factor) s := by
  have hf := factor_analyticAt hs
  exact hf.deriv.div hf (factor_ne_zero hs)

end HardyNearZeros.TwistedZerosXiFactor
end
end
