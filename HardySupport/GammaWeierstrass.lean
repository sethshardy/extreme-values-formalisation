import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.ComplexGammaLaplace -/
section


/-! Euler's Gamma integral with a complex decay rate in the right half-plane.
All integrals here are absolutely convergent. -/
noncomputable section
namespace HardySupport.ComplexGammaLaplace
open Complex Set Filter MeasureTheory Topology

def integrand (a r : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (a - 1) * exp (-r * u)
def laplace (a r : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), integrand a r u

theorem real_majorant_integrable {p b : ℝ} (hp : -1 < p) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ p * Real.exp (-b * u)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp (by norm_num) hb)

theorem norm_integrand (a r : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖integrand a r u‖ = u ^ (a.re - 1) * Real.exp (-r.re * u) := by
  rw [integrand, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_exp]
  simp

theorem integrand_measurable (a r : ℂ) :
    AEStronglyMeasurable (integrand a r) (volume.restrict (Ioi (0 : ℝ))) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  exact (continuous_ofReal.continuousOn.cpow_const
    (fun u hu => ofReal_mem_slitPlane.mpr hu)).mul (by fun_prop)

theorem integrand_integrable {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    IntegrableOn (integrand a r) (Ioi (0 : ℝ)) := by
  apply (real_majorant_integrable (by linarith : -1 < a.re - 1) hr).mono'
    (integrand_measurable a r)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  exact (norm_integrand a r hu).le

theorem integrand_derivative (a r : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun z : ℂ => integrand a z u) (-integrand (a + 1) r u) r := by
  have hd := ((((hasDerivAt_id r).neg).mul_const (u : ℂ)).cexp).const_mul
    ((u : ℂ) ^ (a - 1))
  have hp : (u : ℂ) ^ (a + 1 - 1) = (u : ℂ) ^ (a - 1) * (u : ℂ) := by
    calc
      _ = (u : ℂ) ^ ((a - 1) + 1) := by congr 1; ring
      _ = (u : ℂ) ^ (a - 1) * (u : ℂ) ^ (1 : ℂ) := cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')
      _ = _ := by rw [cpow_one]
  convert hd using 1
  simp only [integrand, hp, Pi.neg_apply, id_eq, neg_mul, one_mul]
  ring

theorem laplace_derivative {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    HasDerivAt (laplace a) (-(laplace (a + 1) r)) r := by
  let F' : ℂ → ℝ → ℂ := fun z u => -integrand (a + 1) z u
  let bound : ℝ → ℝ := fun u => u ^ a.re * Real.exp (-(r.re / 2) * u)
  have hm : ∀ᶠ z : ℂ in 𝓝 r,
      AEStronglyMeasurable (integrand a z) (volume.restrict (Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall (integrand_measurable a)
  have hb : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ z ∈ Metric.ball r (r.re / 2), ‖F' z u‖ ≤ bound u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    intro z hz
    have hh := (abs_le.mp ((Complex.abs_re_le_norm (z - r)).trans hz.le)).1
    simp only [Complex.sub_re] at hh
    have hzr : r.re / 2 ≤ z.re := by linarith
    dsimp only [F', bound]
    rw [norm_neg, norm_integrand _ _ hu]
    simp only [Complex.add_re, Complex.one_re, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hzr) hu.le))
      (Real.rpow_nonneg hu.le _)
  have hd : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ z ∈ Metric.ball r (r.re / 2), HasDerivAt (fun w => integrand a w u) (F' z u) z := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact fun z _ => integrand_derivative a z hu
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand a) (F' := F') (bound := bound) (half_pos hr) hm
    (integrand_integrable ha hr) ((integrand_measurable (a + 1) r).neg) hb
    (real_majorant_integrable (by linarith : -1 < a.re) (half_pos hr)) hd).2
  simpa only [laplace, F', integral_neg] using hh

theorem laplace_analytic {a : ℂ} (ha : 0 < a.re) :
    AnalyticOnNhd ℂ (laplace a) {r : ℂ | 0 < r.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro r hr
  exact (laplace_derivative ha hr).differentiableAt.differentiableWithinAt

theorem real_rate {a : ℂ} (ha : 0 < a.re) {r : ℝ} (hr : 0 < r) :
    laplace a r = (r : ℂ) ^ (-a) * Gamma a := by
  have hh := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hr.le]
    exact Real.pi_ne_zero.symm
  simpa only [laplace, integrand, one_div, inv_cpow _ _ harg, cpow_neg, neg_mul] using hh

theorem complex_rate {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    laplace a r = r ^ (-a) * Gamma a := by
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (-a) * Gamma a) {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    exact ((differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (Or.inl hz))).mul_const _).differentiableWithinAt
  let q : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hq : Tendsto (fun n : ℕ => (q n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    simpa only [q, add_zero, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have hcl : (1 : ℂ) ∈ closure ({z : ℂ | laplace a z = z ^ (-a) * Gamma a} \ {1}) := by
    apply mem_closure_of_tendsto hq
    apply Filter.Eventually.of_forall
    intro n
    constructor
    · exact real_rate ha (by dsimp [q]; positivity)
    · have hn : q n ≠ 1 := by
        dsimp [q]
        have hh : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      simpa only [Set.mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj] using hn
  exact (laplace_analytic ha).eqOn_of_preconnected_of_mem_closure hg
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) hcl hr

end HardySupport.ComplexGammaLaplace
end
end

/-! ## HardySupport.GammaWeierstrass -/
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; see third_party/FORMAL_MATH_LICENSE.
Adapted from anthropics/formal-math, commit 16a5ce41304fcdaea4e0be7c132e1c361dc26da5.
Independently checked on the unchanged Lean/Mathlib 4.24.0 pin.
-/


noncomputable section
namespace HardySupport.GammaSeries
open Complex Filter Topology

def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN

  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]

  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS



end HardySupport.GammaSeries
end
end
