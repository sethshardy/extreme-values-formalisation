import HardySupport.GammaRadialGeometry

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.GammaSlitIntervals -/
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; see third_party/FORMAL_MATH_LICENSE.
Adapted from anthropics/formal-math, commit 16a5ce41304fcdaea4e0be7c132e1c361dc26da5.
Independently checked on the unchanged Lean/Mathlib 4.24.0 pin.
-/


/-! Exact logarithmic-derivative interval identities on the full slit plane.
Refines the attributed vertical proof; no asymptotic estimate is assumed. -/
noncomputable section
namespace HardySupport.GammaSlit
open Complex Filter Topology MeasureTheory intervalIntegral Set GammaVertical

theorem add_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane := by
  rcases Complex.mem_slitPlane_iff.mp hw with hre | him
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using add_pos_of_nonneg_of_pos hx hre))
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using him))

theorem add_ne_zero {w : ℂ} (hw : w ∈ Complex.slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ≠ 0 := Complex.slitPlane_ne_zero (add_mem_slitPlane hw hx)

theorem hasDerivAt_log_add {w : ℂ} (hw : w ∈ Complex.slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : w ∈ Complex.slitPlane) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

theorem integral_inv_add_eq {w : ℂ} (hw : w ∈ Complex.slitPlane) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

theorem natp1_ne_zero {w : ℂ} (hw : w ∈ Complex.slitPlane) (n : ℕ) :
    (n : ℂ) + 1 + w ≠ 0 := by
  simpa only [natp1_cast] using add_ne_zero hw (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)

variable {w : ℂ}

theorem inv_natp1_eq (hw : w ∈ Complex.slitPlane) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

theorem inv_natp1_sq_eq (hw : w ∈ Complex.slitPlane) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

theorem partial_sum_eq (hw : w ∈ Complex.slitPlane) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

theorem log_one_add_sub_log (hw : w ∈ Complex.slitPlane) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

theorem tendsto_harmonic_sub_clog (hw : w ∈ Complex.slitPlane) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by

  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, GammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

end HardySupport.GammaSlit
end
end

/-! ## HardySupport.GammaSectorGeometry -/
section


/-! Uniform distance from the negative real ray on each closed sector. -/
noncomputable section
namespace HardySupport.GammaSector
open Complex Set

def separation (η : ℝ) : ℝ := (1 - Real.cos η) / 2

theorem separation_pos {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi) :
    0 < separation η := by
  have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi by simp [Real.pi_pos.le])
    (show η ∈ Icc 0 Real.pi from ⟨hη.le, hηπ.le⟩) hη
  simp only [Real.cos_zero] at h
  unfold separation
  linarith

theorem separation_le_one (η : ℝ) : separation η ≤ 1 := by
  have h := Real.neg_one_le_cos η
  unfold separation
  linarith

theorem re_lower_bound {η : ℝ} (hη : 0 < η) {w : ℂ}
    (harg : |w.arg| ≤ Real.pi - η) : -Real.cos η * ‖w‖ ≤ w.re := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg w.arg)
    (by linarith : Real.pi - η ≤ Real.pi) harg
  rw [Real.cos_abs, Real.cos_pi_sub] at hc
  have hm := mul_le_mul_of_nonneg_left hc (norm_nonneg w)
  rw [Complex.norm_mul_cos_arg] at hm
  nlinarith

theorem ray_norm_lower_bound {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi)
    {w : ℂ} (harg : |w.arg| ≤ Real.pi - η) {x : ℝ} (hx : 0 ≤ x) :
    separation η * (x + ‖w‖) ≤ ‖(x : ℂ) + w‖ := by
  have hk := separation_pos hη hηπ
  have hk1 := separation_le_one η
  have hre := re_lower_bound hη harg
  have hs : ‖(x : ℂ) + w‖ ^ 2 = x ^ 2 + 2 * x * w.re + ‖w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]
    ring
  have hpoly : 0 ≤ ‖(x : ℂ) + w‖ ^ 2 - separation η * (x + ‖w‖) ^ 2 := by
    rw [hs, show x ^ 2 + 2 * x * w.re + ‖w‖ ^ 2 - separation η * (x + ‖w‖) ^ 2 =
      2 * x * (w.re + Real.cos η * ‖w‖) +
        ((1 + Real.cos η) / 2) * (x - ‖w‖) ^ 2 by unfold separation; ring]
    exact add_nonneg (mul_nonneg (by positivity) (by nlinarith))
      (mul_nonneg (by linarith [Real.neg_one_le_cos η]) (sq_nonneg _))
  have hkk : separation η ^ 2 ≤ separation η := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hkk (sq_nonneg (x + ‖w‖))
  have hl := mul_nonneg hk.le (add_nonneg hx (norm_nonneg w))
  nlinarith [norm_nonneg ((x : ℂ) + w)]

theorem mem_slitPlane {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : w ≠ 0)
    (harg : |w.arg| ≤ Real.pi - η) : w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, hw⟩
  intro he
  rw [he, abs_of_pos Real.pi_pos] at harg
  linarith

theorem integerComplement_of_re_neg {w : ℂ} (hw : w ∈ Complex.slitPlane)
    (hre : w.re < 0) : w ∈ Complex.integerComplement := by
  rcases Complex.mem_slitPlane_iff.mp hw with hpos | him
  · linarith
  · rintro ⟨k, hk⟩
    exact him (by simpa using (congrArg Complex.im hk).symm)

/-- Elementary geometric data for a horizontal ray; contains no Gamma estimate. -/
structure RayControl (κ : ℝ) (w : ℂ) : Prop where
  pos : 0 < κ
  norm_ge : 2 ≤ ‖w‖
  slit : w ∈ Complex.slitPlane
  bound : ∀ x : ℝ, 0 ≤ x → κ * (x + ‖w‖) ≤ ‖(x : ℂ) + w‖

theorem control_of_sector {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi)
    {w : ℂ} (hn : 2 ≤ ‖w‖) (harg : |w.arg| ≤ Real.pi - η) :
    RayControl (separation η) w := by
  refine ⟨separation_pos hη hηπ, hn, ?_, fun x hx => ray_norm_lower_bound hη hηπ harg hx⟩
  exact mem_slitPlane hη (norm_ne_zero_iff.mp (by linarith : ‖w‖ ≠ 0)) harg

end HardySupport.GammaSector
end
end
