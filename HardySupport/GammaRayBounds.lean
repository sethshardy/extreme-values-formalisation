import HardySupport.GammaSectorGeometry

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.GammaRayRemainders -/
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; see third_party/FORMAL_MATH_LICENSE.
Sector refinement of the attributed GammaVertical interval remainder proof.
-/


noncomputable section
namespace HardySupport.GammaRay
open Complex Filter Topology MeasureTheory intervalIntegral Set GammaVertical GammaSector
variable {κ : ℝ} {w : ℂ}

theorem norm_shift_ge (h : RayControl κ w) {x : ℝ} (hx : 0 ≤ x) :
    κ * ‖w‖ ≤ ‖(x : ℂ) + w‖ := by
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖w‖ ≤ x + ‖w‖) h.pos.le).trans (h.bound x hx)

theorem natp1_lower (h : RayControl κ w) (n : ℕ) :
    κ * ((n : ℝ) + 1 + ‖w‖) ≤ ‖(n : ℂ) + 1 + w‖ := by
  simpa only [natp1_cast] using h.bound ((n : ℝ) + 1) (by positivity)

theorem norm_eps_le (h : RayControl κ w) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * (κ * ‖w‖)) := by
  have hmw := GammaSlit.add_ne_zero h.slit hm
  have hk := h.pos
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  unfold eps
  calc
    _ ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 /
        (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * (κ * ‖w‖)) := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · refine (ContinuousOn.intervalIntegrable ?_).norm
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        exact mul_ne_zero (pow_ne_zero _ hmw) (GammaSlit.add_ne_zero h.slit (by linarith [hx.1]))
      · exact (by fun_prop : Continuous fun x : ℝ =>
          (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * (κ * ‖w‖))).intervalIntegrable _ _
      · intro x hx
        have hxw := norm_shift_ge h (show 0 ≤ x by linarith [hx.1])
        rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
      simp only [sub_self, add_sub_cancel_left, integral_pow]
      norm_num
      field_simp

theorem norm_rho_le (h : RayControl κ w) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * (κ * ‖w‖)) := by
  have hk := h.pos
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hn1 : 0 < ‖(n : ℂ) + 1 + w‖ := norm_pos_iff.mpr (GammaSlit.natp1_ne_zero h.slit n)
  have hb : κ * ‖w‖ ≤ ‖(n : ℂ) + 2 + w‖ := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
      norm_shift_ge h (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem norm_eps_natp1_le (h : RayControl κ w) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * (κ * ‖w‖)) := by
  simpa only [natp1_cast] using norm_eps_le h (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)

theorem inv_norm_sq_le_telescope (h : RayControl κ w) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤
      (1 / κ ^ 2) * (1 / ((n : ℝ) + ‖w‖) - 1 / ((n : ℝ) + 1 + ‖w‖)) := by
  have hk := h.pos
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hp : 0 < (n : ℝ) + ‖w‖ := by positivity
  have hp1 : 0 < (n : ℝ) + 1 + ‖w‖ := by positivity
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ κ * ((n : ℝ) + 1 + ‖w‖)) (natp1_lower h n) 2
  calc
    _ ≤ 1 / (κ * ((n : ℝ) + 1 + ‖w‖)) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hb
    _ ≤ _ := by
      rw [show 1 / ((n : ℝ) + ‖w‖) - 1 / ((n : ℝ) + 1 + ‖w‖) =
        1 / (((n : ℝ) + ‖w‖) * ((n : ℝ) + 1 + ‖w‖)) by field_simp; ring]
      rw [one_div_mul_one_div, mul_pow]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg κ)
      nlinarith

theorem sum_inv_norm_sq_le (h : RayControl κ w) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (κ ^ 2 * ‖w‖) := by
  have hk := h.pos
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  calc
    _ ≤ ∑ n ∈ Finset.range N, (1 / κ ^ 2) *
        (1 / ((n : ℝ) + ‖w‖) - 1 / ((n : ℝ) + 1 + ‖w‖)) :=
      Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope h n
    _ = (1 / κ ^ 2) * (1 / ‖w‖ - 1 / ((N : ℝ) + ‖w‖)) := by
      rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
        rw [show (i : ℝ) + 1 + ‖w‖ = (((i + 1 : ℕ) : ℝ) + ‖w‖) by push_cast; ring]),
        Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + ‖w‖)) N]
      push_cast
      ring
    _ ≤ _ := by
      have he : 0 ≤ 1 / ((N : ℝ) + ‖w‖) := by positivity
      have hm := mul_le_mul_of_nonneg_left (show 1 / ‖w‖ - 1 / ((N : ℝ) + ‖w‖) ≤ 1 / ‖w‖ by linarith)
        (show 0 ≤ 1 / κ ^ 2 by positivity)
      simpa only [one_div_mul_one_div] using hm

theorem summable_inv_norm_sq (h : RayControl κ w) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hk := h.pos
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have hh := Real.summable_one_div_nat_pow.mpr one_lt_two
    exact_mod_cast (summable_nat_add_iff 1).mpr hh
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left (1 / κ ^ 2))
  have hb : κ * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + 1 + w‖ := by
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hk.le).trans (natp1_lower h n)
  have hh := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (κ * ((n : ℝ) + 1)) ^ 2)
    (pow_le_pow_left₀ (by positivity) hb 2)
  simpa only [mul_pow, one_div_mul_one_div] using hh

theorem tsum_inv_norm_sq_le (h : RayControl κ w) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (κ ^ 2 * ‖w‖) :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le h)

theorem tendsto_inv_natp1 (h : RayControl κ w) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  have hk := h.pos
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / κ))
    (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have hb : κ * ((N : ℝ) + 1) ≤ ‖(N : ℂ) + 1 + w‖ :=
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hk.le).trans (natp1_lower h N)
  have hh := one_div_le_one_div_of_le (by positivity : 0 < κ * ((N : ℝ) + 1)) hb
  simpa only [inv_eq_one_div, one_div_mul_one_div] using hh

theorem norm_eps_zero_le (h : RayControl κ w) :
    ‖eps w 0‖ ≤ 1 / (3 * κ * ‖w‖ ^ 3) := by
  have hh := norm_eps_le h (m := 0) le_rfl
  simp only [Complex.ofReal_zero, zero_add] at hh
  convert hh using 1
  congr 1
  ring

end HardySupport.GammaRay
end
end

/-! ## HardySupport.GammaRayBounds -/
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; see third_party/FORMAL_MATH_LICENSE.
Sector refinement of the attributed GammaVertical series remainder proof.
-/


noncomputable section
namespace HardySupport.GammaRay
open Complex Filter Topology MeasureTheory intervalIntegral Set GammaVertical GammaSector
variable {κ : ℝ} {w : ℂ}

theorem summable_rho (h : RayControl κ w) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq h).mul_left (1 / (κ * ‖w‖))) fun n => ?_
  refine le_trans (norm_rho_le h n) (le_of_eq ?_)
  field_simp

theorem summable_eps (h : RayControl κ w) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq h).mul_left (1 / (3 * (κ * ‖w‖))))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le h n) (le_of_eq ?_)
  field_simp

theorem summable_norm_rho (h : RayControl κ w) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq h).mul_left (1 / (κ * ‖w‖)))
  refine le_trans (norm_rho_le h n) (le_of_eq ?_)
  field_simp

theorem summable_norm_eps (h : RayControl κ w) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq h).mul_left (1 / (3 * (κ * ‖w‖))))
  refine le_trans (norm_eps_natp1_le h n) (le_of_eq ?_)
  field_simp

theorem norm_tsum_rho_le (h : RayControl κ w) :
    ‖∑' n, rho w n‖ ≤ 1 / (κ ^ 3 * ‖w‖ ^ 2) := by
  have hk := h.pos
  have ht0 : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hS := tsum_inv_norm_sq_le h
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho h)
    _ ≤ ∑' n : ℕ, (1 / (κ * ‖w‖)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho h)
          ((summable_inv_norm_sq h).mul_left _)
        refine le_trans (norm_rho_le h n) (le_of_eq ?_)
        field_simp
    _ = (1 / (κ * ‖w‖)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (κ * ‖w‖)) * (1 / (κ ^ 2 * ‖w‖)) := by gcongr
    _ = 1 / (κ ^ 3 * ‖w‖ ^ 2) := by field_simp

theorem norm_tsum_eps_le (h : RayControl κ w) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (1 / 3) / (κ ^ 3 * ‖w‖ ^ 2) := by
  have hk := h.pos
  have ht0 : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hS := tsum_inv_norm_sq_le h
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps h)
    _ ≤ ∑' n : ℕ, (1 / (3 * (κ * ‖w‖))) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps h)
          ((summable_inv_norm_sq h).mul_left _)
        refine le_trans (norm_eps_natp1_le h n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * (κ * ‖w‖))) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * (κ * ‖w‖))) * (1 / (κ ^ 2 * ‖w‖)) := by gcongr
    _ = (1 / 3) / (κ ^ 3 * ‖w‖ ^ 2) := by field_simp

theorem digamma_eq (h : RayControl κ w) (hmem : w ∈ Complex.integerComplement) :
    GammaSeries.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hL := (GammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat

  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [GammaSlit.partial_sum_eq h.slit N]
      push_cast
      ring
    simp_rw [e]
    refine (((GammaSlit.tendsto_harmonic_sub_clog h.slit).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 h)).add
        (summable_rho h).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps h).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

theorem digamma_stirling (h : RayControl κ w) (hmem : w ∈ Complex.integerComplement) :
    ‖GammaSeries.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤
      (2 / κ + 2 / κ ^ 3) / ‖w‖ ^ 2 := by
  have hk := h.pos
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hw0 : w ≠ 0 := norm_pos_iff.mp hn
  have h1w : 1 + w ≠ 0 := by
    simpa only [Complex.ofReal_one] using GammaSlit.add_ne_zero h.slit (show (0 : ℝ) ≤ 1 by norm_num)
  have hid := digamma_eq h hmem
  have hlog := GammaSlit.log_one_add_sub_log h.slit
  have key : GammaSeries.digamma w - Complex.log w + (1 / 2 : ℂ) / w =
      -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 -
        (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w +
        (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by rw [← hlog]; ring]
    field_simp [hw0, h1w] <;> ring
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ 1 / (κ * ‖w‖ ^ 2) := by
    have hs : κ ≤ ‖1 + w‖ := by
      have hh := h.bound 1 (by norm_num)
      simp only [Complex.ofReal_one] at hh
      nlinarith [mul_nonneg hk.le (norm_nonneg w)]
    rw [norm_div, norm_neg, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc
      _ ≤ 1 / (‖w‖ ^ 2 * ‖1 + w‖) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        simpa only [mul_comm κ] using mul_le_mul_of_nonneg_left hs (sq_nonneg ‖w‖)
  have b2 : ‖eps w 0‖ ≤ 1 / (κ * ‖w‖ ^ 2) := by
    apply (norm_eps_zero_le h).trans
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ κ * ‖w‖ ^ 2 by positivity)
      (show 0 ≤ 3 * ‖w‖ - 1 by linarith [h.norm_ge])]
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / (κ ^ 3 * ‖w‖ ^ 2) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact (show (1 / 2 : ℝ) * ‖∑' n, rho w n‖ ≤ ‖∑' n, rho w n‖ by
      nlinarith [norm_nonneg (∑' n, rho w n)]).trans (norm_tsum_rho_le h)
  have b4 : ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ 1 / (κ ^ 3 * ‖w‖ ^ 2) :=
    (norm_tsum_eps_le h).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rw [key]
  calc
    _ ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ +
        ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
      have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 -
        (1 / 2 : ℂ) * ∑' n, rho w n) (∑' n : ℕ, eps w ((n : ℝ) + 1))
      have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0)
        ((1 / 2 : ℂ) * ∑' n, rho w n)
      have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
      linarith
    _ ≤ 1 / (κ * ‖w‖ ^ 2) + 1 / (κ * ‖w‖ ^ 2) +
        1 / (κ ^ 3 * ‖w‖ ^ 2) + 1 / (κ ^ 3 * ‖w‖ ^ 2) := by gcongr
    _ = _ := by field_simp <;> ring

end HardySupport.GammaRay
end
end
