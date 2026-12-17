import HardySupport.GammaRadialGeometry

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.GammaRadialBounds -/
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; see third_party/FORMAL_MATH_LICENSE.
Full-norm refinement of the attributed GammaVertical proof.
-/


/-! Full-norm right-half-plane refinement of the ported vertical estimate.
The remainder algebra follows the GammaVertical proof, attributed there to
formal-math (Apache-2.0); only the lower-bound geometry changes here. -/
noncomputable section
namespace HardySupport.GammaRadial
open Complex Filter Topology MeasureTheory intervalIntegral Set GammaVertical
variable {w : ℂ}

theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + ‖w‖ ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, zero_add]
  nlinarith [mul_nonneg hw.le (show 0 ≤ (n : ℝ) + 1 by positivity)]

theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + ‖w‖) - 1 / ((n : ℝ) + 1 + ‖w‖)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < ‖w‖ := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + ‖w‖ ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + ‖w‖) - 1 / ((n : ℝ) + 1 + ‖w‖)
      = 1 / (((n : ℝ) + ‖w‖) * ((n : ℝ) + 1 + ‖w‖)) := by
    field_simp; ring
  rw [htele]
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + ‖w‖ ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + ‖w‖) * ((n : ℝ) + 1 + ‖w‖))) := by
        rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - ‖w‖)]

theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / ‖w‖ := by
  have ht0 : 0 < ‖w‖ := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + ‖w‖) - 1 / ((n : ℝ) + 1 + ‖w‖)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / ‖w‖ - 1 / ((N : ℝ) + ‖w‖)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + ‖w‖) = (((i + 1 : ℕ) : ℝ) + ‖w‖) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + ‖w‖)) N]
        push_cast
        ring
    _ ≤ 2 / ‖w‖ := by
        have : 0 ≤ 1 / ((N : ℝ) + ‖w‖) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / ‖w‖)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * ‖w‖)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / ‖w‖))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * ‖w‖)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / ‖w‖ :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) :
    ‖∑' n, rho w n‖ ≤ 2 / ‖w‖ ^ 2 := by
  have ht0 : 0 < ‖w‖ := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / ‖w‖) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / ‖w‖) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / ‖w‖) * (2 / ‖w‖) := by gcongr
    _ = 2 / ‖w‖ ^ 2 := by field_simp

theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / ‖w‖ ^ 2 := by
  have ht0 : 0 < ‖w‖ := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * ‖w‖)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * ‖w‖)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * ‖w‖)) * (2 / ‖w‖) := by gcongr
    _ = (2 / 3) / ‖w‖ ^ 2 := by field_simp

theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) (hmem : w ∈ Complex.integerComplement) :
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
      rw [partial_sum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) : ‖eps w 0‖ ≤ (1 / 3) / ‖w‖ ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < ‖w‖ := by linarith
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * ‖w‖) := h
    _ = (1 / 3) / ‖w‖ ^ 3 := by field_simp

theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ ‖w‖) (hmem : w ∈ Complex.integerComplement) :
    ‖GammaSeries.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / ‖w‖ ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < ‖w‖ := by linarith
  have hwn : ‖w‖ ≤ ‖w‖ := le_rfl
  have h1wn : ‖w‖ ≤ ‖1 + w‖ := by simpa only [Complex.ofReal_one] using norm_le_norm_add hw.le (show (0 : ℝ) ≤ 1 by norm_num)
  have hid := digamma_eq hw ht hmem
  have hlog := log_one_add_sub_log hw

  have key : GammaSeries.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / ‖w‖ ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc ‖w‖ ^ 2 = ‖w‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / ‖w‖ ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : ‖w‖ ^ 3 = ‖w‖ ^ 2 * ‖w‖ := by ring
    rw [h3]
    have : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / ‖w‖ ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / ‖w‖ ^ 2) := h
      _ = 1 / ‖w‖ ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / ‖w‖ ^ 2 + (2 / 3) / ‖w‖ ^ 2 + 1 / ‖w‖ ^ 2 + (2 / 3) / ‖w‖ ^ 2 := by
        gcongr
    _ ≤ 3 / ‖w‖ ^ 2 := by
        have hpos : 0 < ‖w‖ ^ 2 := by positivity
        rw [show (1 / 2) / ‖w‖ ^ 2 + (2 / 3) / ‖w‖ ^ 2 + 1 / ‖w‖ ^ 2 + (2 / 3) / ‖w‖ ^ 2
          = (17 / 6) / ‖w‖ ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end HardySupport.GammaRadial
end
end

/-! ## HardySupport.GammaRightHalfPlane -/
section


/-! The full-norm digamma estimate on the closed right half-plane, including
positive integers and the imaginary-axis boundary, by continuity. -/
noncomputable section
namespace HardySupport.GammaRightHalfPlane
open Complex Filter Topology Set

theorem mem_slitPlane {w : ℂ} (hw : 0 ≤ w.re) (hne : w ≠ 0) : w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hre : 0 < w.re
  · exact Or.inl hre
  · refine Or.inr ?_
    intro him
    exact hne (Complex.ext (by simpa using le_antisymm (le_of_not_gt hre) hw) him)

theorem ne_neg_nat {w : ℂ} (hw : w ∈ Complex.slitPlane) (n : ℕ) : w ≠ -(n : ℂ) := by
  intro he
  subst w
  have hh := Complex.mem_slitPlane_iff.mp hw
  simp only [Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im,
    neg_zero] at hh
  rcases hh with hh | hh
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · exact hh rfl

theorem gamma_analytic {w : ℂ} (hw : w ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.Gamma w := by
  exact (DifferentiableOn.analyticOnNhd
    (fun z hz => (Complex.differentiableAt_Gamma z (ne_neg_nat hz)).differentiableWithinAt)
    Complex.isOpen_slitPlane) w hw

theorem error_continuousAt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContinuousAt (fun z : ℂ => logDeriv Complex.Gamma z - Complex.log z + 1 / (2 * z)) w := by
  have hΓ := gamma_analytic hw
  have hΓne := Complex.Gamma_ne_zero (ne_neg_nat hw)
  have hlog : ContinuousAt (logDeriv Complex.Gamma) w := (hΓ.deriv.div hΓ hΓne).continuousAt
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hden : (2 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw0
  exact (hlog.sub (continuousAt_clog hw)).add
    (continuousAt_const.div (continuousAt_const.mul continuousAt_id) hden)

def approach (w : ℂ) (n : ℕ) : ℂ := w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (1 + Complex.I)

theorem approach_tendsto (w : ℂ) : Tendsto (approach w) atTop (𝓝 w) := by
  have he := Complex.continuous_ofReal.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [approach, Complex.ofReal_zero, zero_mul, add_zero] using
    (he.mul_const (1 + Complex.I)).const_add w

theorem approach_re_pos {w : ℂ} (hw : 0 ≤ w.re) (n : ℕ) : 0 < (approach w n).re := by
  have he : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  simp only [approach, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.I_re, add_zero, zero_mul, mul_one, sub_zero]
  linarith

theorem eventually_approach_nonreal (w : ℂ) : ∀ᶠ n in atTop, (approach w n).im ≠ 0 := by
  by_cases him : w.im = 0
  · filter_upwards with n
    have he : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hi : (approach w n).im = (1 : ℝ) / ((n : ℝ) + 1) := by
      simp only [approach, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, add_zero, zero_add, zero_mul, mul_one, him]
    rw [hi]
    exact ne_of_gt he
  · exact (approach_tendsto w).eventually (Complex.continuous_im.continuousAt.eventually_ne him)

theorem stirling {w : ℂ} (hw : 0 ≤ w.re) (hn : 2 ≤ ‖w‖) :
    ‖logDeriv Complex.Gamma w - Complex.log w + 1 / (2 * w)‖ ≤ 3 / ‖w‖ ^ 2 := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖w‖ ≠ 0)
  have hslit := mem_slitPlane hw hw0
  have ht := approach_tendsto w
  have hleft := ((error_continuousAt hslit).norm.tendsto).comp ht
  have hright : Tendsto (fun n => 3 / ‖approach w n‖ ^ 2) atTop (𝓝 (3 / ‖w‖ ^ 2)) :=
    (continuousAt_const.div (continuous_norm.continuousAt.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))).tendsto.comp ht
  have hn' : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ ‖approach w n‖ := by
    exact ((continuous_norm.continuousAt.tendsto.comp ht).eventually
      (eventually_ge_nhds (by linarith : (1 / 2 : ℝ) < ‖w‖)))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hn', eventually_approach_nonreal w] with n hn' him
  have hmem : approach w n ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    exact him (by simpa using (congrArg Complex.im hk).symm)
  have hb := GammaRadial.digamma_stirling (approach_re_pos hw n) hn' hmem
  simpa only [GammaSeries.digamma, div_div] using hb

end HardySupport.GammaRightHalfPlane
end
end
