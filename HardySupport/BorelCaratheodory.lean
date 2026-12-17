import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.AnalyticReflection -/
section


/-! Analytic vanishing order under the affine reflection z ↦ 1-z. -/
noncomputable section
open Filter
open scoped Topology

namespace HardySupport.AnalyticReflection

theorem order_one_sub {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (1 - z)) (hfinite : analyticOrderAt f (1 - z) ≠ ⊤) :
    analyticOrderAt (fun w => f (1 - w)) z = analyticOrderAt f (1 - z) := by
  let m := analyticOrderNatAt f (1 - z)
  have hm : (m : ℕ∞) = analyticOrderAt f (1 - z) := Nat.cast_analyticOrderNatAt hfinite
  obtain ⟨g, hg, hgn, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  have ha : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  have hgc : AnalyticAt ℂ (fun w => g (1 - w)) z := hg.comp ha
  rw [← hm]
  apply (hf.comp ha).analyticOrderAt_eq_natCast.2
  refine ⟨fun w => (-1 : ℂ) ^ m * g (1 - w), analyticAt_const.mul hgc,
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hgn, ?_⟩
  have hh := hfg.comp_tendsto ha.continuousAt.tendsto
  filter_upwards [hh] with w hw
  simp only [smul_eq_mul] at hw ⊢
  rw [hw]
  change ((1 - w) - (1 - z)) ^ m * g (1 - w) = _
  rw [show (1 - w) - (1 - z) = (-1 : ℂ) * (w - z) by ring, mul_pow]
  ring

end HardySupport.AnalyticReflection
end
end

/-! ## HardySupport.BorelCaratheodory -/
section


/-! A Borel--Carathéodory estimate derived from the pinned Schwarz lemma.
The constants are deliberately generous. No real-part estimate is assumed
as an axiom, and the conclusion applies to actual analytic functions. -/
noncomputable section

namespace HardySupport.BorelCaratheodory
open Metric Set

def transform (M : ℝ) (w : ℂ) : ℂ := w / ((4 * M : ℂ) - w)

theorem denominator_ne_zero {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w.re ≤ M) :
    (4 * M : ℂ) - w ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, Complex.zero_re] at hh
  linarith

theorem norm_transform_lt_one {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w.re ≤ M) :
    ‖transform M w‖ < 1 := by
  have hn := denominator_ne_zero hM hw
  have hs : ‖w‖ ^ 2 < ‖(4 * M : ℂ) - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, sub_zero, zero_sub, add_zero]
    nlinarith
  have hl : ‖w‖ < ‖(4 * M : ℂ) - w‖ := by
    nlinarith [norm_nonneg w, norm_nonneg ((4 * M : ℂ) - w)]
  simpa only [transform, norm_div] using (div_lt_one (norm_pos_iff.2 hn)).2 hl

theorem transform_maps {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hM : 0 < M)
    (hc : f c = 0) (hreal : ∀ z ∈ ball c R, (f z).re ≤ M) :
    MapsTo (fun z => transform M (f z)) (ball c R)
      (ball (transform M (f c)) 1) := by
  intro z hz
  simpa [hc, transform, dist_zero_right] using norm_transform_lt_one hM (hreal z hz)

theorem transform_analytic {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (ball c R)) (hreal : ∀ z ∈ ball c R, (f z).re ≤ M) :
    AnalyticOnNhd ℂ (fun z => transform M (f z)) (ball c R) := by
  intro z hz
  exact (hf z hz).div (analyticAt_const.sub (hf z hz)) (denominator_ne_zero hM (hreal z hz))

theorem deriv_bound_center {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hc : f c = 0) (hreal : ∀ z ∈ ball c R, (f z).re ≤ M) :
    ‖deriv f c‖ ≤ 4 * M / R := by
  have hfc := hf c (mem_ball_self hR)
  have hden : (4 * M : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * M : ℝ) ≠ 0)
  have hd : HasDerivAt (fun z => transform M (f z)) (deriv f c / (4 * M : ℂ)) c := by
    have hh := hfc.differentiableAt.hasDerivAt.div
      ((hasDerivAt_const c (4 * M : ℂ)).sub hfc.differentiableAt.hasDerivAt)
      (denominator_ne_zero hM (hreal c (mem_ball_self hR)))
    convert hh using 1 <;> simp only [Pi.sub_apply, hc, sub_zero, zero_mul]
    field_simp
  have hh := Complex.norm_deriv_le_div_of_mapsTo_ball
    (transform_analytic hM hf hreal).differentiableOn (transform_maps hM hc hreal) hR
  rw [hd.deriv, norm_div] at hh
  have hn : ‖(4 * M : ℂ)‖ = 4 * M := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  rw [hn] at hh
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)).1 hh |>.trans_eq (by ring)

theorem norm_bound {f : ℂ → ℂ} {c z : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hc : f c = 0) (hreal : ∀ w ∈ ball c R, (f w).re ≤ M) (hz : z ∈ ball c R) :
    ‖f z‖ ≤ 4 * M * dist z c / (R - dist z c) := by
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (transform_analytic hM hf hreal).differentiableOn (transform_maps hM hc hreal) hz
  have hden := denominator_ne_zero hM (hreal z hz)
  have hrz : dist z c < R := hz
  have hn : ‖(4 * M : ℂ)‖ = 4 * M := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  simp only [hc, transform, sub_zero, zero_div, dist_zero_right, norm_div, one_div] at hh
  have h1 := (div_le_iff₀ (norm_pos_iff.2 hden)).1 hh
  have h2 : ‖(4 * M : ℂ) - f z‖ ≤ 4 * M + ‖f z‖ := by
    simpa only [hn] using norm_sub_le (4 * M : ℂ) (f z)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ R⁻¹ * dist z c)
  apply (le_div_iff₀ (by linarith : 0 < R - dist z c)).2
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hR.le
  field_simp [hR.ne'] at h4
  nlinarith

end HardySupport.BorelCaratheodory
end
end
