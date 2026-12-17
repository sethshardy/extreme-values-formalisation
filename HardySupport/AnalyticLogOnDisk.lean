import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.AffineAnalyticOrder -/
section


/-! A nonconstant affine change of variable, and division by a nonzero
constant, preserve analytic vanishing order. -/
noncomputable section
namespace HardySupport.AffineAnalyticOrder
open Filter
open scoped Topology

theorem order_eq {f : ℂ → ℂ} {c a b w : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : AnalyticAt ℂ f (c + a * w)) (hfinite : analyticOrderAt f (c + a * w) ≠ ⊤) :
    analyticOrderAt (fun z => f (c + a * z) / b) w = analyticOrderAt f (c + a * w) := by
  obtain ⟨g, hg, hgne, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  have hmap : AnalyticAt ℂ (fun z : ℂ => c + a * z) w :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hfa : AnalyticAt ℂ (fun z => f (c + a * z) / b) w :=
    (hf.comp (f := fun z : ℂ => c + a * z) hmap).div analyticAt_const hb
  calc
    analyticOrderAt (fun z => f (c + a * z) / b) w =
        (analyticOrderNatAt f (c + a * w) : ℕ∞) := by
      apply hfa.analyticOrderAt_eq_natCast.mpr
      refine ⟨fun z => a ^ analyticOrderNatAt f (c + a * w) * g (c + a * z) / b,
        (analyticAt_const.mul (hg.comp (f := fun z : ℂ => c + a * z) hmap)).div analyticAt_const hb,
        div_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hgne) hb, ?_⟩
      filter_upwards [hfg.comp_tendsto hmap.continuousAt] with z hz
      simp only [Function.comp_apply] at hz
      rw [hz]
      simp only [smul_eq_mul]
      rw [show c + a * z - (c + a * w) = a * (z - w) by ring, mul_pow]
      ring
    _ = analyticOrderAt f (c + a * w) := ENat.coe_toNat hfinite

end HardySupport.AffineAnalyticOrder
end
end

/-! ## HardySupport.AnalyticLogOnDisk -/
section


/-! A normalized analytic logarithm on a disk for an actual nonvanishing
analytic function. It is constructed from a primitive of f'/f, using the
pinned Mathlib primitive theorem, rather than assuming a logarithm exists. -/
noncomputable section

namespace HardySupport.AnalyticLogOnDisk
open Metric Set

theorem exists_normalized_log {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball c R) ∧ g c = 0 ∧
      ∀ z ∈ ball c R, HasDerivAt g (logDeriv f z) z ∧ Complex.exp (g z) = f z / f c := by
  have hl : AnalyticOnNhd ℂ (logDeriv f) (ball c R) := by
    intro z hz
    exact (hf z hz).deriv.div (hf z hz) (hne z hz)
  obtain ⟨G, hG⟩ := hl.differentiableOn.isExactOn_ball
  let g : ℂ → ℂ := fun z => G z - G c
  have hdg : ∀ z ∈ ball c R, HasDerivAt g (logDeriv f z) z := by
    intro z hz
    exact (hG z hz).sub_const (G c)
  have hg : AnalyticOnNhd ℂ g (ball c R) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hdg z hz).differentiableAt.differentiableWithinAt)
      isOpen_ball
  have hgc : g c = 0 := sub_self _
  let H : ℂ → ℂ := fun z => Complex.exp (-g z) * f z
  have hdH : ∀ z ∈ ball c R, HasDerivAt H 0 z := by
    intro z hz
    have hh := (hdg z hz).neg.cexp.mul (hf z hz).differentiableAt.hasDerivAt
    convert hh using 1
    simp only [logDeriv_apply]
    field_simp [hne z hz]
    <;> ring
  refine ⟨g, hg, hgc, ?_⟩
  intro z hz
  refine ⟨hdg z hz, ?_⟩
  have hc : c ∈ ball c R := mem_ball_self hR
  have he : H z = H c := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball c R).isPreconnected
    (fun w hw => (hdH w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hdH w hw).deriv) hz hc
  have hHc : H c = f c := by simp [H, hgc]
  rw [hHc] at he
  have hexp : Complex.exp (g z) * Complex.exp (-g z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hv : f z = Complex.exp (g z) * f c := by
    calc
      f z = (Complex.exp (g z) * Complex.exp (-g z)) * f z := by rw [hexp, one_mul]
      _ = Complex.exp (g z) * H z := by dsimp [H]; ring
      _ = Complex.exp (g z) * f c := by rw [he]
  exact (eq_div_iff (hne c hc)).2 hv.symm

theorem real_part_eq_log_norm_ratio {f g : ℂ → ℂ} {c z : ℂ}
    (hfz : f z ≠ 0) (hfc : f c ≠ 0) (hexp : Complex.exp (g z) = f z / f c) :
    (g z).re = Real.log ‖f z‖ - Real.log ‖f c‖ := by
  have hh := congrArg norm hexp
  rw [Complex.norm_exp, norm_div] at hh
  calc
    (g z).re = Real.log (Real.exp (g z).re) := (Real.log_exp _).symm
    _ = _ := by rw [hh, Real.log_div (norm_ne_zero_iff.2 hfz) (norm_ne_zero_iff.2 hfc)]

end HardySupport.AnalyticLogOnDisk
end
end
