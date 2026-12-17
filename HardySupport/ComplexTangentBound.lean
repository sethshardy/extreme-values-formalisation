import HardySupport.BorelCaratheodory
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.BorelCaratheodoryDerivative -/
section


/-! Interior derivative estimate, using the checked Borel--Carathéodory
bound and the pinned Mathlib Cauchy estimate on a disk centred at the point.
The constant matches the generous constant used by the PNT+ Blaschke proof. -/
noncomputable section

namespace HardySupport.BorelCaratheodoryDerivative
open Metric Set

theorem bound {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hM : 0 < M) (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (h0 : f 0 = 0)
    (hre : ∀ w ∈ ball 0 R, (f w).re ≤ M) (hz : z ∈ closedBall 0 r) :
    ‖deriv f z‖ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
  have hR : 0 < R := hr.trans hrR
  have hd : 0 < R - r := sub_pos.mpr hrR
  have hρ : 0 < (R - r) / 2 := by positivity
  have hnz : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
  have hsmall : ∀ w ∈ closedBall z ((R - r) / 2), ‖w‖ ≤ (R + r) / 2 := by
    intro w hw
    have hw' : ‖w - z‖ ≤ (R - r) / 2 := by simpa [dist_eq_norm] using hw
    have ht : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - z) z
    linarith
  have hsub : closedBall z ((R - r) / 2) ⊆ ball 0 R := by
    intro w hw
    simpa only [mem_ball, dist_zero_right] using (hsmall w hw).trans_lt (by linarith)
  have hdiff : DiffContOnCl ℂ f (ball z ((R - r) / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ.ne']
    exact (hf.mono hsub).differentiableOn
  have hb : ∀ w ∈ sphere z ((R - r) / 2),
      ‖f w‖ ≤ 4 * M * (R + r) / (R - r) := by
    intro w hw
    have hwc := sphere_subset_closedBall hw
    have hwn := hsmall w hwc
    have hwr : ‖w‖ < R := by linarith
    have hh := HardySupport.BorelCaratheodory.norm_bound hR hM hf h0 hre (hsub hwc)
    simp only [dist_zero_right] at hh
    apply hh.trans
    have hfrac : ‖w‖ / (R - ‖w‖) ≤ (R + r) / (R - r) := by
      apply (div_le_div_iff₀ (sub_pos.mpr hwr) hd).2
      nlinarith [mul_nonneg hR.le (by linarith : 0 ≤ R + r - 2 * ‖w‖)]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hfrac
      (by positivity : 0 ≤ 4 * M)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff hb
  apply hc.trans
  apply (le_div_iff₀ (pow_pos hd 3)).2
  have he : (4 * M * (R + r) / (R - r) / ((R - r) / 2)) * (R - r) ^ 3 =
      8 * M * (R + r) * (R - r) := by field_simp; ring
  rw [he]
  nlinarith [mul_nonneg hM.le (sq_nonneg r), mul_nonneg hM.le (sq_nonneg R)]

end HardySupport.BorelCaratheodoryDerivative
end
end

/-! ## HardySupport.ComplexTangentBound -/
section


/-! A uniform elementary tangent bound away from the real axis. -/
noncomputable section
namespace HardySupport.ComplexTangentBound

theorem norm_le_three_of_im_ge_one {z : ℂ} (hz : 1 ≤ z.im) : ‖Complex.tan z‖ ≤ 3 := by
  have hscale : 2 * Real.exp (-z.im) ≤ Real.exp z.im := by
    have he := Real.add_one_le_exp (2 * z.im)
    have hm := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Real.exp (2 * z.im) by linarith [he])
      (Real.exp_pos (-z.im)).le
    rw [← Real.exp_add, show 2 * z.im + -z.im = z.im by ring] at hm
    exact hm
  let A := Complex.exp (z * Complex.I)
  let B := Complex.exp (-z * Complex.I)
  have hA : ‖A‖ = Real.exp (-z.im) := by simp [A, Complex.norm_exp, Complex.mul_re]
  have hB : ‖B‖ = Real.exp z.im := by simp [B, Complex.norm_exp, Complex.mul_re]
  have hden : 0 < ‖A + B‖ := by
    have hh := norm_sub_norm_le B (-A)
    rw [norm_neg, sub_neg_eq_add, add_comm] at hh
    rw [hA, hB] at hh
    linarith [Real.exp_pos (-z.im)]
  have hnum : ‖B - A‖ ≤ 3 * ‖A + B‖ := by
    have hlo := norm_sub_norm_le B (-A)
    rw [norm_neg, sub_neg_eq_add, add_comm] at hlo
    have hhi := norm_sub_le B A
    rw [hA, hB] at hlo hhi
    linarith
  have he : ‖Complex.tan z‖ = ‖B - A‖ / ‖A + B‖ := by
    simp only [Complex.tan, Complex.sin, Complex.cos, norm_div, norm_mul,
      Complex.norm_I, Complex.norm_ofNat, mul_one]
    dsimp [A, B]
    ring
  rw [he]
  exact (div_le_iff₀ hden).2 hnum

theorem norm_le_three {z : ℂ} (hz : 1 ≤ |z.im|) : ‖Complex.tan z‖ ≤ 3 := by
  rcases le_total 0 z.im with h | h
  · exact norm_le_three_of_im_ge_one (by rwa [abs_of_nonneg h] at hz)
  · have hn : 1 ≤ (-z).im := by simpa only [Complex.neg_im, abs_of_nonpos h] using hz
    simpa only [Complex.tan_neg, norm_neg] using norm_le_three_of_im_ge_one hn

end HardySupport.ComplexTangentBound
end
end
