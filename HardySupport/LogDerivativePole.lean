import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.LogDerivativeElementary -/
section


/-! Elementary logarithmic derivatives used in the zeta functional equation. -/
noncomputable section

namespace HardySupport.LogDerivativeElementary

theorem exp_linear (a z : ℂ) : logDeriv (fun w => Complex.exp (a * w)) z = a := by
  have hd := ((hasDerivAt_id z).const_mul a).cexp
  simp only [id_eq, mul_one] at hd
  rw [logDeriv_apply, hd.deriv]
  field_simp [Complex.exp_ne_zero]

theorem cos_linear (a z : ℂ) (hc : Complex.cos (a * z) ≠ 0) :
    logDeriv (fun w => Complex.cos (a * w)) z = -a * Complex.tan (a * z) := by
  have hd := ((hasDerivAt_id z).const_mul a).ccos
  simp only [id_eq, mul_one] at hd
  rw [logDeriv_apply, hd.deriv, Complex.tan_eq_sin_div_cos]
  ring

end HardySupport.LogDerivativeElementary
end
end

/-! ## HardySupport.LogDerivativePole -/
section


/-!
# The logarithmic derivative at a zero of finite analytic order

This is the local multiplicity calculation in the residue step of the
classical explicit formula. It asserts a punctured-neighbourhood limit,
not a global contour identity or an estimate for a sum over zeros.
-/
noncomputable section
open Filter
open scoped Topology
namespace HardySupport.LogDerivativePole

theorem logDeriv_sub (z w : ℂ) : logDeriv (fun y => y - z) w = 1 / (w - z) := by
  simp [logDeriv_apply]

theorem limit_of_factorization {f g : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g z) (hgn : g z ≠ 0)
    (hfg : f =ᶠ[𝓝 z] fun w => (w - z) ^ n * g w) :
    Tendsto (fun w => (w - z) * logDeriv f w) (𝓝[≠] z) (𝓝 (n : ℂ)) := by
  have hc : ContinuousAt (logDeriv g) z := by
    exact hg.deriv.continuousAt.div hg.continuousAt hgn
  have hlim : Tendsto (fun w => (n : ℂ) + (w - z) * logDeriv g w)
      (𝓝[≠] z) (𝓝 (n : ℂ)) := by
    have hh : ContinuousAt (fun w : ℂ => (n : ℂ) + (w - z) * logDeriv g w) z :=
      continuousAt_const.add ((continuousAt_id.sub_const z).mul hc)
    simpa only [sub_self, zero_mul, add_zero] using
      (hh.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
  apply hlim.congr'
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds,
    hfg.deriv.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hgn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hd hgw hgnw hwz
  have hpow : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwz)
  have hlog : logDeriv f w = logDeriv (fun y => (y - z) ^ n * g y) w := by
    simp only [logDeriv_apply, hw, hd]
  rw [hlog, logDeriv_mul w hpow hgnw (by fun_prop) hgw.differentiableAt,
    logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => y - z) w), logDeriv_sub]
  field_simp [sub_ne_zero.mpr hwz]

theorem limit_of_finite_order {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfinite : analyticOrderAt f z ≠ ⊤) :
    Tendsto (fun w => (w - z) * (deriv f w / f w)) (𝓝[≠] z)
      (𝓝 ((analyticOrderAt f z).toNat : ℂ)) := by
  obtain ⟨g, hg, hgn, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  have hh : f =ᶠ[𝓝 z] fun w => (w - z) ^ analyticOrderNatAt f z * g w := by
    simpa only [smul_eq_mul] using hfg
  simpa only [logDeriv_apply, analyticOrderNatAt] using
    limit_of_factorization (analyticOrderNatAt f z) hg hgn hh

end HardySupport.LogDerivativePole
end
end
