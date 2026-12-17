import HardySupport.LogDerivativePole

/-! Analytic regular parts after subtracting weighted logarithmic-derivative poles. -/
noncomputable section
open Filter
open scoped Topology
namespace HardySupport.WeightedLogDerivativeRegularPart

theorem analyticAt_dslope {H : ℂ → ℂ} {z : ℂ} (hH : AnalyticAt ℂ H z) :
    AnalyticAt ℂ (dslope H z) z := by
  obtain ⟨p, hp⟩ := hH
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

theorem exists_regular_part_of_factorization {f g H : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g z) (hgn : g z ≠ 0) (hH : AnalyticAt ℂ H z)
    (hfg : f =ᶠ[𝓝 z] fun w => (w - z) ^ n * g w) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      (fun w => H w * (deriv f w / f w) - ((n : ℂ) * H z) / (w - z)) =ᶠ[𝓝[≠] z] G := by
  let G : ℂ → ℂ := fun w => (n : ℂ) * dslope H z w + H w * (deriv g w / g w)
  refine ⟨G, (analyticAt_const.mul (analyticAt_dslope hH)).add
    (hH.mul (hg.deriv.div hg hgn)), ?_⟩
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds,
    hfg.deriv.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hgn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hd hgw hgnw hwz
  have hpow : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwz)
  have hlog : logDeriv f w = logDeriv (fun y => (y - z) ^ n * g y) w := by
    simp only [logDeriv_apply, hw, hd]
  change H w * logDeriv f w - ((n : ℂ) * H z) / (w - z) = G w
  rw [hlog, logDeriv_mul w hpow hgnw (by fun_prop) hgw.differentiableAt,
    logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => y - z) w),
    HardySupport.LogDerivativePole.logDeriv_sub]
  dsimp [G]
  rw [dslope_of_ne H hwz]
  simp only [slope, smul_eq_mul, logDeriv_apply, vsub_eq_sub]
  field_simp
  <;> ring

theorem exists_regular_part {f H : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfinite : analyticOrderAt f z ≠ ⊤) (hH : AnalyticAt ℂ H z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      (fun w => H w * (deriv f w / f w) -
        (((analyticOrderAt f z).toNat : ℂ) * H z) / (w - z)) =ᶠ[𝓝[≠] z] G := by
  obtain ⟨g, hg, hgn, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  exact exists_regular_part_of_factorization (analyticOrderAt f z).toNat hg hgn hH
    (by simpa only [smul_eq_mul, analyticOrderNatAt] using hfg)

end HardySupport.WeightedLogDerivativeRegularPart
