import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.DividedSlopeBounds -/
section


/-! Uniform real divided-slope bounds, including the removable base point. -/
noncomputable section
namespace HardySupport.DividedSlopeBounds
open Set Filter Topology

theorem analyticAt_dslope {f : ℝ → ℝ} {a u : ℝ}
    (ha : AnalyticAt ℝ f a) (hu : AnalyticAt ℝ f u) : AnalyticAt ℝ (dslope f a) u := by
  by_cases he : u = a
  · subst u
    obtain ⟨p, hp⟩ := ha
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hh : AnalyticAt ℝ (fun x => (f x - f a) / (x - a)) u :=
      (hu.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr he)
    apply hh.congr
    filter_upwards [eventually_ne_nhds he] with x hx
    simp [dslope_of_ne f hx, slope_def_field, div_eq_mul_inv]

theorem deriv_dslope_base {f : ℝ → ℝ} {a : ℝ} (ha : AnalyticAt ℝ f a) :
    deriv (deriv f) a = 2 * deriv (dslope f a) a := by
  have hq := analyticAt_dslope ha ha
  have hEq : deriv f =ᶠ[𝓝 a] (fun x => dslope f a x + (x - a) * deriv (dslope f a) x) := by
    filter_upwards [ha.eventually_analyticAt, hq.eventually_analyticAt] with x hx hqx
    have hd := (((hasDerivAt_id x).sub_const a).mul hqx.differentiableAt.hasDerivAt).add_const (f a)
    have he : (fun x => (x - a) * dslope f a x + f a) = f := by
      funext y
      simpa only [smul_eq_mul, sub_add_cancel] using congrArg (fun z => z + f a) (sub_smul_dslope f a y)
    simp only [Pi.mul_apply, id_eq] at hd
    rw [he] at hd
    simpa using hd.deriv
  have hd := hq.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id a).sub_const a).mul hq.deriv.differentiableAt.hasDerivAt)
  have hh := hd.congr_of_eventuallyEq hEq
  simpa only [id_eq, sub_self, zero_mul, one_mul, add_zero, two_mul] using hh.deriv

theorem value_bound {f : ℝ → ℝ} {a u M : ℝ}
    (hf : ∀ x ∈ uIcc a u, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ uIcc a u, ‖deriv f x‖ ≤ M) : ‖dslope f a u‖ ≤ M := by
  by_cases he : u = a
  · subst u
    simpa using hb a (left_mem_uIcc)
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf x hx).hasDerivAt.hasDerivWithinAt) hb (convex_uIcc a u)
      (left_mem_uIcc : a ∈ uIcc a u) (right_mem_uIcc : u ∈ uIcc a u)
    rw [dslope_of_ne f he, slope_def_field, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mpr h

theorem endpoint_remainder_bound {f : ℝ → ℝ} {a u M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ uIcc a u, DifferentiableAt ℝ f x)
    (hdf : ∀ x ∈ uIcc a u, DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ∈ uIcc a u, ‖deriv (deriv f) x‖ ≤ M) :
    ‖f u - f a - (u - a) * deriv f u‖ ≤ M * (u - a) ^ 2 := by
  have hv : ∀ x ∈ uIcc a u, ‖deriv f x - deriv f u‖ ≤ M * ‖u - a‖ := by
    intro x hx
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hdf y hy).hasDerivAt.hasDerivWithinAt) hb (convex_uIcc a u)
      (right_mem_uIcc : u ∈ uIcc a u) hx
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs, abs_sub_comm] using abs_sub_right_of_mem_uIcc hx) hM)
  have hd : ∀ x ∈ uIcc a u, HasDerivWithinAt
      (fun y => f y - f a - (y - a) * deriv f u)
      (deriv f x - deriv f u) (uIcc a u) x := by
    intro x hx
    convert (((hf x hx).hasDerivAt.sub_const (f a)).sub
      (((hasDerivAt_id x).sub_const a).mul_const (deriv f u))).hasDerivWithinAt using 1 <;> simp
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hv (convex_uIcc a u)
    (left_mem_uIcc : a ∈ uIcc a u) (right_mem_uIcc : u ∈ uIcc a u)
  simpa only [sub_self, zero_mul, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using hh

theorem deriv_formula {f : ℝ → ℝ} {a u : ℝ} (he : u ≠ a) (hu : DifferentiableAt ℝ f u) :
    deriv (dslope f a) u = ((u - a) * deriv f u - (f u - f a)) / (u - a) ^ 2 := by
  have hd := (hu.hasDerivAt.sub_const (f a)).div ((hasDerivAt_id u).sub_const a)
    (sub_ne_zero.mpr he)
  have hEq : dslope f a =ᶠ[𝓝 u] (fun x => (f x - f a) / (x - a)) := by
    filter_upwards [eventually_ne_nhds he] with x hx
    simp [dslope_of_ne f hx, slope_def_field, div_eq_mul_inv]
  have hh := hd.congr_of_eventuallyEq hEq
  convert hh.deriv using 1 <;> simp <;> ring

theorem derivative_bound {f : ℝ → ℝ} {a u M : ℝ} (hM : 0 ≤ M)
    (ha : AnalyticAt ℝ f a) (hf : ∀ x ∈ uIcc a u, AnalyticAt ℝ f x)
    (hb : ∀ x ∈ uIcc a u, ‖deriv (deriv f) x‖ ≤ M) :
    ‖deriv (dslope f a) u‖ ≤ M := by
  by_cases he : u = a
  · subst u
    have hh := hb a left_mem_uIcc
    rw [deriv_dslope_base ha, norm_mul] at hh
    norm_num at hh
    change |deriv (dslope f a) a| ≤ M
    linarith [abs_nonneg (deriv (dslope f a) a)]
  · rw [deriv_formula he (hf u right_mem_uIcc).differentiableAt, norm_div,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
    apply (div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr he))).mpr
    have hh := endpoint_remainder_bound hM
      (fun x hx => (hf x hx).differentiableAt)
      (fun x hx => (hf x hx).deriv.differentiableAt) hb
    have hn : ‖(u - a) * deriv f u - (f u - f a)‖ = ‖f u - f a - (u - a) * deriv f u‖ := norm_sub_rev _ _
    simpa only [Real.norm_eq_abs] using hn.trans_le hh

end HardySupport.DividedSlopeBounds
end
end

/-! ## HardySupport.FiniteSingularityPatch -/
section


/-! Patching finitely many removable singularities by their punctured limits. -/
noncomputable section
open Filter
open scoped Topology
namespace HardySupport.FiniteSingularityPatch

def patch (f : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) : ℂ :=
  if z ∈ s then limUnder (𝓝[≠] z) f else f z

theorem patch_eq {f : ℂ → ℂ} {s : Finset ℂ} {z : ℂ} (hz : z ∉ s) :
    patch f s z = f z := by simp only [patch, if_neg hz]

theorem patch_eventuallyEq_off (f : ℂ → ℂ) {s : Finset ℂ} {z : ℂ} (hz : z ∉ s) :
    patch f s =ᶠ[𝓝 z] f := by
  have hn : ∀ᶠ w in 𝓝 z, w ∉ s :=
    (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
  exact hn.mono (fun _ hw => patch_eq hw)

theorem patch_eventuallyEq_update (f : ℂ → ℂ) {s : Finset ℂ} {z : ℂ} (hz : z ∈ s) :
    patch f s =ᶠ[𝓝 z] Function.update f z (limUnder (𝓝[≠] z) f) := by
  have hn : ∀ᶠ w in 𝓝 z, w ∉ s.erase z :=
    ((s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [hn] with w hw
  by_cases he : w = z
  · subst w
    simp [patch, hz]
  · have hws : w ∉ s := by intro hh; exact hw (Finset.mem_erase.mpr ⟨he, hh⟩)
    simp [patch, hws, Function.update_of_ne he]

theorem continuousAt_patch_of_limit {f : ℂ → ℂ} {s : Finset ℂ} {z : ℂ} {v : ℂ}
    (hz : z ∈ s) (hlim : Tendsto f (𝓝[≠] z) (𝓝 v)) : ContinuousAt (patch f s) z := by
  have he := hlim.limUnder_eq
  have hc : ContinuousAt (Function.update f z (limUnder (𝓝[≠] z) f)) z :=
    continuousAt_update_same.mpr (by simpa only [he] using hlim)
  exact hc.congr (patch_eventuallyEq_update f hz).symm

theorem continuousAt_patch_of_regular_part {f g : ℂ → ℂ} {s : Finset ℂ} {z : ℂ}
    (hz : z ∈ s) (hg : ContinuousAt g z) (hfg : f =ᶠ[𝓝[≠] z] g) :
    ContinuousAt (patch f s) z :=
  continuousAt_patch_of_limit hz ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg.symm)

end HardySupport.FiniteSingularityPatch
end
end
