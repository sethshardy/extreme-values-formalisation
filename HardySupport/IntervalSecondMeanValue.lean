import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.CurvatureCut -/
section




/-!
# A three-interval decomposition for a phase with positive curvature

Revision 10. UNCOMPILED SOURCE. The cut points are CONSTRUCTED by the
intermediate value theorem; their existence is not a research hypothesis.
No monotonicity or continuity of the second derivative is needed here.
-/

noncomputable section
namespace HardySupport.CurvatureCut

/-- A lower derivative bound gives an inverse-Lipschitz growth estimate. -/
theorem growth_of_hasDerivAt_lower_bound
    {a b r : Real} (f df : Real -> Real)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hlower : ∀ t ∈ Set.Icc a b, r <= df t)
    {x y : Real} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hxy : x <= y) :
    r * (y - x) <= f y - f x := by
  rcases eq_or_lt_of_le hxy with h | h
  · subst y
    simp
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := by
      intro t ht
      exact ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have hc : ContinuousOn f (Set.Icc x y) :=
      fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope f df h hc
      (fun t ht => hd t (hsub ⟨ht.1.le, ht.2.le⟩))
    have hbnd := hlower z (hsub ⟨hz.1.le, hz.2.le⟩)
    rw [heq] at hbnd
    exact (le_div_iff₀ (sub_pos.mpr h)).mp hbnd

/-- Continuous increasing f with growth at least r admits cuts u <= v.
Outside the middle interval, |f| >= s. Its length is at most 2s/r.
The two outside intervals may be degenerate; no sign condition is imposed
on a one-point piece, whose integral is zero. -/
theorem exists_three_piece_partition
    {a b r s : Real} (hab : a <= b) (hr : 0 < r) (hs : 0 < s)
    (f : Real -> Real) (hc : ContinuousOn f (Set.Icc a b))
    (hgrowth : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      x <= y -> r * (y - x) <= f y - f x) :
    ∃ u v : Real, a <= u ∧ u <= v ∧ v <= b ∧
      (u = a ∨ ∀ t ∈ Set.Icc a u, f t <= -s) ∧
      (v = b ∨ ∀ t ∈ Set.Icc v b, s <= f t) ∧
      v - u <= 2 * s / r := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hm : MonotoneOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    have h := hgrowth x hx y hy hxy
    have hz := mul_nonneg hr.le (sub_nonneg.mpr hxy)
    linarith
  by_cases hright : s <= f a
  · refine ⟨a, a, le_rfl, le_rfl, hab, Or.inl rfl, Or.inr ?_, ?_⟩
    · intro t ht
      exact hright.trans (hm ha ht ht.1)
    · simp only [sub_self]
      positivity
  by_cases hleft : f b <= -s
  · refine ⟨b, b, hab, le_rfl, le_rfl, Or.inr ?_, Or.inl rfl, ?_⟩
    · intro t ht
      exact (hm ht hb ht.2).trans hleft
    · simp only [sub_self]
      positivity
  have hfa : f a < s := lt_of_not_ge hright
  have hfb : -s < f b := lt_of_not_ge hleft
  have hu_exists : ∃ u ∈ Set.Icc a b,
      -s <= f u ∧ f u < s ∧ (u = a ∨ f u = -s) := by
    by_cases h : -s <= f a
    · exact ⟨a, ha, h, hfa, Or.inl rfl⟩
    · obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hab hc
        (show -s ∈ Set.Icc (f a) (f b) from
          ⟨(le_of_lt (lt_of_not_ge h)), hfb.le⟩)
      refine ⟨u, hu, ?_, ?_, Or.inr heq⟩ <;> rw [heq] <;> linarith
  have hv_exists : ∃ v ∈ Set.Icc a b,
      f v <= s ∧ -s < f v ∧ (v = b ∨ f v = s) := by
    by_cases h : f b <= s
    · exact ⟨b, hb, h, hfb, Or.inl rfl⟩
    · obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hab hc
        (show s ∈ Set.Icc (f a) (f b) from
          ⟨hfa.le, (le_of_lt (lt_of_not_ge h))⟩)
      refine ⟨v, hv, ?_, ?_, Or.inr heq⟩ <;> rw [heq] <;> linarith
  obtain ⟨u, hu, hul, huu, huc⟩ := hu_exists
  obtain ⟨v, hv, hvu, hvl, hvc⟩ := hv_exists
  have huv : u <= v := by
    rcases huc with h | h
    · simpa [h] using hv.1
    · rcases hvc with h' | h'
      · simpa [h'] using hu.2
      · by_contra hnot
        have hmono := hm hv hu (le_of_lt (lt_of_not_ge hnot))
        rw [h, h'] at hmono
        linarith
  refine ⟨u, v, hu.1, huv, hv.2, ?_, ?_, ?_⟩
  · rcases huc with h | h
    · exact Or.inl h
    · right
      intro t ht
      have hm' := hm (show t ∈ Set.Icc a b from
        ⟨ht.1, ht.2.trans hu.2⟩) hu ht.2
      simpa [h] using hm'
  · rcases hvc with h | h
    · exact Or.inl h
    · right
      intro t ht
      have hm' := hm hv (show t ∈ Set.Icc a b from
        ⟨hv.1.trans ht.1, ht.2⟩) ht.1
      simpa [h] using hm'
  · apply (le_div_iff₀ hr).2
    have h := hgrowth u hu v hv huv
    nlinarith


/-- The same constructed partition for either curvature sign, now with
absolute-value gaps. This avoids conjugating integrals in later applications. -/
theorem exists_absolute_gap_partition
    {a b r s : Real} (hab : a <= b) (hr : 0 < r) (hs : 0 < s)
    (f df : Real -> Real)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= df t) ∨
      (∀ t ∈ Set.Icc a b, df t <= -r)) :
    ∃ u v : Real, a <= u ∧ u <= v ∧ v <= b ∧
      (u = a ∨ ∀ t ∈ Set.Icc a u, s <= |f t|) ∧
      (v = b ∨ ∀ t ∈ Set.Icc v b, s <= |f t|) ∧
      v - u <= 2 * s / r := by
  have build (g dg : Real -> Real)
      (hdg : ∀ t ∈ Set.Icc a b, HasDerivAt g (dg t) t)
      (hlo : ∀ t ∈ Set.Icc a b, r <= dg t)
      (heq : ∀ t, |g t| = |f t|) :
      ∃ u v : Real, a <= u ∧ u <= v ∧ v <= b ∧
        (u = a ∨ ∀ t ∈ Set.Icc a u, s <= |f t|) ∧
        (v = b ∨ ∀ t ∈ Set.Icc v b, s <= |f t|) ∧
        v - u <= 2 * s / r := by
    have hc : ContinuousOn g (Set.Icc a b) :=
      fun t ht => (hdg t ht).continuousAt.continuousWithinAt
    have hgrowth : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        x <= y -> r * (y - x) <= g y - g x := by
      intro x hx y hy hxy
      exact growth_of_hasDerivAt_lower_bound g dg hdg hlo hx hy hxy
    obtain ⟨u, v, hau, huv, hvb, hleft, hright, hlength⟩ :=
      exists_three_piece_partition hab hr hs g hc hgrowth
    refine ⟨u, v, hau, huv, hvb, ?_, ?_, hlength⟩
    · rcases hleft with h | h
      · exact Or.inl h
      · right
        intro t ht
        rw [← heq t]
        have h' := h t ht
        have := neg_le_abs (g t)
        linarith
    · rcases hright with h | h
      · exact Or.inl h
      · right
        intro t ht
        rw [← heq t]
        exact (h t ht).trans (le_abs_self (g t))
  rcases hcurv with h | h
  · exact build f df hd h (fun _ => rfl)
  · apply build (fun t => -f t) (fun t => -df t)
    · intro t ht
      exact (hd t ht).neg
    · intro t ht
      have := h t ht
      linarith
    · intro t
      exact abs_neg (f t)

end HardySupport.CurvatureCut
end
end

/-! ## HardySupport.IntervalSecondMeanValue -/
section
/-
Copyright (c) 2025 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in third_party/mathlib-LICENSE.
Authors: Louis (Yiyang) Liu, Joris Roos

Port of the second mean value section of Mathlib's interval-integral MeanValue.lean
from upstream master, retrieved 2026-10-30. Adapted to the pinned Mathlib v4.24.0.
Upstream: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/MeanValue.lean
-/






noncomputable section
open Set MeasureTheory intervalIntegral
open scoped Interval
namespace HardySupport.SecondMeanValue
variable {a b : ℝ} {f g : ℝ → ℝ}

/-- **Second mean value theorem for interval integrals** with a nonnegative antitone weight. -/
theorem exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (hab : a ≤ b) (hf : 0 ≤ f b) (hf_mon : AntitoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b, ∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x := by
  -- The first step is to write `f x` as layercake integral and use Fubini.
  have hsub : Ι a b ⊆ Icc a b := uIcc_of_le hab ▸ uIoc_subset_uIcc
  have hf_nonneg x (hx : x ∈ Icc a b) : 0 ≤ f x := hf.trans (hf_mon.mapsTo_Icc hx).1
  let H := fun r ↦ ∫ x in a..b, ({x | r ≤ f x}.indicator g) x
  -- The region under the graph of `f` is null measurable because `f` is antitone
  have hmeas : NullMeasurableSet {p : ℝ × ℝ | p.2 ≤ f p.1}
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc 0 (f a)))) :=
    nullMeasurableSet_le measurable_snd.aemeasurable
      (aemeasurable_restrict_of_antitoneOn measurableSet_uIoc (hf_mon.mono hsub)).comp_fst
  have : IsFiniteMeasure (volume.restrict (uIoc 0 (f a))) := Real.isFiniteMeasure_restrict_Ioc _ _
  have h_int : Integrable ({p : ℝ × ℝ | p.2 ≤ f p.1}.indicator fun p ↦ g p.1)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc 0 (f a)))) :=
    ((hg.def'.comp_fst _).indicator (measurableSet_toMeasurable _ _)).congr
      (indicator_ae_eq_of_ae_eq_set hmeas.toMeasurable_ae_eq)
  -- Layer cake representation of `f x * g x`, valid for every `x` in the interval
  have hlayer (x : ℝ) (hx : x ∈ Ι a b) :
      f x * g x = ∫ r in 0..f a, ({y | r ≤ f y}.indicator g) x := by
    have hfx : f x ∈ Icc 0 (f a) :=
      ⟨hf_nonneg x (hsub hx), (hf_mon.mapsTo_Icc (hsub hx)).2⟩
    simpa [Set.indicator_apply] using
      (intervalIntegral.integral_indicator (μ := volume) (f := fun _ ↦ g x) hfx).symm
  have hfub : ∫ x in a..b, f x * g x = ∫ r in 0..f a, H r := by
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_forall_mem measurableSet_uIoc hlayer)]
    have hfa0 := hf_nonneg a ⟨le_rfl, hab⟩
    simpa only [H, integral_of_le hab, integral_of_le hfa0,
      Set.uIoc_of_le hab, Set.uIoc_of_le hfa0] using
        integral_integral_swap (f := fun x r => ({y | r ≤ f y}.indicator g) x) h_int
  -- The case `f a = 0` is trivial because then `f` is zero on the whole interval
  rcases (hf_nonneg a ⟨le_rfl, hab⟩).eq_or_lt with hfa | hfa
  · exact ⟨a, ⟨le_rfl, hab⟩, by simpa [hfa.symm] using hfub⟩
  -- We will use the intermediate value theorem on the following function
  let G := fun x ↦ ∫ t in a..x, g t
  have hGcont := uIcc_of_le hab ▸ continuousOn_primitive_interval' hg left_mem_uIcc
  obtain ⟨ξmin, hξmin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hGcont
  obtain ⟨ξmax, hξmax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hGcont
  have hH_int : IntervalIntegrable H volume 0 (f a) := by
    rw [intervalIntegrable_iff, IntegrableOn]
    simp_rw [H, intervalIntegral_eq_integral_uIoc]
    exact (h_int.swap.integral_prod_left).const_mul _
  -- Since `f` is nonincreasing, the superlevel sets are intervals and `H r` is in the range of `G`.
  have hH_bounds r (hr : r ∈ Icc 0 (f a)) : G ξmin ≤ H r ∧ H r ≤ G ξmax := by
    let S := {x | x ∈ Icc a b ∧ r ≤ f x}
    have hS := isLUB_csSup (s := S) ⟨a, ⟨⟨le_rfl, hab⟩, hr.2⟩⟩ ⟨b, fun _ h ↦ h.1.2⟩
    have hc : sSup S ∈ Icc a b :=
      ⟨hS.1 ⟨⟨le_rfl, hab⟩, hr.2⟩, hS.2 fun _ h ↦ h.1.2⟩
    -- We use a.e. here because `f` may have a jump discontinuity at the interval endpoint `sSup S`
    have hc_eq : ∀ᵐ x ∂volume.restrict (Ι a b), (r ≤ f x ↔ x ≤ sSup S) := by
      have hne : ∀ᵐ x ∂volume.restrict (Ι a b), x ≠ sSup S := by
        simpa only [Set.mem_singleton_iff] using
          (Set.countable_singleton (sSup S)).ae_notMem (volume.restrict (Ι a b))
      filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with x hxne hxI
      have hxIcc := hsub hxI
      constructor <;> intro hx
      · exact hS.1 ⟨hxIcc, hx⟩
      · obtain ⟨y, hy, hxy⟩ := (lt_isLUB_iff hS).1 (lt_of_le_of_ne hx hxne)
        exact hy.2.trans (hf_mon hxIcc hy.1 hxy.le)
    simpa only [show H r = G (sSup S) from
      (intervalIntegral.integral_congr_ae_restrict <|
        indicator_ae_eq_of_ae_eq_set (hc_eq.mono fun _ ↦ propext)).trans
        (intervalIntegral.integral_indicator hc)] using ⟨hmin hc, hmax hc⟩
  -- Finally, integrate over `r`, divide by `f a` and apply the intermediate value theorem
  have hy_mem : (∫ x in a..b, f x * g x) / f a ∈ Icc (G ξmin) (G ξmax) := by
    rw [mem_Icc, le_div_iff₀ hfa, div_le_iff₀ hfa, hfub]
    constructor
    · simpa [mul_comm] using intervalIntegral.integral_mono_on hfa.le
        intervalIntegrable_const hH_int fun r hr ↦ (hH_bounds r hr).1
    · simpa [mul_comm] using intervalIntegral.integral_mono_on hfa.le hH_int
        intervalIntegrable_const fun r hr ↦ (hH_bounds r hr).2
  obtain ⟨ξ, hξ, hGξ⟩ := (isPreconnected_Icc.intermediate_value hξmin hξmax hGcont) hy_mem
  exact ⟨ξ, hξ, by grind⟩

/-- **Second mean value theorem for interval integrals** with a nonnegative monotone weight. -/
theorem exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    (hab : a ≤ b) (hf : 0 ≤ f a) (hf_mon : MonotoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b, ∫ x in a..b, f x * g x = f b * ∫ x in ξ..b, g x := by
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun x ↦ f (-x)) (by simpa) (by simpa)
    (by intro x hx y hy hxy; apply hf_mon <;> grind)
    <| (IntervalIntegrable.iff_comp_neg).mp hg.symm
  refine ⟨-ξ, by grind, ?_⟩
  simpa using (intervalIntegral.integral_comp_neg (fun x ↦ f (-x) * g (-x))).trans hξ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : ℝ → E}

/-- An inequality version of the second mean value theorem for interval integrals
for vector-valued functions with a nonnegative antitone weight. -/
theorem exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
    (hab : a ≤ b) (hf : 0 ≤ f b) (hf_mon : AntitoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b, ‖∫ x in a..b, f x • g x‖ ≤ f a * ‖∫ x in a..ξ, g x‖ := by
  have hfa := hf.trans (hf_mon.mapsTo_Icc ⟨le_rfl, hab⟩).1
  -- If `E` is not complete, every Bochner integral below vanishes and the claim is trivial
  by_cases hE : CompleteSpace E
  swap
  · exact ⟨a, ⟨le_rfl, hab⟩, by simp [intervalIntegral, MeasureTheory.integral, hE]⟩
  -- Reduce to the scalar-valued theorem by applying a linear functional witnessing the norm
  obtain ⟨L, hL_norm, hLI⟩ := exists_dual_vector'' ℝ (∫ x in a..b, f x • g x)
  obtain ⟨ξ, hξ, hξ_eq⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hab hf hf_mon
      (g := fun x ↦ L (g x)) (intervalIntegrable_iff.2 <| L.integrable_comp hg.def')
  refine ⟨ξ, hξ, ?_⟩
  have hfg_interval : IntervalIntegrable (fun x ↦ f x • g x) volume a b :=
    intervalIntegrable_iff.2 <| hg.def'.smul_of_top_right <|
      (hf_mon.memLp_isCompact isCompact_Icc).mono_measure <|
        Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)
  have hg_aξ := hg.mono_set <| uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab])
  calc
    ‖∫ x in a..b, f x • g x‖ = L (∫ x in a..b, f x • g x) := hLI.symm
    _ = ∫ x in a..b, f x * L (g x) := by rw [← L.intervalIntegral_comp_comm hfg_interval]; simp
    _ = f a * ∫ x in a..ξ, L (g x) := hξ_eq
    _ = f a * L (∫ x in a..ξ, g x) := by rw [L.intervalIntegral_comp_comm hg_aξ]
    _ ≤ f a * ‖∫ x in a..ξ, g x‖ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans <| by simpa using
        (L.le_of_opNorm_le hL_norm (∫ x in a..ξ, g x))) hfa

/-- An inequality version of the second mean value theorem for interval integrals
for vector-valued functions with a nonnegative monotone weight.
Monotone variant of `exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn`. -/
theorem exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
    (hab : a ≤ b) (hf : 0 ≤ f a) (hf_mon : MonotoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b, ‖∫ x in a..b, f x • g x‖ ≤ f b * ‖∫ x in ξ..b, g x‖ := by
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun x ↦ f (-x)) (g := fun x ↦ g (-x)) (by simpa) (by simpa)
    (by intro x hx y hy hxy; apply hf_mon <;> grind)
    <| (IntervalIntegrable.iff_comp_neg).mp hg.symm
  rw [← intervalIntegral.integral_comp_neg] at hξ
  exact ⟨-ξ, by grind, by simpa using hξ⟩

end HardySupport.SecondMeanValue
end
end
