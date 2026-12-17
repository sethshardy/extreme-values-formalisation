import HardySupport.BoundedAmplitudeTest

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.SecondDerivativeTestBounded -/
section


/-!
# Second-derivative estimate for bounded amplitudes
No derivative of the amplitude is assumed. The explicit constant is 14.
-/
noncomputable section
open MeasureTheory
namespace HardySupport.OscillatoryIntegral

theorem second_derivative_test_threshold_bounded
    {a b r M s : Real} (hab : a <= b) (hr : 0 < r)
    (hM : 0 <= M) (hs : 0 < s)
    (F F' F'' G : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hIntG : IntervalIntegrable G volume a b)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : QuotientMonotoneOnPieces F' G a b) :
    norm (∫ t in a..b, (G t : Complex) * wave F t) <=
      12 * M / s + 2 * M * s / r := by
  obtain ⟨u, v, hau, huv, hvb, hleft, hright, hlength⟩ :=
    CurvatureCut.exists_absolute_gap_partition hab hr hs F' F'' hF' hcurv
  have hub : u <= b := huv.trans hvb
  have hav : a <= v := hau.trans huv
  have subIcc {x y : Real} (hax : a <= x) (hyb : y <= b) :
      Set.Icc x y ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨hax.trans ht.1, ht.2.trans hyb⟩
  have hcF : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hiG : IntervalIntegrable (fun t => (G t : Complex)) volume a b :=
    @And.intro _ _ (Complex.ofRealCLM.integrable_comp hIntG.1)
      (Complex.ofRealCLM.integrable_comp hIntG.2)
  have hwhole : IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume a b :=
    hiG.mul_continuousOn (by simpa only [Set.uIcc_of_le hab] using continuousOn_wave hcF)
  have hInt {x y : Real} (hax : a <= x) (hxy : x <= y) (hyb : y <= b) :
      IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume x y := by
    apply hwhole.mono_set
    simpa only [Set.uIcc_of_le hxy, Set.uIcc_of_le hab] using subIcc hax hyb
  have hside {x y : Real} (hax : a <= x) (hxy : x <= y) (hyb : y <= b)
      (hgap : ∀ t ∈ Set.Icc x y, s <= |F' t|) :
      norm (∫ t in x..y, (G t : Complex) * wave F t) <= 6 * M / s := by
    have hne : ∀ t ∈ Set.Icc x y, F' t ≠ 0 := by
      intro t ht heq
      have := hgap t ht
      simp only [heq, abs_zero] at this
      linarith
    exact first_derivative_test_bounded hxy hM hs F F' G
      (fun t ht => hF t (subIcc hax hyb ht))
      (fun t ht => (hF' t (subIcc hax hyb ht)).continuousAt.continuousWithinAt)
      (fun t ht => hbound t (subIcc hax hyb ht)) hgap
      (hquot x y hax hxy hyb hne)
  have hL : norm (∫ t in a..u, (G t : Complex) * wave F t) <= 6 * M / s := by
    rcases hleft with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]
      positivity
    · exact hside le_rfl hau hub h
  have hR : norm (∫ t in v..b, (G t : Complex) * wave F t) <= 6 * M / s := by
    rcases hright with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]
      positivity
    · exact hside hav hvb le_rfl h
  have hC : norm (∫ t in u..v, (G t : Complex) * wave F t) <=
      M * (2 * s / r) := by
    have hn : ∀ t ∈ Set.uIoc u v, norm ((G t : Complex) * wave F t) <= M := by
      intro t ht
      have ht' : t ∈ Set.Ioc u v := by simpa [Set.uIoc_of_le huv] using ht
      simpa only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using hbound t ⟨hau.trans ht'.1.le, ht'.2.trans hvb⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hn
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlength hM)
  have hsplit : (∫ t in a..b, (G t : Complex) * wave F t) =
      ((∫ t in a..u, (G t : Complex) * wave F t) +
        (∫ t in u..v, (G t : Complex) * wave F t)) +
          (∫ t in v..b, (G t : Complex) * wave F t) := by
    calc
      _ = (∫ t in a..v, (G t : Complex) * wave F t) +
          (∫ t in v..b, (G t : Complex) * wave F t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hInt le_rfl hav hvb) (hInt hav hvb le_rfl)).symm
      _ = _ := by rw [← intervalIntegral.integral_add_adjacent_intervals
          (hInt le_rfl hau hub) (hInt hau huv hvb)]
  rw [hsplit]
  calc
    _ <= (norm (∫ t in a..u, (G t : Complex) * wave F t) +
          norm (∫ t in u..v, (G t : Complex) * wave F t)) +
            norm (∫ t in v..b, (G t : Complex) * wave F t) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ <= (6 * M / s + M * (2 * s / r)) + 6 * M / s :=
      add_le_add (add_le_add hL hC) hR
    _ = _ := by ring

theorem second_derivative_test_bounded
    {a b r M : Real} (hab : a <= b) (hr : 0 < r) (hM : 0 <= M)
    (F F' F'' G : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hIntG : IntervalIntegrable G volume a b)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : QuotientMonotoneOnPieces F' G a b) :
    IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume a b ∧
    norm (∫ t in a..b, (G t : Complex) * wave F t) <= 14 * M / Real.sqrt r := by
  have hcF : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hiG : IntervalIntegrable (fun t => (G t : Complex)) volume a b :=
    @And.intro _ _ (Complex.ofRealCLM.integrable_comp hIntG.1)
      (Complex.ofRealCLM.integrable_comp hIntG.2)
  refine @And.intro _ _
    (hiG.mul_continuousOn (by simpa only [Set.uIcc_of_le hab] using continuousOn_wave hcF)) ?_
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h := second_derivative_test_threshold_bounded hab hr hM hs
    F F' F'' G hF hF' hIntG hcurv hbound hquot
  have hid : Real.sqrt r / r = 1 / Real.sqrt r := by
    apply (div_eq_div_iff hr.ne' hs.ne').2
    simpa only [one_mul] using Real.mul_self_sqrt hr.le
  calc
    _ <= 12 * M / Real.sqrt r + 2 * M * Real.sqrt r / r := h
    _ = 12 * M / Real.sqrt r + 2 * M * (Real.sqrt r / r) := by ring
    _ = 14 * M / Real.sqrt r := by rw [hid]; ring


theorem second_derivative_test_bounded_global
    {a b r M : ℝ} (hab : a ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
    (F F' F'' G : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t ≤ -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hquot : MonotoneOn (fun t => G t / F' t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / F' t) (Set.Icc a b)) :
    IntervalIntegrable (fun t => (G t : ℂ) * wave F t) volume a b ∧
      ‖∫ t in a..b, (G t : ℂ) * wave F t‖ ≤ 14 * M / Real.sqrt r := by
  have hcF' : ContinuousOn F' (Set.Icc a b) :=
    fun t ht => (hF' t ht).continuousAt.continuousWithinAt
  have hzero := curvature_zero_subsingleton hr F' F'' hF' hcurv
  have hiG := intervalIntegrable_bounded_amplitude hab F' G hcF' hzero hquot
  exact second_derivative_test_bounded hab hr hM F F' F'' G hF hF' hiG
    hcurv hbound (quotientMonotoneOnPieces_of_monotone hquot)

end HardySupport.OscillatoryIntegral
end
end

/-! ## HardySupport.AmplitudeIntegrability -/
section


/-!
# Automatic integrability from a bounded amplitude and local quotient monotonicity

Local integrability away from the at most one critical point gives a.e.
measurability; the uniform amplitude bound then gives integrability everywhere.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HardySupport.OscillatoryIntegral

theorem intervalIntegrable_amplitude_on_pieces
    {a b r M : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (F' F'' G : ℝ → ℝ)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t ≤ -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hquot : QuotientMonotoneOnPieces F' G a b) :
    IntervalIntegrable G volume a b := by
  let s : Set ℝ := {t | t ∈ Set.Icc a b ∧ F' t ≠ 0}
  have hcF' : ContinuousOn F' (Set.Icc a b) :=
    fun t ht => (hF' t ht).continuousAt.continuousWithinAt
  have hlocal : LocallyIntegrableOn G s volume := by
    intro x hx
    obtain ⟨L, U, hxLU, hnh, hne⟩ := exists_Icc_mem_subset_of_mem_nhds
      ((hF' x hx.1).continuousAt.eventually_ne hx.2)
    let u := max a L
    let v := min b U
    have hux : u ≤ x := max_le hx.1.1 hxLU.1
    have hxv : x ≤ v := le_min hx.1.2 hxLU.2
    have huv : u ≤ v := hux.trans hxv
    have hsub : Set.Icc u v ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hne' : ∀ t ∈ Set.Icc u v, F' t ≠ 0 := by
      intro t ht
      exact hne ⟨(le_max_right a L).trans ht.1, ht.2.trans (min_le_right b U)⟩
    have hq := hquot u v (le_max_left _ _) huv (min_le_left _ _) hne'
    have hH : IntegrableOn (fun t => G t / F' t) (Set.Icc u v) volume := by
      rcases hq with hm | hm
      · exact hm.integrableOn_isCompact isCompact_Icc
      · exact hm.integrableOn_isCompact isCompact_Icc
    have hG : IntegrableOn G (Set.Icc u v) volume := by
      apply (hH.mul_continuousOn (hcF'.mono hsub) isCompact_Icc).congr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact div_mul_cancel₀ _ (hne' t ht)
    refine ⟨Set.Icc L U ∩ s, inter_mem (nhdsWithin_le_nhds hnh) self_mem_nhdsWithin,
      hG.mono_set ?_⟩
    intro t ht
    exact ⟨max_le ht.2.1.1 ht.1.1, le_min ht.2.1.2 ht.1.2⟩
  have hzero := curvature_zero_subsingleton hr F' F'' hF' hcurv
  have hsets : s =ᵐ[volume] Set.Icc a b := by
    filter_upwards [hzero.countable.ae_notMem volume] with t ht
    apply propext
    constructor
    · exact fun hh => hh.1
    · exact fun hh => ⟨hh, fun he => ht ⟨hh, he⟩⟩
  have hm : AEStronglyMeasurable G (volume.restrict (Set.Icc a b)) := by
    rw [← Measure.restrict_congr_set hsets]
    exact hlocal.aestronglyMeasurable
  have hi : IntegrableOn G (Set.Icc a b) volume := by
    apply (integrable_const M).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ht
  apply intervalIntegrable_iff.2
  rw [Set.uIoc_of_le hab]
  exact hi.mono_set Set.Ioc_subset_Icc_self

end HardySupport.OscillatoryIntegral
end
end
