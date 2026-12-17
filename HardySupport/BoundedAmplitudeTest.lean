import HardySupport.NonstationaryPhase
import HardySupport.SecondDerivativeTest
import HardySupport.IntervalSecondMeanValue

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.SecondDerivativeTestDifferentiable -/
section



/-!
# Second-derivative test without continuity of the derivatives

F is twice differentiable and G is differentiable; F'' and G' need not be
continuous. The bounded but nondifferentiable amplitude case remains separate.
-/
noncomputable section
open MeasureTheory
namespace HardySupport.OscillatoryIntegral

theorem second_derivative_test_threshold_differentiable
    {a b r M s : Real} (hab : a <= b) (hr : 0 < r)
    (hM : 0 <= M) (hs : 0 < s)
    (F F' F'' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : QuotientMonotoneOnPieces F' G a b) :
    norm (∫ t in a..b, (G t : Complex) * wave F t) <=
      8 * M / s + 2 * M * s / r := by
  obtain ⟨u, v, hau, huv, hvb, hleft, hright, hlength⟩ :=
    CurvatureCut.exists_absolute_gap_partition hab hr hs F' F'' hF' hcurv
  have hub : u <= b := huv.trans hvb
  have hav : a <= v := hau.trans huv
  have subIcc {x y : Real} (hax : a <= x) (hyb : y <= b) :
      Set.Icc x y ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨hax.trans ht.1, ht.2.trans hyb⟩
  have hInt {x y : Real} (hax : a <= x) (hxy : x <= y) (hyb : y <= b) :
      IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume x y :=
    intervalIntegrable_weighted_wave hxy F F' G G'
      (fun t ht => hF t (subIcc hax hyb ht))
      (fun t ht => hG t (subIcc hax hyb ht))
  have hside {x y : Real} (hax : a <= x) (hxy : x <= y) (hyb : y <= b)
      (hgap : ∀ t ∈ Set.Icc x y, s <= |F' t|) :
      norm (∫ t in x..y, (G t : Complex) * wave F t) <= 4 * M / s := by
    have hne : ∀ t ∈ Set.Icc x y, F' t ≠ 0 := by
      intro t ht heq
      have := hgap t ht
      simp only [heq, abs_zero] at this
      linarith
    exact first_derivative_test_differentiable hxy hM hs F F' F'' G G'
      (fun t ht => hF t (subIcc hax hyb ht))
      (fun t ht => hF' t (subIcc hax hyb ht))
      (fun t ht => hG t (subIcc hax hyb ht))
      (fun t ht => hbound t (subIcc hax hyb ht)) hgap
      (hquot x y hax hxy hyb hne)
  have hL : norm (∫ t in a..u, (G t : Complex) * wave F t) <= 4 * M / s := by
    rcases hleft with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]
      positivity
    · exact hside le_rfl hau hub h
  have hR : norm (∫ t in v..b, (G t : Complex) * wave F t) <= 4 * M / s := by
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
    _ <= (4 * M / s + M * (2 * s / r)) + 4 * M / s :=
      add_le_add (add_le_add hL hC) hR
    _ = _ := by ring

theorem second_derivative_test_differentiable
    {a b r M : Real} (hab : a <= b) (hr : 0 < r) (hM : 0 <= M)
    (F F' F'' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : QuotientMonotoneOnPieces F' G a b) :
    IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume a b ∧
    norm (∫ t in a..b, (G t : Complex) * wave F t) <= 10 * M / Real.sqrt r := by
  refine ⟨intervalIntegrable_weighted_wave hab F F' G G' hF hG, ?_⟩
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h := second_derivative_test_threshold_differentiable hab hr hM hs
    F F' F'' G G' hF hF' hG hcurv hbound hquot
  have hid : Real.sqrt r / r = 1 / Real.sqrt r := by
    apply (div_eq_div_iff hr.ne' hs.ne').2
    simpa only [one_mul] using Real.mul_self_sqrt hr.le
  calc
    _ <= 8 * M / Real.sqrt r + 2 * M * Real.sqrt r / r := h
    _ = 8 * M / Real.sqrt r + 2 * M * (Real.sqrt r / r) := by ring
    _ = 10 * M / Real.sqrt r := by rw [hid]; ring


theorem second_derivative_test_unweighted_differentiable
    {a b r : Real} (hab : a <= b) (hr : 0 < r)
    (F F' F'' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r)) :
    IntervalIntegrable (wave F) volume a b ∧
      norm (∫ t in a..b, wave F t) <= 10 / Real.sqrt r := by
  have h := second_derivative_test_differentiable hab hr (by norm_num : (0 : Real) <= 1)
    F F' F'' (fun _ => 1) (fun _ => 0) hF hF'
    (fun t _ => hasDerivAt_const t 1) hcurv
    (fun _ _ => by norm_num)
    (quotientMonotoneOnPieces_one hr F' F'' hF' hcurv)
  simpa only [Complex.ofReal_one, one_mul, mul_one] using h


end HardySupport.OscillatoryIntegral
end
end

/-! ## HardySupport.BoundedAmplitudeTest -/
section



/-!
# First-derivative estimates for a bounded, possibly discontinuous amplitude

The second mean value theorem replaces differentiation of the amplitude.
These are auxiliary literature estimates; no research result is assumed.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HardySupport.OscillatoryIntegral

theorem intervalIntegrable_monotone_mul
    {a b : ℝ} (hab : a ≤ b) (H : ℝ → ℝ) (f : ℝ → ℂ)
    (hmono : MonotoneOn H (Set.Icc a b) ∨ AntitoneOn H (Set.Icc a b))
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (H t : ℂ) * f t) volume a b := by
  have htop : MemLp H ∞ (volume.restrict (Set.Icc a b)) := by
    rcases hmono with hm | hm
    · exact hm.memLp_isCompact isCompact_Icc
    · exact hm.memLp_isCompact isCompact_Icc
  have hsub : volume.restrict (Set.uIoc a b) ≤ volume.restrict (Set.Icc a b) :=
    Measure.restrict_mono_set volume (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)
  have hi := hf.def'.smul_of_top_right (htop.mono_measure hsub)
  exact intervalIntegrable_iff.2 (by simpa only [Pi.smul_apply, Complex.real_smul] using hi)

/-- A monotone weight of absolute value at most K costs at most 3 K times
the uniform bound on all partial integrals. No derivative of H is used. -/
theorem norm_integral_monotone_mul_le
    {a b K B : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (H : ℝ → ℝ) (f : ℝ → ℂ)
    (hmono : MonotoneOn H (Set.Icc a b) ∨ AntitoneOn H (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, |H t| ≤ K)
    (hf : IntervalIntegrable f volume a b)
    (hpartial : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
      ‖∫ t in u..v, f t‖ ≤ B) :
    ‖∫ t in a..b, (H t : ℂ) * f t‖ ≤ 3 * K * B := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  let J : ℝ → ℝ := fun t => H t + K
  have hJ : MonotoneOn J (Set.Icc a b) ∨ AntitoneOn J (Set.Icc a b) := by
    rcases hmono with hm | hm
    · exact Or.inl (fun x hx y hy hxy => add_le_add_right (hm hx hy hxy) K)
    · exact Or.inr (fun x hx y hy hxy => add_le_add_right (hm hx hy hxy) K)
  have hJbound : ∀ t ∈ Set.Icc a b, 0 ≤ J t ∧ J t ≤ 2 * K := by
    intro t ht
    have := abs_le.mp (hbound t ht)
    dsimp [J]
    constructor <;> linarith
  have hJint := intervalIntegrable_monotone_mul hab J f hJ hf
  have hJnorm : ‖∫ t in a..b, (J t : ℂ) * f t‖ ≤ 2 * K * B := by
    rcases hJ with hm | hm
    · obtain ⟨c, hc, hh⟩ :=
        SecondMeanValue.exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
          hab (hJbound a ha).1 hm hf
      have he : ‖∫ t in a..b, (J t : ℂ) * f t‖ ≤ J b * ‖∫ t in c..b, f t‖ := by
        simpa only [Complex.real_smul] using hh
      exact he.trans (mul_le_mul (hJbound b hb).2 (hpartial c hc b hb hc.2)
        (norm_nonneg _) (by positivity))
    · obtain ⟨c, hc, hh⟩ :=
        SecondMeanValue.exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
          hab (hJbound b hb).1 hm hf
      have he : ‖∫ t in a..b, (J t : ℂ) * f t‖ ≤ J a * ‖∫ t in a..c, f t‖ := by
        simpa only [Complex.real_smul] using hh
      exact he.trans (mul_le_mul (hJbound a ha).2 (hpartial a ha c hc hc.1)
        (norm_nonneg _) (by positivity))
  have hsplit : (∫ t in a..b, (H t : ℂ) * f t) =
      (∫ t in a..b, (J t : ℂ) * f t) - (K : ℂ) * (∫ t in a..b, f t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hJint (hf.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [J, Complex.ofReal_add]
    ring
  rw [hsplit]
  calc
    _ ≤ ‖∫ t in a..b, (J t : ℂ) * f t‖ + ‖(K : ℂ) * ∫ t in a..b, f t‖ := norm_sub_le _ _
    _ ≤ 2 * K * B + K * B := by
      apply add_le_add hJnorm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (hpartial a ha b hb hab) hK
    _ = _ := by ring

theorem first_derivative_test_bounded
    {a b M s : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hs : 0 < s)
    (F F' G : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hgap : ∀ t ∈ Set.Icc a b, s ≤ |F' t|)
    (hquot : MonotoneOn (fun t => G t / F' t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / F' t) (Set.Icc a b)) :
    ‖∫ t in a..b, (G t : ℂ) * wave F t‖ ≤ 6 * M / s := by
  let H : ℝ → ℝ := fun t => G t / F' t
  let f : ℝ → ℂ := fun t => (F' t : ℂ) * wave F t
  have hcF : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hcf : ContinuousOn f (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hcF').mul (continuousOn_wave hcF)
  have hf : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hab] using hcf
  have hpartial : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
      ‖∫ t in u..v, f t‖ ≤ (2 : ℝ) := by
    intro u hu v hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hif : IntervalIntegrable f volume u v := by
      apply ContinuousOn.intervalIntegrable
      simpa only [Set.uIcc_of_le huv] using hcf.mono hsub
    have hFTC : (∫ t in u..v, f t) = -Complex.I * wave F v - (-Complex.I * wave F u) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        exact hasDerivAt_wavePrimitive (hF t (hsub (by simpa [Set.uIcc_of_le huv] using ht)))
      · exact hif
    rw [hFTC]
    calc
      _ ≤ ‖-Complex.I * wave F v‖ + ‖-Complex.I * wave F u‖ := norm_sub_le _ _
      _ = 2 := by simp only [norm_mul, norm_neg, Complex.norm_I, norm_wave]; norm_num
  have hHbound : ∀ t ∈ Set.Icc a b, |H t| ≤ M / s := by
    intro t ht
    dsimp [H]
    rw [abs_div]
    apply (div_le_div_iff₀ (hs.trans_le (hgap t ht)) hs).2
    exact (mul_le_mul_of_nonneg_right (hbound t ht) hs.le).trans
      (mul_le_mul_of_nonneg_left (hgap t ht) hM)
  have h := norm_integral_monotone_mul_le hab (div_nonneg hM hs.le)
    H f hquot hHbound hf hpartial
  have heq : (∫ t in a..b, (H t : ℂ) * f t) = ∫ t in a..b, (G t : ℂ) * wave F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    have hn : F' t ≠ 0 := by
      intro he
      have hh := hgap t ht'
      simp only [he, abs_zero] at hh
      linarith
    dsimp [H, f]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn]
  rw [heq] at h
  convert h using 1
  ring

theorem curvature_zero_subsingleton
    {a b r : ℝ} (hr : 0 < r) (F' F'' : ℝ → ℝ)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t ≤ -r)) :
    Set.Subsingleton {t | t ∈ Set.Icc a b ∧ F' t = 0} := by
  have horder : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      F' x = 0 → F' y = 0 → x ≤ y → y ≤ x := by
    intro x hx y hy hx0 hy0 hxy
    have hh : r * (y - x) ≤ 0 := by
      rcases hcurv with hp | hn
      · have hg := CurvatureCut.growth_of_hasDerivAt_lower_bound (r := r) F' F'' hF' hp hx hy hxy
        simpa only [hx0, hy0, sub_self] using hg
      · have hg := CurvatureCut.growth_of_hasDerivAt_lower_bound (r := r)
          (fun t => -F' t) (fun t => -F'' t)
          (fun t ht => (hF' t ht).neg) (fun t ht => by linarith [hn t ht]) hx hy hxy
        simpa only [hx0, hy0, neg_zero, sub_self] using hg
    nlinarith
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact le_antisymm hxy (horder x hx.1 y hy.1 hx.2 hy.2 hxy)
  · exact le_antisymm (horder y hy.1 x hx.1 hy.2 hx.2 hyx) hyx

/-- At the possible stationary point the amplitude may differ from
`(G/F')*F'`. A singleton is null, so this causes no integrability gap. -/
theorem intervalIntegrable_bounded_amplitude
    {a b : ℝ} (hab : a ≤ b) (F' G : ℝ → ℝ)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hzero : Set.Subsingleton {t | t ∈ Set.Icc a b ∧ F' t = 0})
    (hquot : MonotoneOn (fun t => G t / F' t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / F' t) (Set.Icc a b)) :
    IntervalIntegrable G volume a b := by
  let H : ℝ → ℝ := fun t => G t / F' t
  have hH : IntegrableOn H (Set.Icc a b) volume := by
    rcases hquot with hm | hm
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact hm.integrableOn_isCompact isCompact_Icc
  have hprod : IntervalIntegrable (fun t => H t * F' t) volume a b := by
    apply intervalIntegrable_iff.2
    rw [Set.uIoc_of_le hab]
    exact (hH.mul_continuousOn hcF' isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  apply hprod.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    hzero.countable.ae_notMem (volume.restrict (Set.uIoc a b))] with t ht hn
  have ht' : t ∈ Set.Icc a b := by
    have hh : t ∈ Set.Ioc a b := by simpa only [Set.uIoc_of_le hab] using ht
    exact ⟨hh.1.le, hh.2⟩
  have hne : F' t ≠ 0 := fun he => hn ⟨ht', he⟩
  exact div_mul_cancel₀ _ hne

end HardySupport.OscillatoryIntegral
end
end
