import HardySupport.AFELowerNonstationary
import HardySupport.IntervalSecondMeanValue
import HardySupport.MonotoneFirstDerivative

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.AFENegativeFrequency -/
section


/-! A uniform estimate for negative frequencies with an integrable power
amplitude. The quotient has constant sign and is monotone. -/
noncomputable section
namespace HardySupport.AFEOscillatoryPhases
open Set OscillatoryIntegral

theorem negative_frequency {a b t β p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : 0 ≤ t) (hβ : 0 < β) (hp : 1 ≤ p) :
    ‖∫ u in a..b, (amplitude p u : ℂ) * wave (phase t (-β)) u‖ ≤
      2 * a ^ (1 - p) / (β * a + t) := by
  let U : ℝ → ℝ := fun u => u ^ (1 - p)
  let U' : ℝ → ℝ := fun u => (1 - p) * u ^ (-p)
  let V : ℝ → ℝ := fun u => β * u + t
  let H : ℝ → ℝ := fun u => -U u / V u
  let H' : ℝ → ℝ := fun u => -(U' u * V u - U u * β) / V u ^ 2
  have hu : ∀ u ∈ Icc a b, 0 < u := fun u hu => ha.trans_le hu.1
  have hv : ∀ u ∈ Icc a b, 0 < V u := fun u hu' =>
    add_pos_of_pos_of_nonneg (mul_pos hβ (hu u hu')) ht
  have hU : ∀ u ∈ Icc a b, HasDerivAt U (U' u) u := by
    intro u hu'
    have he : (1 - p) - 1 = -p := by ring
    simpa only [U, U', he, one_mul, id_eq] using
      (hasDerivAt_id u).rpow_const (p := 1 - p) (Or.inl (hu u hu').ne')
  have hV (u : ℝ) : HasDerivAt V β u := by
    simpa only [V, mul_one] using ((hasDerivAt_id u).const_mul β).add_const t
  have hH : ∀ u ∈ Icc a b, HasDerivAt H (H' u) u := by
    intro u hu'
    simpa only [H, H', neg_div] using ((hU u hu').div (hV u) (hv u hu').ne').neg
  have hcPow (q : ℝ) : ContinuousOn (fun u : ℝ => u ^ q) (Icc a b) :=
    continuousOn_id.rpow_const (fun u hu' => Or.inl (hu u hu').ne')
  have hcU : ContinuousOn U (Icc a b) := hcPow (1 - p)
  have hcU' : ContinuousOn U' (Icc a b) := continuousOn_const.mul (hcPow (-p))
  have hcV : ContinuousOn V (Icc a b) := by unfold V; fun_prop
  have hcH' : ContinuousOn H' (Icc a b) :=
    ((hcU'.mul hcV).sub (hcU.mul continuousOn_const)).neg.div (hcV.pow 2)
      (fun u hu' => pow_ne_zero 2 (hv u hu').ne')
  have hcF' : ContinuousOn (phaseD1 t (-β)) (Icc a b) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun u hu' => (hu u hu').ne'))
  have hHneg : ∀ u ∈ Icc a b, H u ≤ 0 := by
    intro u hu'
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.rpow_nonneg (hu u hu').le _)) (hv u hu').le
  have hHpos : ∀ u ∈ Icc a b, 0 ≤ H' u := by
    intro u hu'
    have h1 : U' u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg (hu u hu').le _)
    have h2 : 0 ≤ U u * β := mul_nonneg (Real.rpow_nonneg (hu u hu').le _) hβ.le
    apply div_nonneg _ (sq_nonneg _)
    have h3 := mul_nonpos_of_nonpos_of_nonneg h1 (hv u hu').le
    linarith
  have he : ∀ u ∈ Icc a b, H u * phaseD1 t (-β) u = amplitude p u := by
    intro u hu'
    have hpow : u ^ (1 - p) = u ^ (-p) * u := by
      rw [show 1 - p = -p + 1 by ring, Real.rpow_add (hu u hu'), Real.rpow_one]
    have hden : β * u + t ≠ 0 := (hv u hu').ne'
    have hd : phaseD1 t (-β) u = -(β * u + t) / u := by
      unfold phaseD1
      field_simp [(hu u hu').ne'] <;> ring
    rw [hd]
    dsimp only [H, U, V, amplitude]
    calc
      _ = u ^ (1 - p) * ((β * u + t)⁻¹ * (β * u + t)) * u⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
      _ = u ^ (-p) := by
        rw [inv_mul_cancel₀ hden, mul_one, hpow, mul_assoc, mul_inv_cancel₀ (hu u hu').ne', mul_one]
  have hh := norm_integral_le_neg_two_left hab (phase t (-β)) (phaseD1 t (-β)) H H'
    (fun u hu' => phase_derivative t (-β) (hu u hu')) hH hcF' hcH' hHneg hHpos
  have hi : (∫ u in a..b, ((H u * phaseD1 t (-β) u : ℝ) : ℂ) * wave (phase t (-β)) u) =
      ∫ u in a..b, (amplitude p u : ℂ) * wave (phase t (-β)) u := by
    apply intervalIntegral.integral_congr
    intro u hu'
    dsimp only
    rw [he u (by simpa only [uIcc_of_le hab] using hu')]
  rw [hi] at hh
  simpa only [H, U, V, div_neg, neg_div, mul_neg, neg_mul, neg_neg, mul_div_assoc] using hh

end HardySupport.AFEOscillatoryPhases
end
end

/-! ## HardySupport.SecondDerivativeTest -/
section



/-!
# Weighted second derivative test, with explicit constant 10

Revision 10. UNCOMPILED SOURCE; no claim of kernel acceptance.
The phase is C^2 and the amplitude C^1 on the closed interval, specified using
HasDerivAt and continuity of the last derivatives. The quotient G/F' is only
required to be monotone on subintervals where F' is nonzero. Both signs of
curvature are handled. The threshold partition is proved, not assumed.

This is a smooth version of manuscript Lemma 3.1, not a proof of its possibly
weaker printed regularity assumptions. It is not a stationary-phase formula.
-/

noncomputable section
open MeasureTheory
namespace HardySupport.OscillatoryIntegral

/-- The actual oscillatory integrand is integrable under the explicit
regularity assumptions. This is included separately to rule out relying on
a totalized Bochner integral of a nonintegrable function. -/
theorem intervalIntegrable_weighted_wave
    {a b : Real} (hab : a <= b) (F F' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t) :
    IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume a b := by
  have hcF : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Set.Icc a b) :=
    fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hc := (Complex.continuous_ofReal.comp_continuousOn hcG).mul
    (continuousOn_wave hcF)
  exact (show ContinuousOn (fun t => (G t : Complex) * wave F t)
    (Set.uIcc a b) from by simpa [Set.uIcc_of_le hab] using hc).intervalIntegrable

/-- An arbitrary positive splitting threshold s gives 8M/s + 2Ms/r.
In particular, s need not equal sqrt r. -/
theorem second_derivative_test_threshold
    {a b r M s : Real} (hab : a <= b) (hr : 0 < r)
    (hM : 0 <= M) (hs : 0 < s)
    (F F' F'' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hcF'' : ContinuousOn F'' (Set.Icc a b))
    (hcG' : ContinuousOn G' (Set.Icc a b))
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
    exact first_derivative_test_monotone_quotient hxy hM hs F F' F'' G G'
      (fun t ht => hF t (subIcc hax hyb ht))
      (fun t ht => hF' t (subIcc hax hyb ht))
      (fun t ht => hG t (subIcc hax hyb ht))
      (hcF''.mono (subIcc hax hyb)) (hcG'.mono (subIcc hax hyb))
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

/-- Smooth weighted van der Corput/Titchmarsh bound, with explicit constant 10.
Both curvature signs and both quotient monotonicity directions are included. -/
theorem second_derivative_test_smooth
    {a b r M : Real} (hab : a <= b) (hr : 0 < r) (hM : 0 <= M)
    (F F' F'' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hcF'' : ContinuousOn F'' (Set.Icc a b))
    (hcG' : ContinuousOn G' (Set.Icc a b))
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : QuotientMonotoneOnPieces F' G a b) :
    IntervalIntegrable (fun t => (G t : Complex) * wave F t) volume a b ∧
    norm (∫ t in a..b, (G t : Complex) * wave F t) <= 10 * M / Real.sqrt r := by
  refine ⟨intervalIntegrable_weighted_wave hab F F' G G' hF hG, ?_⟩
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h := second_derivative_test_threshold hab hr hM hs
    F F' F'' G G' hF hF' hG hcF'' hcG' hcurv hbound hquot
  have hid : Real.sqrt r / r = 1 / Real.sqrt r := by
    apply (div_eq_div_iff hr.ne' hs.ne').2
    simpa only [one_mul] using Real.mul_self_sqrt hr.le
  calc
    _ <= 8 * M / Real.sqrt r + 2 * M * Real.sqrt r / r := h
    _ = 8 * M / Real.sqrt r + 2 * M * (Real.sqrt r / r) := by ring
    _ = 10 * M / Real.sqrt r := by rw [hid]; ring


/-- For unit amplitude, monotonicity of 1/F' on every nonstationary piece
follows from the curvature sign. It is not an extra input to the next theorem. -/
theorem quotientMonotoneOnPieces_one
    {a b r : Real} (hr : 0 < r) (F' F'' : Real -> Real)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r)) :
    QuotientMonotoneOnPieces F' (fun _ => 1) a b := by
  intro u v hau huv hvb hne
  have hsub : Set.Icc u v ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨hau.trans ht.1, ht.2.trans hvb⟩
  have hsubi : interior (Set.Icc u v) ⊆ Set.Icc a b :=
    interior_subset.trans hsub
  have hc : ContinuousOn (fun t => 1 / F' t) (Set.Icc u v) :=
    continuousOn_const.div
      (fun t ht => (hF' t (hsub ht)).continuousAt.continuousWithinAt) hne
  have hd : ∀ t ∈ Set.Icc u v,
      HasDerivAt (fun x => 1 / F' x) (-F'' t / (F' t) ^ 2) t := by
    intro t ht
    simpa only [zero_mul, one_mul, zero_sub] using
      (hasDerivAt_const t (1 : Real)).div (hF' t (hsub ht)) (hne t ht)
  rcases hcurv with hpos | hneg
  · right
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v) hc
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact neg_nonpos.mpr (hr.le.trans (hpos t (hsubi ht)))
  · left
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) hc
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    apply div_nonneg _ (sq_nonneg _)
    exact neg_nonneg.mpr ((hneg t (hsubi ht)).trans (neg_nonpos.mpr hr.le))

/-- The unweighted smooth second derivative test has no amplitude or quotient
hypotheses. In particular it allows an interior stationary point. -/
theorem second_derivative_test_unweighted
    {a b r : Real} (hab : a <= b) (hr : 0 < r)
    (F F' F'' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hcF'' : ContinuousOn F'' (Set.Icc a b))
    (hcurv : (∀ t ∈ Set.Icc a b, r <= F'' t) ∨
      (∀ t ∈ Set.Icc a b, F'' t <= -r)) :
    IntervalIntegrable (wave F) volume a b ∧
      norm (∫ t in a..b, wave F t) <= 10 / Real.sqrt r := by
  have h := second_derivative_test_smooth hab hr (by norm_num : (0 : Real) <= 1)
    F F' F'' (fun _ => 1) (fun _ => 0) hF hF'
    (fun t _ => hasDerivAt_const t 1) hcF'' continuousOn_const hcurv
    (fun _ _ => by norm_num)
    (quotientMonotoneOnPieces_one hr F' F'' hF' hcurv)
  simpa only [Complex.ofReal_one, one_mul, mul_one] using h

end HardySupport.OscillatoryIntegral
end
end
