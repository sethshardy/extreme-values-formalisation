import HardySupport.MonotoneFirstDerivative

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.IntegrableDerivativeTest -/
section


/-!
# Monotone-quotient estimates without continuous derivatives

Automatic integrability of a one-signed derivative replaces the smoothness
assumptions on F'' and G'. This is an auxiliary literature lemma only.
-/
noncomputable section
open MeasureTheory
namespace HardySupport.OscillatoryIntegral

theorem intervalIntegrable_derivative_of_sign
    {a b : Real} (hab : a ≤ b) (H H' : Real → Real)
    (hH : ∀ t ∈ Set.Icc a b, HasDerivAt H (H' t) t)
    (hsign : (∀ t ∈ Set.Icc a b, 0 ≤ H' t) ∨
      (∀ t ∈ Set.Icc a b, H' t ≤ 0)) : IntervalIntegrable H' volume a b := by
  have hc : ContinuousOn H (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (hH t ht).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Set.Ioo (min a b) (max a b), HasDerivAt H (H' t) t := by
    simp only [min_eq_left hab, max_eq_right hab]
    exact fun t ht => hH t ⟨ht.1.le, ht.2.le⟩
  rcases hsign with hp | hn
  · apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc hd
    simp only [min_eq_left hab, max_eq_right hab]
    exact fun t ht => hp t ⟨ht.1.le, ht.2.le⟩
  · have hi : IntervalIntegrable (fun t => -H' t) volume a b := by
      apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.neg
        (fun t ht => (hd t ht).neg)
      simp only [min_eq_left hab, max_eq_right hab]
      exact fun t ht => neg_nonneg.mpr (hn t ⟨ht.1.le, ht.2.le⟩)
    have heq : -(fun t => -H' t) = H' := by
      funext t
      exact neg_neg _
    simpa only [heq] using hi.neg

theorem integration_by_parts_integrable
    {a b : Real} (hab : a <= b) (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hIntH' : IntervalIntegrable H' volume a b) :
    (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) =
      (H b : Complex) * (-Complex.I * wave F b) -
      (H a : Complex) * (-Complex.I * wave F a) -
        ∫ x in a..b, (H' x : Complex) * (-Complex.I * wave F x) := by
  have hcF : ContinuousOn F (Set.Icc a b) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hcW := continuousOn_wave hcF
  have hu' : IntervalIntegrable (fun x => (H' x : Complex)) volume a b := by
    exact ⟨Complex.ofRealCLM.integrable_comp hIntH'.1,
      Complex.ofRealCLM.integrable_comp hIntH'.2⟩
  have hv' : IntervalIntegrable
      (fun x => (F' x : Complex) * wave F x) volume a b := by
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (by simpa [Set.uIcc_of_le hab] using hcF')).mul
      (by simpa [Set.uIcc_of_le hab] using hcW)).intervalIntegrable
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (H x : Complex))
    (v := fun x => -Complex.I * wave F x)
    (u' := fun x => (H' x : Complex))
    (v' := fun x => (F' x : Complex) * wave F x)
    (fun x hx => (hH x (by simpa [Set.uIcc_of_le hab] using hx)).ofReal_comp)
    (fun x hx => hasDerivAt_wavePrimitive
      (hF x (by simpa [Set.uIcc_of_le hab] using hx))) hu' hv'
  simpa only [Complex.ofReal_mul, mul_assoc] using hIBP

theorem norm_integral_le_boundary_variation_integrable
    {a b : Real} (hab : a <= b) (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hIntH' : IntervalIntegrable H' volume a b) :
    norm (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) <=
      |H b| + |H a| + ∫ x in a..b, |H' x| := by
  rw [integration_by_parts_integrable hab F F' H H' hF hH hcF' hIntH']
  have he : norm (∫ x in a..b,
      (H' x : Complex) * (-Complex.I * wave F x)) <=
        ∫ x in a..b, |H' x| := by
    calc
      _ <= ∫ x in a..b,
          norm ((H' x : Complex) * (-Complex.I * wave F x)) :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ = _ := by simp only [norm_mul, norm_neg, Complex.norm_I,
        norm_wave, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ <= norm ((H b : Complex) * (-Complex.I * wave F b) -
          (H a : Complex) * (-Complex.I * wave F a)) +
        norm (∫ x in a..b, (H' x : Complex) * (-Complex.I * wave F x)) :=
      norm_sub_le _ _
    _ <= (norm ((H b : Complex) * (-Complex.I * wave F b)) +
          norm ((H a : Complex) * (-Complex.I * wave F a))) +
        (∫ x in a..b, |H' x|) := add_le_add (norm_sub_le _ _) he
    _ = _ := by simp only [norm_mul, norm_neg, Complex.norm_I,
      norm_wave, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem first_derivative_test_integrable
    {a b K : Real} (hab : a <= b) (hK : 0 <= K)
    (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hbound : ∀ x ∈ Set.Icc a b, |H x| <= K)
    (hsign : (∀ x ∈ Set.Icc a b, 0 <= H' x) ∨
      (∀ x ∈ Set.Icc a b, H' x <= 0)) :
    norm (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) <=
      4 * K := by
  have hIntH' := intervalIntegrable_derivative_of_sign hab H H' hH hsign
  have hFTC : (∫ x in a..b, H' x) = H b - H a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      exact hH x (by simpa [Set.uIcc_of_le hab] using hx)
    · exact hIntH'
  have hvar : (∫ x in a..b, |H' x|) <= |H b| + |H a| := by
    rcases hsign with hpos | hneg
    · have heq : (∫ x in a..b, |H' x|) = H b - H a := by
        calc
          _ = ∫ x in a..b, H' x := by
            apply intervalIntegral.integral_congr
            intro x hx
            exact abs_of_nonneg (hpos x (by simpa [Set.uIcc_of_le hab] using hx))
          _ = _ := hFTC
      rw [heq]
      linarith [le_abs_self (H b), neg_le_abs (H a)]
    · have heq : (∫ x in a..b, |H' x|) = H a - H b := by
        calc
          _ = ∫ x in a..b, -H' x := by
            apply intervalIntegral.integral_congr
            intro x hx
            exact abs_of_nonpos (hneg x (by simpa [Set.uIcc_of_le hab] using hx))
          _ = -(H b - H a) := by rw [intervalIntegral.integral_neg, hFTC]
          _ = _ := by ring
      rw [heq]
      linarith [le_abs_self (H a), neg_le_abs (H b)]
  have h := norm_integral_le_boundary_variation_integrable hab F F' H H' hF hH hcF' hIntH'
  have ha := hbound a ⟨ le_rfl, hab ⟩
  have hb := hbound b ⟨ hab, le_rfl ⟩
  linarith


theorem first_derivative_test_differentiable
    {a b M s : Real} (hab : a <= b) (hM : 0 <= M) (hs : 0 < s)
    (F F' F'' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hgap : ∀ t ∈ Set.Icc a b, s <= |F' t|)
    (hmono : MonotoneOn (fun t => G t / F' t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / F' t) (Set.Icc a b)) :
    norm (∫ t in a..b, (G t : Complex) * wave F t) <= 4 * M / s := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    simp only [intervalIntegral.integral_same, norm_zero]
    positivity
  let H : Real -> Real := fun t => G t / F' t
  let H' : Real -> Real := fun t =>
    (G' t * F' t - G t * F'' t) / (F' t) ^ 2
  have hne : ∀ t ∈ Set.Icc a b, F' t ≠ 0 := by
    intro t ht heq
    have h := hgap t ht
    simp only [heq, abs_zero] at h
    linarith
  have hdH : ∀ t ∈ Set.Icc a b, HasDerivAt H (H' t) t :=
    fun t ht => (hG t ht).div (hF' t ht) (hne t ht)
  have hcF' : ContinuousOn F' (Set.Icc a b) :=
    fun t ht => (hF' t ht).continuousAt.continuousWithinAt
  have hHbound : ∀ t ∈ Set.Icc a b, |H t| <= M / s := by
    intro t ht
    change |G t / F' t| <= M / s
    rw [abs_div]
    apply (div_le_div_iff₀ (hs.trans_le (hgap t ht)) hs).2
    exact (mul_le_mul_of_nonneg_right (hbound t ht) hs.le).trans
      (mul_le_mul_of_nonneg_left (hgap t ht) hM)
  have hsign : (∀ t ∈ Set.Icc a b, 0 <= H' t) ∨
      (∀ t ∈ Set.Icc a b, H' t <= 0) := by
    rcases hmono with hm | hm
    · left
      intro t ht
      have heq := (hdH t ht).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlt t ht)
      have h := hm.derivWithin_nonneg (x := t)
      change 0 <= derivWithin H (Set.Icc a b) t at h
      rwa [heq] at h
    · right
      intro t ht
      have heq := (hdH t ht).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlt t ht)
      have h := hm.derivWithin_nonpos (x := t)
      change derivWithin H (Set.Icc a b) t <= 0 at h
      rwa [heq] at h
  have heq : (∫ t in a..b, (G t : Complex) * wave F t) =
      ∫ t in a..b, ((H t * F' t : Real) : Complex) * wave F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    simp [H, hne t ht']
  rw [heq]
  have h := first_derivative_test_integrable hab (div_nonneg hM hs.le)
    F F' H H' hF hdH hcF' hHbound hsign
  simpa only [mul_div_assoc] using h


end HardySupport.OscillatoryIntegral
end
end

/-! ## HardySupport.NonstationaryPhase -/
section


/-!
# Nonstationary phase with decreasing nonnegative amplitude

Checked in the Zeros Result 2 contour continuation. An elementary sufficient condition is proved rather than
assuming an oscillatory-integral estimate. The final statement has only
explicit differentiability, continuity, and pointwise sign hypotheses.
No claim is made that these are the weakest hypotheses of Lemma 3.1.
-/

noncomputable section
open MeasureTheory
namespace HardySupport
namespace OscillatoryIntegral

/-- If F' < 0, F'' <= 0, G >= 0, and G' <= 0, then G/F' is nonpositive
and increasing. Integration by parts gives 2 G(a)/(-F'(a)). -/
theorem negative_phase_decreasing_amplitude
    {a b : Real} (hab : a <= b) (F F' F'' G G' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x)
    (hcF'' : ContinuousOn F'' (Set.Icc a b))
    (hcG' : ContinuousOn G' (Set.Icc a b))
    (hphase : ∀ x ∈ Set.Icc a b, F' x < 0)
    (hcurvature : ∀ x ∈ Set.Icc a b, F'' x <= 0)
    (hamp : ∀ x ∈ Set.Icc a b, 0 <= G x)
    (hdecreasing : ∀ x ∈ Set.Icc a b, G' x <= 0) :
    norm (∫ x in a..b, (G x : Complex) * wave F x) <=
      2 * G a / (-F' a) := by
  let H : Real -> Real := fun x => G x / F' x
  let H' : Real -> Real := fun x =>
    (G' x * F' x - G x * F'' x) / (F' x) ^ 2
  have hne : ∀ x ∈ Set.Icc a b, F' x ≠ 0 :=
    fun x hx => ne_of_lt (hphase x hx)
  have hdH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x := by
    intro x hx
    exact (hG x hx).div (hF' x hx) (hne x hx)
  have hcF' : ContinuousOn F' (Set.Icc a b) :=
    fun x hx => (hF' x hx).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Set.Icc a b) :=
    fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hcH' : ContinuousOn H' (Set.Icc a b) := by
    exact ((hcG'.mul hcF').sub (hcG.mul hcF'')).div
      (hcF'.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have hHneg : ∀ x ∈ Set.Icc a b, H x <= 0 := by
    intro x hx
    exact div_nonpos_of_nonneg_of_nonpos (hamp x hx) (hphase x hx).le
  have hHpos : ∀ x ∈ Set.Icc a b, 0 <= H' x := by
    intro x hx
    apply div_nonneg _ (sq_nonneg _)
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (hamp x hx) (hcurvature x hx)).trans
        (mul_nonneg_of_nonpos_of_nonpos (hdecreasing x hx) (hphase x hx).le))
  have heq : (∫ x in a..b, (G x : Complex) * wave F x) =
      ∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    simp [H, hne x hx']
  rw [heq]
  have h := norm_integral_le_neg_two_left hab F F' H H' hF hdH
    hcF' hcH' hHneg hHpos
  convert h using 1 <;> dsimp [H] <;> simp only [div_neg, neg_mul, mul_neg, neg_neg] <;> ring

end OscillatoryIntegral
end HardySupport
end
end
