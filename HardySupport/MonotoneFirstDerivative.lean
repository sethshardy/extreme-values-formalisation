import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.OscillatoryIntegrals -/
section




/-!
# Nonstationary real-phase integrals, with explicit boundary/variation terms

Revision 7. UNCOMPILED SOURCE: no kernel checking has occurred.
This module imports only Mathlib, independently of all earlier project modules.
It supplies a direct integration-by-parts route for the right-contour integrals
in manuscript lines 335--347. It does not assert the full stationary-phase lemma.

All regularity and integrability conditions are explicit. In particular, a
non-integrable Bochner integral is never used to claim a cancellation estimate.
The paper-specific application discharges these hypotheses for the actual
power and logarithmic-power amplitudes in LogarithmicPhase.lean.
-/

noncomputable section
open MeasureTheory

namespace HardySupport
namespace OscillatoryIntegral

/-- The complex exponential of a real phase. -/
def wave (F : Real -> Real) (x : Real) : Complex :=
  Complex.exp (Complex.I * (F x : Complex))

@[simp] theorem norm_wave (F : Real -> Real) (x : Real) :
    norm (wave F x) = 1 := by
  simp [wave, Complex.norm_exp]

theorem hasDerivAt_wave {F : Real -> Real} {x d : Real}
    (hF : HasDerivAt F d x) :
    HasDerivAt (wave F) ((Complex.I * (d : Complex)) * wave F x) x := by
  have h := (hF.ofReal_comp.const_mul Complex.I).cexp
  simpa [wave, mul_comm, mul_left_comm, mul_assoc] using h

theorem continuousOn_wave {F : Real -> Real} {s : Set Real}
    (hF : ContinuousOn F s) : ContinuousOn (wave F) s := by
  exact Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF))

/-- Dividing the wave by i has derivative F' times the wave. -/
theorem hasDerivAt_wavePrimitive {F : Real -> Real} {x d : Real}
    (hF : HasDerivAt F d x) :
    HasDerivAt (fun t => -Complex.I * wave F t)
      ((d : Complex) * wave F x) x := by
  have hm : (-Complex.I) * ((Complex.I * (d : Complex)) * wave F x) =
      (d : Complex) * wave F x := by
    calc
      _ = (-Complex.I * Complex.I) * ((d : Complex) * wave F x) := by ring
      _ = _ := by simp
  simpa only [hm] using (hasDerivAt_wave hF).const_mul (-Complex.I)


/-- The exact integration-by-parts identity. H is G/F', but separating H from
G avoids concealing any division-by-zero or regularity assumption. -/
theorem integration_by_parts
    {a b : Real} (hab : a <= b) (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hcH' : ContinuousOn H' (Set.Icc a b)) :
    (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) =
      (H b : Complex) * (-Complex.I * wave F b) -
      (H a : Complex) * (-Complex.I * wave F a) -
        ∫ x in a..b, (H' x : Complex) * (-Complex.I * wave F x) := by
  have hcF : ContinuousOn F (Set.Icc a b) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hcW := continuousOn_wave hcF
  have hu' : IntervalIntegrable (fun x => (H' x : Complex)) volume a b := by
    exact (Complex.continuous_ofReal.comp_continuousOn
      (by simpa [Set.uIcc_of_le hab] using hcH')).intervalIntegrable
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

/-- A quantitative variation estimate; this is the analytic input to the
first-derivative test, not a postulated oscillatory estimate. -/
theorem norm_integral_le_boundary_variation
    {a b : Real} (hab : a <= b) (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hcH' : ContinuousOn H' (Set.Icc a b)) :
    norm (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) <=
      |H b| + |H a| + ∫ x in a..b, |H' x| := by
  rw [integration_by_parts hab F F' H H' hF hH hcF' hcH']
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

/-- The sign-sensitive case used below: H <= 0 and H' >= 0 give an endpoint
bound -2 H(a), independent of interval length. -/
theorem norm_integral_le_neg_two_left
    {a b : Real} (hab : a <= b) (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hcH' : ContinuousOn H' (Set.Icc a b))
    (hneg : ∀ x ∈ Set.Icc a b, H x <= 0)
    (hpos : ∀ x ∈ Set.Icc a b, 0 <= H' x) :
    norm (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) <=
      -2 * H a := by
  have hFTC : (∫ x in a..b, H' x) = H b - H a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      exact hH x (by simpa [Set.uIcc_of_le hab] using hx)
    · exact (show ContinuousOn H' (Set.uIcc a b) from
        by simpa [Set.uIcc_of_le hab] using hcH').intervalIntegrable
  have hvar : (∫ x in a..b, |H' x|) = H b - H a := by
    calc
      _ = ∫ x in a..b, H' x := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact abs_of_nonneg (hpos x (by simpa [Set.uIcc_of_le hab] using hx))
      _ = _ := hFTC
  have h := norm_integral_le_boundary_variation hab F F' H H' hF hH hcF' hcH'
  rw [hvar, abs_of_nonpos (hneg b ⟨ hab, le_rfl ⟩),
    abs_of_nonpos (hneg a ⟨ le_rfl, hab ⟩)] at h
  linarith

/-- A general first-derivative bound with an explicitly differentiable quotient.
The sign of H' may be either constant sign. It is not assumed that F' is positive. -/
theorem first_derivative_test
    {a b K : Real} (hab : a <= b) (hK : 0 <= K)
    (F F' H H' : Real -> Real)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hcF' : ContinuousOn F' (Set.Icc a b))
    (hcH' : ContinuousOn H' (Set.Icc a b))
    (hbound : ∀ x ∈ Set.Icc a b, |H x| <= K)
    (hsign : (∀ x ∈ Set.Icc a b, 0 <= H' x) ∨
      (∀ x ∈ Set.Icc a b, H' x <= 0)) :
    norm (∫ x in a..b, ((H x * F' x : Real) : Complex) * wave F x) <=
      4 * K := by
  have hFTC : (∫ x in a..b, H' x) = H b - H a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      exact hH x (by simpa [Set.uIcc_of_le hab] using hx)
    · exact (show ContinuousOn H' (Set.uIcc a b) from
        by simpa [Set.uIcc_of_le hab] using hcH').intervalIntegrable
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
  have h := norm_integral_le_boundary_variation hab F F' H H' hF hH hcF' hcH'
  have ha := hbound a ⟨ le_rfl, hab ⟩
  have hb := hbound b ⟨ hab, le_rfl ⟩
  linarith

end OscillatoryIntegral
end HardySupport
end
end

/-! ## HardySupport.MonotoneFirstDerivative -/
section


/-!
# First derivative test with a monotone quotient, rather than a signed G

Revision 10. UNCOMPILED SOURCE. All regularity conditions are explicit.
The quotient is used only on intervals where the phase derivative is bounded
away from zero. Neither division by a zero nor a value assigned at a stationary
point contributes to the estimate.
-/

noncomputable section
open MeasureTheory
namespace HardySupport.OscillatoryIntegral

/-- Monotonicity is required separately on every closed nonstationary
subinterval. The direction may differ between components. -/
def QuotientMonotoneOnPieces (F' G : Real -> Real) (a b : Real) : Prop :=
  ∀ u v : Real, a <= u -> u <= v -> v <= b ->
    (∀ t ∈ Set.Icc u v, F' t ≠ 0) ->
    MonotoneOn (fun t => G t / F' t) (Set.Icc u v) ∨
    AntitoneOn (fun t => G t / F' t) (Set.Icc u v)

/-- The manuscript's global quotient monotonicity implies the local condition. -/
theorem quotientMonotoneOnPieces_of_monotone
    {F' G : Real -> Real} {a b : Real}
    (hm : MonotoneOn (fun t => G t / F' t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / F' t) (Set.Icc a b)) :
    QuotientMonotoneOnPieces F' G a b := by
  intro u v hau huv hvb _
  have hsub : Set.Icc u v ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨hau.trans ht.1, ht.2.trans hvb⟩
  rcases hm with hm | hm
  · exact Or.inl (hm.mono hsub)
  · exact Or.inr (hm.mono hsub)

/-- Negating the phase only reverses the quotient's monotonicity direction. -/
theorem QuotientMonotoneOnPieces.neg_phase
    {F' G : Real -> Real} {a b : Real}
    (hm : QuotientMonotoneOnPieces F' G a b) :
    QuotientMonotoneOnPieces (fun t => -F' t) G a b := by
  intro u v hau huv hvb hne
  have hne' : ∀ t ∈ Set.Icc u v, F' t ≠ 0 := by
    intro t ht h
    exact hne t ht (by simp [h])
  rcases hm u v hau huv hvb hne' with h | h
  · right
    intro x hx y hy hxy
    simpa only [div_neg] using neg_le_neg (h hx hy hxy)
  · left
    intro x hx y hy hxy
    simpa only [div_neg] using neg_le_neg (h hx hy hxy)

/-- A sign-free amplitude version of the first derivative test.
C^2 phase, C^1 amplitude, monotone G/F', |G| <= M, |F'| >= s.
The output constant is 4M/s. -/
theorem first_derivative_test_monotone_quotient
    {a b M s : Real} (hab : a <= b) (hM : 0 <= M) (hs : 0 < s)
    (F F' F'' G G' : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hcF'' : ContinuousOn F'' (Set.Icc a b))
    (hcG' : ContinuousOn G' (Set.Icc a b))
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
  have hcG : ContinuousOn G (Set.Icc a b) :=
    fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hcH' : ContinuousOn H' (Set.Icc a b) :=
    ((hcG'.mul hcF').sub (hcG.mul hcF'')).div
      (hcF'.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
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
  have h := first_derivative_test hab (div_nonneg hM hs.le)
    F F' H H' hF hdH hcF' hcH' hHbound hsign
  simpa only [mul_div_assoc] using h

end HardySupport.OscillatoryIntegral
end
end
