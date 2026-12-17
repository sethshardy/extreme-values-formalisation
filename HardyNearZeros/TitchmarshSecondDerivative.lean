import HardyNearZeros.StationaryPhysicalNormalization
import HardySupport.MorseCompactIntegral
import HardySupport.AmplitudeIntegrability
import HardySupport.BoundedAmplitudeTest
import HardySupport.SecondDerivativeTest

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.StationaryInteriorRaw -/
section



/-! The actual C07 integral, on every interior interval in the original range,
with an explicit inverse-distance endpoint budget. No classical input premise. -/
noncomputable section
namespace HardyNearZeros.StationaryInteriorRaw
open ClassicalInputs StationaryGaussianNormalization StationaryPhysicalNormalization
open Set HardySupport.MorseAmplitudeFamily

theorem exists_estimate (m : ℕ) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ σ r A B : ℝ, 0 < σ → σ ≤ 2 → 2 * Real.pi * Real.exp 1 ≤ A →
      A ≤ B → B ≤ 20 * A → 0 < r → A < height r → height r < B →
      ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
        (C * r ^ (σ - 1 / 2) + D * height r * r ^ (σ - 1 / 2) *
          (1 / (height r - A) + 1 / (B - height r))) * (Real.log B) ^ m := by
  obtain ⟨C, D, hC, hD, hest⟩ := HardySupport.MorseCompactIntegral.uniform_linear_endpoint_asymptotic
    m (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 20)
  refine ⟨C, D, hC, hD, ?_⟩
  intro σ r A B hσ hσ2 hA hAB hBA hr hAK hKB
  have hK := height_pos hr
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB0 := hA0.trans_le hAB
  have hre : Real.exp 1 ≤ r := by dsimp [height] at hAK; nlinarith [Real.pi_pos]
  have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hre
  have ha : A / height r ∈ Icc (1 / 20 : ℝ) 20 := by
    constructor
    · apply (le_div_iff₀ hK).mpr
      linarith
    · apply (div_le_iff₀ hK).mpr
      linarith
  have hb : B / height r ∈ Icc (1 / 20 : ℝ) 20 := by
    constructor
    · apply (le_div_iff₀ hK).mpr
      linarith
    · apply (div_le_iff₀ hK).mpr
      linarith
  have ha1 : A / height r < 1 := (div_lt_one hK).mpr hAK
  have hb1 : 1 < B / height r := (one_lt_div hK).mpr hKB
  have hh := hest σ ⟨hσ.le, hσ2⟩ (1 / Real.log r) (logarithmic_parameter hre)
    (height r) hK (A / height r) ha (B / height r) hb ha1 hb1
  have hlr : 0 ≤ Real.log r := (Real.log_pos hr1).le
  have hp : 0 ≤ height r * amplitude m σ r := by unfold amplitude; positivity
  have hm : ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ =
      (height r * amplitude m σ r) *
        ‖(∫ u in (A / height r)..(B / height r), (family m (σ, 1 / Real.log r) u : ℂ) *
          HardySupport.OscillatoryIntegral.wave (HardySupport.OscillatoryIntegral.logPhase (height r)) (height r * u)) -
          Complex.exp (Complex.I * (height r : ℂ)) * ((1 / Real.sqrt (height r) : ℝ) : ℂ) *
            HardySupport.FresnelNormalization.main‖ := by
    rw [integral_rescaling hr1 hA0 hAB, ← physical_main hr hAK hKB.le m σ, ← mul_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    rfl
  rw [hm]
  have hmul := mul_le_mul_of_nonneg_left hh hp
  have hcalc : (height r * amplitude m σ r) *
      (C / height r + D / (height r * (1 - A / height r)) + D / (height r * (B / height r - 1))) =
      (C * r ^ (σ - 1 / 2) + D * height r * r ^ (σ - 1 / 2) *
        (1 / (height r - A) + 1 / (B - height r))) * (Real.log r) ^ m := by
    unfold amplitude
    have hda : height r - A ≠ 0 := (sub_pos.mpr hAK).ne'
    have hdb : B - height r ≠ 0 := (sub_pos.mpr hKB).ne'
    have hea : height r * (1 - A / height r) = height r - A := by field_simp <;> ring
    have heb : height r * (B / height r - 1) = B - height r := by field_simp <;> ring
    rw [hea, heb]
    field_simp <;> ring
  rw [hcalc] at hmul
  have hrB : r ≤ B := by dsimp [height] at hKB; nlinarith [Real.pi_gt_three]
  have hlogs := pow_le_pow_left₀ hlr (Real.log_le_log hr hrB) m
  have hcoef : 0 ≤ C * r ^ (σ - 1 / 2) + D * height r * r ^ (σ - 1 / 2) *
      (1 / (height r - A) + 1 / (B - height r)) := by
    have hda := sub_pos.mpr hAK
    have hdb := sub_pos.mpr hKB
    positivity
  exact hmul.trans (mul_le_mul_of_nonneg_left hlogs hcoef)

end HardyNearZeros.StationaryInteriorRaw
end
end

/-! ## HardyNearZeros.StationaryPhaseComplete -/
section



/-! Complete C07 with the original integral, indicator, error and uniformity. -/
noncomputable section
namespace HardyNearZeros.StationaryPhaseComplete
open ClassicalInputs StationaryGaussianNormalization

theorem interior_estimate (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ σ r A B : ℝ, 0 < σ → σ ≤ 2 → 2 * Real.pi * Real.exp 1 ≤ A →
      A ≤ B → B ≤ 20 * A → 0 < r → A < height r → height r < B →
      Real.sqrt A ≤ height r - A → Real.sqrt B ≤ B - height r →
      ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
        C * stationaryError σ r A B * (Real.log B) ^ m := by
  obtain ⟨C, D, hC, hD, hraw⟩ := StationaryInteriorRaw.exists_estimate m
  refine ⟨160 * C + 1024 * D, by positivity, ?_⟩
  intro σ r A B hσ hσ2 hA hAB hBA hr hAK hKB hsepA hsepB
  have hA0 : 0 < A := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hA
  have hB1 : 1 ≤ B := by
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hw : 0 ≤ (Real.log B) ^ m := pow_nonneg (Real.log_nonneg hB1) _
  have hbulk := mul_le_mul_of_nonneg_left
    (StationaryInteriorGeometry.bulk_ratio hr hσ hA0 hAB hBA hAK hKB) hC.le
  have hend := mul_le_mul_of_nonneg_left
    (StationaryInteriorGeometry.endpoint_ratio hr hσ hσ2 hA0 hAB hBA hAK hKB hsepA hsepB) hD.le
  have hbudget : C * r ^ (σ - 1 / 2) + D * height r * r ^ (σ - 1 / 2) *
      (1 / (height r - A) + 1 / (B - height r)) ≤
      (160 * C + 1024 * D) * stationaryError σ r A B := by nlinarith
  exact (hraw σ r A B hσ hσ2 hA hAB hBA hr hAK hKB).trans
    (mul_le_mul_of_nonneg_right hbudget hw)

theorem exists_estimate : ∀ m : ℕ, ∀ σ0 : ℝ, 0 < σ0 →
    ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ σ T r A B : ℝ, σ0 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < r →
        T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
          ‖stationaryIntegral m σ r A B - stationaryMain m σ r A B‖ ≤
            C * stationaryError σ r A B * (Real.log B) ^ m := by
  intro m σ0 hσ0
  obtain ⟨Co, hCo, To, hTo, hout⟩ := StationaryOutsideConsequences.uniform_resolved_estimate m σ0 hσ0
  obtain ⟨Ci, hCi, hint⟩ := interior_estimate m
  refine ⟨Co + Ci, by positivity, max To (4 * Real.pi * Real.exp 1), hTo.trans (le_max_left _ _), ?_⟩
  intro σ T r A B hσ hσ2 hT hr hA hAB hB
  have hToT : To ≤ T := (le_max_left _ _).trans hT
  have hT4 := hTo.trans hToT
  have hAe : 2 * Real.pi * Real.exp 1 ≤ A := by linarith [le_max_right To (4 * Real.pi * Real.exp 1)]
  have hA0 : 0 < A := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hBA : B ≤ 20 * A := by linarith
  have hE := StationaryEndpointGeometry.error_nonneg (σ := σ) (r := r) hA0 hAB
  have hw : 0 ≤ (Real.log B) ^ m := pow_nonneg (Real.log_nonneg hB1) _
  by_cases hcovered : ((2 * Real.pi * r ≤ A ∨ B ≤ 2 * Real.pi * r) ∨
      (|A - 2 * Real.pi * r| ≤ Real.sqrt A ∨ |B - 2 * Real.pi * r| ≤ Real.sqrt B))
  · exact (hout σ T r A B hσ hσ2 hToT hr hA hAB hB hcovered).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : Co ≤ Co + Ci) hE) hw)
  have hAK : A < height r := lt_of_not_ge (fun h => hcovered (Or.inl (Or.inl h)))
  have hKB : height r < B := lt_of_not_ge (fun h => hcovered (Or.inl (Or.inr h)))
  have hsepA : Real.sqrt A ≤ height r - A := by
    have hh := lt_of_not_ge (fun h => hcovered (Or.inr (Or.inl h)))
    rw [abs_of_neg (by simpa [height] using sub_neg.mpr hAK), neg_sub] at hh
    exact hh.le
  have hsepB : Real.sqrt B ≤ B - height r := by
    have hh := lt_of_not_ge (fun h => hcovered (Or.inr (Or.inr h)))
    rw [abs_of_pos (by simpa [height] using sub_pos.mpr hKB)] at hh
    exact hh.le
  exact (hint σ r A B (hσ0.trans_le hσ) hσ2 hAe hAB hBA hr hAK hKB hsepA hsepB).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : Ci ≤ Co + Ci) hE) hw)

end HardyNearZeros.StationaryPhaseComplete
end
end

/-! ## HardyNearZeros.TitchmarshBounded -/
section


/-!
# The Titchmarsh estimate for a bounded amplitude

The amplitude need not be continuous or differentiable. The real quotient
G / deriv F is monotone or antitone on the interval (Lean's total division).
The phase has actual first and second derivatives, including at endpoints;
the second derivative is not assumed continuous. The absolute constant 14
implies the manuscript's Vinogradov bound.
-/
noncomputable section
open MeasureTheory
namespace HardyNearZeros
open HardySupport.OscillatoryIntegral

theorem titchmarsh_second_derivative_bounded
    {a b r M : ℝ} (hab : a ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
    (F G : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv F) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t ≤ -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hquot : MonotoneOn (fun t => G t / deriv F t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / deriv F t) (Set.Icc a b)) :
    IntervalIntegrable (fun t => (G t : ℂ) *
      Complex.exp (Complex.I * (F t : ℂ))) volume a b ∧
    ‖∫ t in a..b, (G t : ℂ) * Complex.exp (Complex.I * (F t : ℂ))‖ ≤
      14 * M / Real.sqrt r := by
  simpa only [wave] using second_derivative_test_bounded_global hab hr hM
    F (deriv F) (deriv (deriv F)) G
    (fun t ht => (hF t ht).hasDerivAt)
    (fun t ht => (hF' t ht).hasDerivAt) hcurv hbound hquot

end HardyNearZeros
end
end

/-! ## HardyNearZeros.TitchmarshDifferentiable -/
section


/-!
# Titchmarsh estimate without continuous second derivatives

The phase is twice differentiable and the amplitude is differentiable.
Continuity of F'' and G' is not assumed. The full printed bounded-amplitude
case is not asserted by the weighted statements below.
-/
noncomputable section
open MeasureTheory
namespace HardyNearZeros
open HardySupport.OscillatoryIntegral

theorem titchmarsh_second_derivative_differentiable
    {a b r M : Real} (hab : a ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
    (F G : Real → Real)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt Real F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt Real (deriv F) t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt Real G t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t ≤ -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hquot : QuotientMonotoneOnPieces (deriv F) G a b) :
    IntervalIntegrable (fun t => (G t : Complex) *
      Complex.exp (Complex.I * (F t : Complex))) volume a b ∧
    ‖∫ t in a..b, (G t : Complex) * Complex.exp (Complex.I * (F t : Complex))‖ ≤
      10 * M / Real.sqrt r := by
  simpa only [wave] using second_derivative_test_differentiable hab hr hM
    F (deriv F) (deriv (deriv F)) G (deriv G)
    (fun t ht => (hF t ht).hasDerivAt)
    (fun t ht => (hF' t ht).hasDerivAt)
    (fun t ht => (hG t ht).hasDerivAt) hcurv hbound hquot

theorem titchmarsh_second_derivative_differentiable_global_quotient
    {a b r M : Real} (hab : a ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
    (F G : Real → Real)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt Real F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt Real (deriv F) t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt Real G t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t ≤ -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hquot : MonotoneOn (fun t => G t / deriv F t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / deriv F t) (Set.Icc a b)) :
    IntervalIntegrable (fun t => (G t : Complex) *
      Complex.exp (Complex.I * (F t : Complex))) volume a b ∧
    ‖∫ t in a..b, (G t : Complex) * Complex.exp (Complex.I * (F t : Complex))‖ ≤
      10 * M / Real.sqrt r := by
  exact titchmarsh_second_derivative_differentiable hab hr hM F G hF hF' hG
    hcurv hbound (quotientMonotoneOnPieces_of_monotone hquot)

/-- Unit amplitude requires only a twice-differentiable phase and curvature.
No continuity of F'' or separate quotient condition is needed. -/
theorem titchmarsh_second_derivative_unweighted
    {a b r : Real} (hab : a ≤ b) (hr : 0 < r) (F : Real → Real)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt Real F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt Real (deriv F) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t ≤ -r)) :
    IntervalIntegrable (fun t => Complex.exp (Complex.I * (F t : Complex))) volume a b ∧
      ‖∫ t in a..b, Complex.exp (Complex.I * (F t : Complex))‖ ≤ 10 / Real.sqrt r := by
  simpa only [wave] using second_derivative_test_unweighted_differentiable hab hr
    F (deriv F) (deriv (deriv F))
    (fun t ht => (hF t ht).hasDerivAt)
    (fun t ht => (hF' t ht).hasDerivAt) hcurv

end HardyNearZeros
end
end

/-! ## HardyNearZeros.TitchmarshOnPieces -/
section


/-!
# Bounded-amplitude Titchmarsh estimate allowing a stationary point

Only monotonicity of G/F' on each nonstationary closed subinterval is used.
No regularity or integrability of G is supplied as an additional premise.
The phase uses actual derivatives, including two-sided endpoint derivatives.
-/
noncomputable section
open MeasureTheory
namespace HardyNearZeros
open HardySupport.OscillatoryIntegral

theorem titchmarsh_second_derivative_on_pieces
    {a b r M : ℝ} (hab : a ≤ b) (hr : 0 < r) (hM : 0 ≤ M)
    (F G : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv F) t)
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t ≤ -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| ≤ M)
    (hquot : QuotientMonotoneOnPieces (deriv F) G a b) :
    IntervalIntegrable (fun t => (G t : ℂ) *
      Complex.exp (Complex.I * (F t : ℂ))) volume a b ∧
    ‖∫ t in a..b, (G t : ℂ) * Complex.exp (Complex.I * (F t : ℂ))‖ ≤
      14 * M / Real.sqrt r := by
  have hd := fun t ht => (hF' t ht).hasDerivAt
  have hi := intervalIntegrable_amplitude_on_pieces hab hr
    (deriv F) (deriv (deriv F)) G hd hcurv hbound hquot
  simpa only [wave] using second_derivative_test_bounded hab hr hM
    F (deriv F) (deriv (deriv F)) G
    (fun t ht => (hF t ht).hasDerivAt) hd hi hcurv hbound hquot

end HardyNearZeros
end
end

/-! ## HardyNearZeros.TitchmarshSecondDerivative -/
section


/-!
# Smooth version of manuscript Lemma 3.1 (Titchmarsh Lemma 4.5)

Revision 10. UNCOMPILED SOURCE. The statement uses actual derivatives,
not abstract functions unconstrained to be derivatives. Regularity is stronger
than the printed prose: continuous F'' and G' are required. Thus this file is
NOT a claim to have formalised the printed lemma in its weakest generality.
No GRH, analytic package, or oscillatory estimate is assumed.
-/

noncomputable section
open MeasureTheory
namespace HardyNearZeros
open HardySupport.OscillatoryIntegral

/-- A fully explicit smooth Titchmarsh second derivative estimate.
The quotient monotonicity is only needed off the stationary points. -/
theorem titchmarsh_second_derivative_smooth
    {a b r M : Real} (hab : a <= b) (hr : 0 < r) (hM : 0 <= M)
    (F G : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt Real F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt Real (deriv F) t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt Real G t)
    (hcF'' : ContinuousOn (deriv (deriv F)) (Set.Icc a b))
    (hcG' : ContinuousOn (deriv G) (Set.Icc a b))
    (hcurv : (∀ t ∈ Set.Icc a b, r <= deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : QuotientMonotoneOnPieces (deriv F) G a b) :
    IntervalIntegrable (fun t => (G t : Complex) *
      Complex.exp (Complex.I * (F t : Complex))) volume a b ∧
    norm (∫ t in a..b, (G t : Complex) *
      Complex.exp (Complex.I * (F t : Complex))) <= 10 * M / Real.sqrt r := by
  simpa only [wave] using second_derivative_test_smooth hab hr hM
    F (deriv F) (deriv (deriv F)) G (deriv G)
    (fun t ht => (hF t ht).hasDerivAt)
    (fun t ht => (hF' t ht).hasDerivAt)
    (fun t ht => (hG t ht).hasDerivAt)
    hcF'' hcG' hcurv hbound hquot

/-- Version with the manuscript's globally monotone quotient. The smoothness
qualification is unchanged and visible in the statement. -/
theorem titchmarsh_second_derivative_smooth_global_quotient
    {a b r M : Real} (hab : a <= b) (hr : 0 < r) (hM : 0 <= M)
    (F G : Real -> Real)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt Real F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt Real (deriv F) t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt Real G t)
    (hcF'' : ContinuousOn (deriv (deriv F)) (Set.Icc a b))
    (hcG' : ContinuousOn (deriv G) (Set.Icc a b))
    (hcurv : (∀ t ∈ Set.Icc a b, r <= deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t <= -r))
    (hbound : ∀ t ∈ Set.Icc a b, |G t| <= M)
    (hquot : MonotoneOn (fun t => G t / deriv F t) (Set.Icc a b) ∨
      AntitoneOn (fun t => G t / deriv F t) (Set.Icc a b)) :
    IntervalIntegrable (fun t => (G t : Complex) *
      Complex.exp (Complex.I * (F t : Complex))) volume a b ∧
    norm (∫ t in a..b, (G t : Complex) *
      Complex.exp (Complex.I * (F t : Complex))) <= 10 * M / Real.sqrt r := by
  exact titchmarsh_second_derivative_smooth hab hr hM F G hF hF' hG
    hcF'' hcG' hcurv hbound (quotientMonotoneOnPieces_of_monotone hquot)

/-- Smooth unit-amplitude corollary. Quotient monotonicity is derived from
curvature, so an interior stationary point is allowed. -/
theorem titchmarsh_second_derivative_unweighted_smooth
    {a b r : Real} (hab : a ≤ b) (hr : 0 < r)
    (F : Real → Real)
    (hF : ∀ t ∈ Set.Icc a b, DifferentiableAt Real F t)
    (hF' : ∀ t ∈ Set.Icc a b, DifferentiableAt Real (deriv F) t)
    (hcF'' : ContinuousOn (deriv (deriv F)) (Set.Icc a b))
    (hcurv : (∀ t ∈ Set.Icc a b, r ≤ deriv (deriv F) t) ∨
      (∀ t ∈ Set.Icc a b, deriv (deriv F) t ≤ -r)) :
    IntervalIntegrable (fun t => Complex.exp (Complex.I * (F t : Complex))) volume a b ∧
      ‖∫ t in a..b, Complex.exp (Complex.I * (F t : Complex))‖ ≤ 10 / Real.sqrt r := by
  simpa only [wave] using second_derivative_test_unweighted hab hr
    F (deriv F) (deriv (deriv F))
    (fun t ht => (hF t ht).hasDerivAt)
    (fun t ht => (hF' t ht).hasDerivAt) hcF'' hcurv

end HardyNearZeros
end
end
