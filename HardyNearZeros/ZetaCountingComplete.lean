import HardyNearZeros.LandauReflectedSeries
import HardyNearZeros.LandauSampleRectangle
import HardyNearZeros.StationaryPhysicalNormalization

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ZetaCountingSeries -/
section


/-! Bounded integrated logarithmic derivatives on Re(s)=2, in either
vertical direction. This supplies both vertical Dirichlet-series terms
in the zero-counting contour, with no zero-counting assumption. -/
noncomputable section
namespace HardyNearZeros.ZetaCountingSeries
open MeasureTheory DirichletInterchange
open HardySupport.OscillatoryIntegral

def integral (η A B : ℝ) : ℂ :=
  ∫ t in A..B, negativeZetaLogDerivative (verticalPoint 2 (η * t))
def kernelTerm (η A B : ℝ) (n : ℕ) : ℂ :=
  LandauReflectedSeries.coefficient n *
    HardySupport.ExponentialKernel.kernel (-η * Real.log (n : ℝ)) A B

theorem integrable (η A B : ℝ) : IntervalIntegrable
    (fun t => negativeZetaLogDerivative (verticalPoint 2 (η * t))) volume A B := by
  have hh := intervalIntegrable_mul_negativeZetaLogDerivative
    (sigma := 2) (A := A) (B := B) (y := fun t => η * t) (G := fun _ => 1)
    (by norm_num : (1 : ℝ) < 2) (continuous_const.mul continuous_id) intervalIntegrable_const
  simpa only [one_mul] using hh

theorem phase_eq (η : ℝ) (n : ℕ) (t : ℝ) :
    affinePhase η n t = wave (fun u => (-η * Real.log (n : ℝ)) * u) t := by
  unfold affinePhase wave
  congr 1
  push_cast
  ring

theorem hasSum_kernelTerms (η A B : ℝ) : HasSum (kernelTerm η A B) (integral η A B) := by
  have hh := hasSum_mangoldt_affine_integrals (sigma := 2) (A := A) (B := B) (G := fun _ => 1)
    (by norm_num : (1 : ℝ) < 2) 0 η (intervalIntegrable_const)
  change HasSum (fun n => kernelTerm η A B n) (integral η A B)
  simpa only [kernelTerm, integral, LandauReflectedSeries.coefficient,
    verticalPoint, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, add_zero,
    one_mul, zero_add, phase_eq, HardySupport.ExponentialKernel.kernel] using hh

theorem kernelTerm_bound {η : ℝ} (hη : |η| = 1) (A B : ℝ) (n : ℕ) :
    ‖kernelTerm η A B n‖ ≤ (2 / Real.log 2) * ‖LandauReflectedSeries.coefficient n‖ := by
  by_cases hn0 : n = 0
  · subst n
    simp [kernelTerm, LandauReflectedSeries.coefficient]
  by_cases hn1 : n = 1
  · subst n
    simp [kernelTerm, LandauReflectedSeries.coefficient, LSeries.term_of_ne_zero, mangoldtCoefficient]
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn
  have hf : |(-η) * Real.log (n : ℝ)| = Real.log (n : ℝ) := by
    rw [abs_mul, abs_neg, hη, one_mul, abs_of_pos (hl2.trans_le hln)]
  have hfn : -η * Real.log (n : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at hf
    linarith
  have hh := HardySupport.ExponentialKernel.norm_kernel_le_inv hfn A B
  rw [hf] at hh
  have hk := hh.trans (div_le_div_of_nonneg_left (by norm_num) hl2 hln)
  rw [kernelTerm, norm_mul]
  exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans_eq (by ring)

theorem bound {η : ℝ} (hη : |η| = 1) (A B : ℝ) :
    ‖integral η A B‖ ≤ 2 * mangoldtDirichletMass 2 / Real.log 2 := by
  have hh := tsum_of_norm_bounded
    (LandauReflectedSeries.coefficient_mass.1.mul_left (2 / Real.log 2)).hasSum
    (kernelTerm_bound hη A B)
  rw [(hasSum_kernelTerms η A B).tsum_eq, tsum_mul_left,
    LandauReflectedSeries.coefficient_mass.2] at hh
  exact hh.trans_eq (by ring)

theorem reflected_bound (A B : ℝ) :
    ‖LandauReflectedSeries.integral 1 A B‖ ≤ 2 * mangoldtDirichletMass 2 / Real.log 2 := by
  have he : LandauReflectedSeries.integral 1 A B = integral (-1) A B := by
    unfold LandauReflectedSeries.integral integral LandauReflectedSeries.power
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
    congr 1
    funext t
    congr 1
    dsimp [LandauLeftCorrection.reflected, verticalPoint]
    push_cast
    ring
  rw [he]
  exact bound (by norm_num : |(-1 : ℝ)| = 1) A B

end HardyNearZeros.ZetaCountingSeries
end
end

/-! ## HardyNearZeros.ZetaCountingLeft -/
section




/-! The main logarithmic integral on the left side of the zero-counting
rectangle, with an O(log T) remainder. No zero-counting theorem is used. -/
noncomputable section
namespace HardyNearZeros.ZetaCountingLeft
open Set MeasureTheory DirichletInterchange

def amplitude (t : ℝ) : ℝ := Real.log t - Real.log (2 * Real.pi)
def primitive (t : ℝ) : ℝ := t * amplitude t - t

theorem amplitude_continuousOn {A B : ℝ} (hA : 0 < A) : ContinuousOn amplitude (Icc A B) := by
  intro t ht
  exact ((Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)).sub continuousAt_const).continuousWithinAt

theorem primitive_derivative {t : ℝ} (ht : 0 < t) : HasDerivAt primitive (amplitude t) t := by
  have hh := ((hasDerivAt_id t).mul
    ((Real.hasDerivAt_log ht.ne').sub_const (Real.log (2 * Real.pi)))).sub (hasDerivAt_id t)
  simpa [primitive, amplitude, mul_inv_cancel₀ ht.ne'] using hh

theorem amplitude_integral {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (∫ t in A..B, (amplitude t : ℂ)) = ((primitive B - primitive A : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_ofReal]
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hAB] at ht
    exact primitive_derivative (hA.trans_le ht.1)
  · exact (amplitude_continuousOn hA).intervalIntegrable_of_Icc hAB

theorem primitive_main {t : ℝ} (ht : 0 < t) :
    primitive t / (2 * Real.pi) = ClassicalInputs.zeroCountingMain t := by
  unfold primitive amplitude ClassicalInputs.zeroCountingMain
  rw [Real.log_div ht.ne' (by positivity)]
  ring

theorem reflected_integrable (A B : ℝ) : IntervalIntegrable
    (fun t => negativeZetaLogDerivative (LandauLeftCorrection.reflected t)) volume A B := by
  have he : (fun t => negativeZetaLogDerivative (LandauLeftCorrection.reflected t)) =
      (fun t => negativeZetaLogDerivative (verticalPoint 2 ((-1) * t))) := by
    funext t
    congr 1
    dsimp [LandauLeftCorrection.reflected, verticalPoint]
    push_cast
    ring
  rw [he]
  exact ZetaCountingSeries.integrable (-1) A B

theorem error_integrable {T : ℝ} (hT : 4 ≤ T) :
    IntervalIntegrable (LandauLeftIntegral.error 1) volume 4 T := by
  have hi := LandauLeftIntegral.integrable (x := 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hT
  have hr := reflected_integrable 4 T
  have hl : IntervalIntegrable (fun t => (amplitude t : ℂ)) volume 4 T :=
    (Complex.continuous_ofReal.comp_continuousOn (amplitude_continuousOn (by norm_num))).intervalIntegrable_of_Icc hT
  change IntervalIntegrable (fun t => LandauLeftIntegral.error 1 t) volume 4 T
  simpa only [LandauLeftIntegral.error, LandauReflectedSeries.power, Complex.ofReal_one,
    Complex.one_cpow, one_mul, HardySupport.LandauLogIntegral.amplitude, amplitude] using (hi.sub hr).add hl

theorem error_bound {T : ℝ} (hT : 4 ≤ T) :
    ‖∫ t in (4 : ℝ)..T, LandauLeftIntegral.error 1 t‖ ≤ 5 * Real.log T := by
  have hi := error_integrable hT
  have hc : IntervalIntegrable (fun t : ℝ => 5 * (1 / t)) volume 4 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => by linarith [ht.1]))
  have hm := intervalIntegral.integral_mono_on (μ := volume) hT hi.norm hc (fun t ht => by
    rw [LandauLeftIntegral.error_eq (by linarith [ht.1] : 0 < t)]
    simp only [LandauReflectedSeries.power, Complex.ofReal_one, Complex.one_cpow, one_mul]
    exact (LandauLeftCorrection.correction_error ht.1).trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos (by norm_num) (by linarith)] at hm
  have hl := Real.log_le_log (by positivity : 0 < T / 4) (by linarith : T / 4 ≤ T)
  exact (intervalIntegral.norm_integral_le_integral_norm hT).trans
    (hm.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))

theorem bulk_residual_bound {T : ℝ} (hT : 4 ≤ T) :
    ‖LandauLeftIntegral.integral 1 4 T + ((primitive T - primitive 4 : ℝ) : ℂ)‖ ≤
      2 * mangoldtDirichletMass 2 / Real.log 2 + 5 * Real.log T := by
  have hi := LandauLeftIntegral.integrable (x := 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hT
  have hr := reflected_integrable 4 T
  have hl : IntervalIntegrable (fun t => (amplitude t : ℂ)) volume 4 T :=
    (Complex.continuous_ofReal.comp_continuousOn (amplitude_continuousOn (by norm_num))).intervalIntegrable_of_Icc hT
  have he : (∫ t in (4 : ℝ)..T, LandauLeftIntegral.error 1 t) =
      LandauLeftIntegral.integral 1 4 T - LandauReflectedSeries.integral 1 4 T +
        ((primitive T - primitive 4 : ℝ) : ℂ) := by
    have hh := intervalIntegral.integral_add (hi.sub hr) hl
    rw [intervalIntegral.integral_sub hi hr, amplitude_integral (by norm_num) hT] at hh
    simpa only [LandauLeftIntegral.error, LandauReflectedSeries.integral, LandauReflectedSeries.power,
      Complex.ofReal_one, Complex.one_cpow, one_mul, HardySupport.LandauLogIntegral.amplitude,
      amplitude, LandauLeftIntegral.integral] using hh
  have heq : LandauLeftIntegral.integral 1 4 T + ((primitive T - primitive 4 : ℝ) : ℂ) =
      LandauReflectedSeries.integral 1 4 T + ∫ t in (4 : ℝ)..T, LandauLeftIntegral.error 1 t := by
    rw [he]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (ZetaCountingSeries.reflected_bound 4 T) (error_bound hT))

theorem exists_residual_bound {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      ‖LandauLeftIntegral.integral 1 A T + ((primitive T - primitive A : ℝ) : ℂ)‖ ≤ C * Real.log T := by
  let K : ℝ := ‖LandauLeftIntegral.integral 1 A 4 + ((primitive 4 - primitive A : ℝ) : ℂ)‖
  let R : ℝ := 2 * mangoldtDirichletMass 2 / Real.log 2
  have hK : 0 ≤ K := norm_nonneg _
  have hR : 0 ≤ R := div_nonneg (mul_nonneg (by norm_num) ZetaRightDecay.mass_two_nonneg)
    (Real.log_nonneg (by norm_num))
  refine ⟨K + R + 5, by positivity, ?_⟩
  intro T hT
  have hiA := LandauLeftIntegral.integrable (x := 1) (by norm_num : (0 : ℝ) < 1)
    hA.1 (by linarith [hA.2] : A ≤ 4)
  have hiT := LandauLeftIntegral.integrable (x := 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hT
  have he : LandauLeftIntegral.integral 1 A T + ((primitive T - primitive A : ℝ) : ℂ) =
      (LandauLeftIntegral.integral 1 A 4 + ((primitive 4 - primitive A : ℝ) : ℂ)) +
      (LandauLeftIntegral.integral 1 4 T + ((primitive T - primitive 4 : ℝ) : ℂ)) := by
    rw [show LandauLeftIntegral.integral 1 A T = LandauLeftIntegral.integral 1 A 4 +
      LandauLeftIntegral.integral 1 4 T from
      (intervalIntegral.integral_add_adjacent_intervals hiA hiT).symm]
    push_cast
    ring
  rw [he]
  have hh := (norm_add_le
    (LandauLeftIntegral.integral 1 A 4 + ((primitive 4 - primitive A : ℝ) : ℂ))
    (LandauLeftIntegral.integral 1 4 T + ((primitive T - primitive 4 : ℝ) : ℂ))).trans
    (add_le_add (le_refl K) (bulk_residual_bound hT))
  have hl := HardySupport.LandauLogIntegral.log_height hT
  have hm := mul_le_mul_of_nonneg_left hl (add_nonneg hK hR)
  change _ ≤ K + (R + 5 * Real.log T) at hh
  nlinarith

end HardyNearZeros.ZetaCountingLeft
end
end

/-! ## HardyNearZeros.ZetaCountingEndpoint -/
section



/-! Restore the original zero-counting endpoint using the proved local
multiplicity count and the derivative of the explicit logarithmic main term. -/
noncomputable section
namespace HardyNearZeros.ZetaCountingEndpoint
open Set

theorem size_split {A B C : ℝ} (hAB : A ≤ B) (hBC : B ≤ C)
    (Z : ComplexZeroSample A C) (hZ : Z.IsComplete)
    (U : ComplexZeroSample A B) (hU : U.IsComplete)
    (V : ComplexZeroSample B C) (hV : V.IsComplete) :
    (Z.size : ℝ) = (U.size : ℝ) + (V.size : ℝ) := by
  simpa using ZeroWindowSplit.sample_sum_split hAB hBC Z hZ U hU V hV (fun _ => (1 : ℝ))

theorem exists_size_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ T U : ℝ,
    4 ≤ T → |U - T| ≤ 1 / 2 →
      ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      ∀ W : ComplexZeroSample 0 U, W.IsComplete →
        |(Z.size : ℝ) - (W.size : ℝ)| ≤ C * Real.log T := by
  obtain ⟨C, hC, hcount⟩ := ZetaLocalZeroCount.exists_sample_size_bound
  refine ⟨C, hC, ?_⟩
  intro T U hT hUT Z hZ W hW
  have hTabs : 4 ≤ |T| := by rwa [abs_of_nonneg (by linarith : 0 ≤ T)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hUT
  by_cases hTU : T ≤ U
  · let V := canonicalComplexZeroSample T U
    have hV : V.IsComplete := canonicalComplexZeroSample_complete T U
    have hs := size_split (by linarith : 0 ≤ T) hTU W hW Z hZ V hV
    have hh := hcount T hTabs T U (by linarith) (by linarith) V hV
    rw [abs_of_nonneg (by linarith : 0 ≤ T)] at hh
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) V.size], by linarith [Nat.cast_nonneg (α := ℝ) V.size]⟩
  · let V := canonicalComplexZeroSample U T
    have hV : V.IsComplete := canonicalComplexZeroSample_complete U T
    have hs := size_split (by linarith : 0 ≤ U) (le_of_not_ge hTU) Z hZ W hW V hV
    have hh := hcount T hTabs U T (by linarith) (by linarith) V hV
    rw [abs_of_nonneg (by linarith : 0 ≤ T)] at hh
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) V.size], by linarith [Nat.cast_nonneg (α := ℝ) V.size]⟩

theorem main_difference_bound {T U : ℝ} (hT : 5 ≤ T) (hUT : |U - T| ≤ 1 / 2) :
    |ClassicalInputs.zeroCountingMain U - ClassicalInputs.zeroCountingMain T| ≤
      (2 + |Real.log (2 * Real.pi)|) * Real.log T := by
  let K : ℝ := 2 + |Real.log (2 * Real.pi)|
  have hK : 0 < K := by dsimp [K]; positivity
  have hlog := HardySupport.LandauLogIntegral.log_height (by linarith : 4 ≤ T)
  have hU4 : 4 ≤ U := by linarith [(abs_le.mp hUT).1]
  have hU2 : U ≤ 2 * T := by linarith [(abs_le.mp hUT).2]
  have hb : ∀ t ∈ Icc (4 : ℝ) (2 * T), ‖ZetaCountingLeft.amplitude t‖ ≤ K * Real.log T := by
    intro t ht
    have hh := HardySupport.LandauLogIntegral.amplitude_bound (2 * Real.pi)
      (by linarith : 4 ≤ 2 * T) ht
    have hl := LandauErrorComparison.log_doubled_bound (by linarith : 2 ≤ T)
      (by linarith : 0 < 2 * T) (le_rfl : 2 * T ≤ 2 * T)
    have hm := mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log (2 * Real.pi)))
    change |ZetaCountingLeft.amplitude t| ≤ _
    change |ZetaCountingLeft.amplitude t| ≤ _ at hh
    dsimp [K]
    nlinarith
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ZetaCountingLeft.primitive) (f' := ZetaCountingLeft.amplitude)
    (fun t (ht : t ∈ Icc (4 : ℝ) (2 * T)) =>
      (ZetaCountingLeft.primitive_derivative (by linarith [ht.1] : 0 < t)).hasDerivWithinAt)
    hb (convex_Icc 4 (2 * T)) (show T ∈ Icc (4 : ℝ) (2 * T) by constructor <;> linarith)
    (show U ∈ Icc (4 : ℝ) (2 * T) from ⟨hU4, hU2⟩)
  simp only [Real.norm_eq_abs] at hh
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he : ClassicalInputs.zeroCountingMain U - ClassicalInputs.zeroCountingMain T =
      (ZetaCountingLeft.primitive U - ZetaCountingLeft.primitive T) / (2 * Real.pi) := by
    rw [← ZetaCountingLeft.primitive_main (by linarith : 0 < U),
      ← ZetaCountingLeft.primitive_main (by linarith : 0 < T)]
    ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hraw : |ZetaCountingLeft.primitive U - ZetaCountingLeft.primitive T| ≤ K * Real.log T :=
    hh.trans ((mul_le_mul_of_nonneg_left (hUT.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (mul_nonneg hK.le (by linarith : 0 ≤ Real.log T))).trans_eq (mul_one _))
  exact (div_le_self (abs_nonneg _) hp).trans hraw

end HardyNearZeros.ZetaCountingEndpoint
end
end

/-! ## HardyNearZeros.ZetaCountingRectangle -/
section



/-! The exact count in a zero-free-boundary rectangle, and its error after
subtracting the logarithmic main integral. No global zero count is assumed. -/
noncomputable section
namespace HardyNearZeros.ZetaCountingRectangle
open Set MeasureTheory DirichletInterchange
open HardySupport.HorizontalPoleIntegral
open LandauHorizontalIntegral

theorem scalar_norm_le_one : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])

theorem complex_scalar_norm_le_one : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ ≤ 1 := by
  simp only [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  exact (inv_le_one₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])

theorem count_formula {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hlow : ∀ σ : ℝ, riemannZeta (point σ A) ≠ 0)
    (hhigh : ∀ σ : ℝ, riemannZeta (point σ T) ≠ 0)
    (Z : ComplexZeroSample A T) (hZ : Z.IsComplete) :
    (Z.size : ℂ) = LandauRightVertical.normalizedIntegral 2 1 A T +
      LandauRectangleBridge.otherSides 1 (-1) 2 A T := by
  have hboundary := ZetaGoodHeights.boundary_nonvanishing (a := -1) (b := 2)
    (by norm_num) (by norm_num) hA
    (fun _ hz => LandauSampleRectangle.zero_ordinate_ne hlow hz)
    (fun _ hz => LandauSampleRectangle.zero_ordinate_ne hhigh hz)
  have hh := LandauRectangleBridge.zeroSum_eq_right_add_otherSides
    (a := -1) (b := 2) (c := A) (d := T) (x := 1)
    (by norm_num) hAT (by norm_num) (LandauSampleRectangle.one_not_mem hA) hboundary
  rw [LandauSampleRectangle.zeroSum_eq_sample (by norm_num : (1 : ℝ) < 2) hA hlow 1 Z hZ] at hh
  simpa using hh

theorem right_bound (A T : ℝ) :
    ‖LandauRightVertical.normalizedIntegral 2 1 A T‖ ≤
      2 * mangoldtDirichletMass 2 / Real.log 2 := by
  have he : LandauRightVertical.verticalIntegral 2 1 A T = -ZetaCountingSeries.integral 1 A T := by
    simp [LandauRightVertical.verticalIntegral, ZetaCountingSeries.integral,
      negativeZetaLogDerivative, neg_div, intervalIntegral.integral_neg]
  rw [LandauRightVertical.normalizedIntegral, norm_mul, he, norm_neg]
  exact (mul_le_mul_of_nonneg_right scalar_norm_le_one (norm_nonneg _)).trans
    (by simpa only [one_mul] using ZetaCountingSeries.bound (by norm_num : |(1 : ℝ)| = 1) A T)

theorem residual_bound {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hlow : ∀ σ : ℝ, riemannZeta (point σ A) ≠ 0)
    (hhigh : ∀ σ : ℝ, riemannZeta (point σ T) ≠ 0)
    (Z : ComplexZeroSample A T) (hZ : Z.IsComplete) :
    |(Z.size : ℝ) - (ClassicalInputs.zeroCountingMain T - ClassicalInputs.zeroCountingMain A)| ≤
      2 * mangoldtDirichletMass 2 / Real.log 2 + ‖horizontal 1 2 A‖ + ‖horizontal 1 2 T‖ +
        ‖LandauLeftIntegral.integral 1 A T +
          ((ZetaCountingLeft.primitive T - ZetaCountingLeft.primitive A : ℝ) : ℂ)‖ := by
  have he := count_formula hA hAT hlow hhigh Z hZ
  let r : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let q : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹
  let P : ℂ := ((ZetaCountingLeft.primitive T - ZetaCountingLeft.primitive A : ℝ) : ℂ)
  have hi : q * Complex.I = r := by
    dsimp [q, r]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  have hmain : ((ClassicalInputs.zeroCountingMain T - ClassicalInputs.zeroCountingMain A : ℝ) : ℂ) = r * P := by
    rw [← ZetaCountingLeft.primitive_main (hA.trans_le hAT), ← ZetaCountingLeft.primitive_main hA]
    dsimp [r, P]
    push_cast
    ring
  have hres : (Z.size : ℂ) - r * P = LandauRightVertical.normalizedIntegral 2 1 A T +
      q * (horizontal 1 2 A - horizontal 1 2 T) - r * (LandauLeftIntegral.integral 1 A T + P) := by
    rw [he]
    change _ + q * (horizontal 1 2 A - horizontal 1 2 T -
      Complex.I * LandauLeftIntegral.integral 1 A T) - r * P = _
    calc
      _ = LandauRightVertical.normalizedIntegral 2 1 A T + q * (horizontal 1 2 A - horizontal 1 2 T) -
          (q * Complex.I) * LandauLeftIntegral.integral 1 A T - r * P := by ring
      _ = _ := by rw [hi]; ring
  have hnq : ‖q * (horizontal 1 2 A - horizontal 1 2 T)‖ ≤ ‖horizontal 1 2 A‖ + ‖horizontal 1 2 T‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right complex_scalar_norm_le_one (norm_nonneg _)).trans
      (by simpa only [one_mul] using norm_sub_le (horizontal 1 2 A) (horizontal 1 2 T))
  have hnr : ‖r * (LandauLeftIntegral.integral 1 A T + P)‖ ≤ ‖LandauLeftIntegral.integral 1 A T + P‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right scalar_norm_le_one (norm_nonneg _)).trans_eq (one_mul _)
  have hh' : ‖(Z.size : ℂ) - r * P‖ ≤ ‖LandauRightVertical.normalizedIntegral 2 1 A T‖ +
      ‖q * (horizontal 1 2 A - horizontal 1 2 T)‖ + ‖r * (LandauLeftIntegral.integral 1 A T + P)‖ := by
    rw [hres]
    exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hb := hh'.trans (add_le_add (add_le_add (right_bound A T) hnq) hnr)
  rw [← hmain] at hb
  have hc : (Z.size : ℂ) - ((ClassicalInputs.zeroCountingMain T - ClassicalInputs.zeroCountingMain A : ℝ) : ℂ) =
      (((Z.size : ℝ) - (ClassicalInputs.zeroCountingMain T - ClassicalInputs.zeroCountingMain A) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb.trans_eq (by dsimp [P]; ring)

end HardyNearZeros.ZetaCountingRectangle
end
end

/-! ## HardyNearZeros.ZetaCountingHeight -/
section



/-! Riemann--von Mangoldt at a suitable nearby height. The height is
chosen before the complete zero sample. -/
noncomputable section
namespace HardyNearZeros.ZetaCountingHeight
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open LandauHorizontalIntegral

theorem exists_selected_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ U ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      ∀ W : ComplexZeroSample 0 U, W.IsComplete →
        |(W.size : ℝ) - ClassicalInputs.zeroCountingMain U| ≤ C * Real.log T := by
  obtain ⟨A, hA', hlow⟩ := ZetaGoodHeights.exists_horizontal_nonvanishing
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hA : A ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hA'.1], by linarith [hA'.2]⟩
  obtain ⟨L, hL, hleft⟩ := ZetaCountingLeft.exists_residual_bound hA
  obtain ⟨H, hH, hheight⟩ := LandauHorizontalBounds.exists_integral_height
  let V0 := canonicalComplexZeroSample 0 A
  let R : ℝ := 2 * mangoldtDirichletMass 2 / Real.log 2
  let B : ℝ := ‖horizontal 1 2 A‖
  let D : ℝ := |(V0.size : ℝ) - ClassicalInputs.zeroCountingMain A|
  let C : ℝ := R + B + H + 2 * L + D + 1
  have hR : 0 ≤ R := div_nonneg (mul_nonneg (by norm_num) ZetaRightDecay.mass_two_nonneg)
    (Real.log_nonneg (by norm_num))
  have hB : 0 ≤ B := norm_nonneg _
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T hT
  obtain ⟨U, hU, hhigh, htop⟩ := hheight T hT
  have hU4 : 4 ≤ U := by linarith [hU.1]
  have hAU : A ≤ U := by linarith [hA.2]
  have hUT : U ≤ 2 * T := by linarith [hU.2]
  have hlU := LandauErrorComparison.log_doubled_bound (by linarith : 2 ≤ T)
    (by linarith : 0 < U) hUT
  have hlog := HardySupport.LandauLogIntegral.log_height (by linarith : 4 ≤ T)
  have htop' : ‖horizontal 1 2 U‖ ≤ H * Real.log T := by
    have hh := intervalIntegral.norm_integral_le_integral_norm
      (f := fun σ : ℝ => logDeriv riemannZeta (point σ U)) (μ := volume)
      (by norm_num : (-1 : ℝ) ≤ 2)
    have hh' : ‖horizontal 1 2 U‖ ≤ ∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ U)‖ := by
      simpa [horizontal, LandauRectangleBridge.integrand, logDeriv, Pi.div_apply] using hh
    exact hh'.trans htop
  refine ⟨U, hU, ?_⟩
  intro W hW
  let V := canonicalComplexZeroSample A U
  have hV : V.IsComplete := canonicalComplexZeroSample_complete A U
  have hV0 : V0.IsComplete := canonicalComplexZeroSample_complete 0 A
  have hs := ZetaCountingEndpoint.size_split hA.1.le hAU W hW V0 hV0 V hV
  have hr := ZetaCountingRectangle.residual_bound hA.1 hAU hlow hhigh V hV
  have hl := (hleft U hU4).trans (mul_le_mul_of_nonneg_left hlU hL.le)
  have hcount : |(W.size : ℝ) - ClassicalInputs.zeroCountingMain U| ≤
      |(V.size : ℝ) - (ClassicalInputs.zeroCountingMain U - ClassicalInputs.zeroCountingMain A)| + D := by
    have he : (W.size : ℝ) - ClassicalInputs.zeroCountingMain U =
        ((V.size : ℝ) - (ClassicalInputs.zeroCountingMain U - ClassicalInputs.zeroCountingMain A)) +
        ((V0.size : ℝ) - ClassicalInputs.zeroCountingMain A) := by linarith
    rw [he]
    exact abs_add_le _ _
  have hh := hcount.trans (add_le_add_right (hr.trans (add_le_add
    (add_le_add_left htop' (R + B)) hl)) D)
  have hm := mul_le_mul_of_nonneg_left hlog (add_nonneg (add_nonneg hR hB) hD)
  change _ ≤ R + B + H * Real.log T + L * (2 * Real.log T) + D at hh
  dsimp [C]
  nlinarith

end HardyNearZeros.ZetaCountingHeight
end
end

/-! ## HardyNearZeros.ZetaCountingComplete -/
section


/-! The full Riemann--von Mangoldt estimate for every T>=2 and every
complete actual sample, with one absolute constant. -/
noncomputable section
namespace HardyNearZeros.ZetaCountingComplete
open Set

theorem large_height : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      |(Z.size : ℝ) - ClassicalInputs.zeroCountingMain T| ≤ C * Real.log (2 * T) := by
  obtain ⟨H, hH, hheight⟩ := ZetaCountingHeight.exists_selected_bound
  obtain ⟨E, hE, hendpoint⟩ := ZetaCountingEndpoint.exists_size_difference_bound
  let K : ℝ := 2 + |Real.log (2 * Real.pi)|
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨E + H + K, by positivity, ?_⟩
  intro T hT Z hZ
  obtain ⟨U, hU, hbound⟩ := hheight T hT
  have hnear : |U - T| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hU.1], by linarith [hU.2]⟩
  let W := canonicalComplexZeroSample 0 U
  have hW : W.IsComplete := canonicalComplexZeroSample_complete 0 U
  have hd := hendpoint T U (by linarith) hnear Z hZ W hW
  have hh := hbound W hW
  have hm := ZetaCountingEndpoint.main_difference_bound hT hnear
  have he : (Z.size : ℝ) - ClassicalInputs.zeroCountingMain T =
      ((Z.size : ℝ) - (W.size : ℝ)) + ((W.size : ℝ) - ClassicalInputs.zeroCountingMain U) +
      (ClassicalInputs.zeroCountingMain U - ClassicalInputs.zeroCountingMain T) := by ring
  rw [he]
  have hr := ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans
    (add_le_add (add_le_add hd hh) hm)
  have hl : Real.log T ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
  exact hr.trans ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ E + H + K)).trans_eq' (by dsimp [K]; ring))

theorem main_continuousOn : ContinuousOn ClassicalInputs.zeroCountingMain (Icc (2 : ℝ) 5) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hc : ContinuousAt (fun u : ℝ => u / (2 * Real.pi)) t := continuousAt_id.div_const _
  have hn : t / (2 * Real.pi) ≠ 0 := ne_of_gt (by positivity)
  have hl : ContinuousAt (fun u : ℝ => Real.log (u / (2 * Real.pi))) t :=
    (Real.continuousAt_log hn).comp (f := fun u : ℝ => u / (2 * Real.pi)) hc
  change ContinuousWithinAt (fun u : ℝ => u / (2 * Real.pi) * Real.log (u / (2 * Real.pi)) -
    u / (2 * Real.pi)) (Icc (2 : ℝ) 5) t
  exact ((hc.mul hl).sub hc).continuousWithinAt

theorem bounded_height : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → T ≤ 5 →
    ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      |(Z.size : ℝ) - ClassicalInputs.zeroCountingMain T| ≤ C * Real.log (2 * T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn main_continuousOn
  let N : ℝ := (canonicalComplexZeroSample 0 5).size
  let B : ℝ := N + |M| + 1
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hB : 0 < B := by dsimp [B]; positivity
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨B / Real.log 4, div_pos hB hl4, ?_⟩
  intro T hT hT5 Z hZ
  have hs : (Z.size : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast LandauBoundedHeight.sample_size_le hT5 Z hZ
  have hm := hM T ⟨hT, hT5⟩
  rw [Real.norm_eq_abs] at hm
  have hr : |(Z.size : ℝ) - ClassicalInputs.zeroCountingMain T| ≤ B := by
    have hh := norm_sub_le (Z.size : ℝ) (ClassicalInputs.zeroCountingMain T)
    simp only [Real.norm_eq_abs] at hh
    rw [abs_of_nonneg (show 0 ≤ (Z.size : ℝ) from Nat.cast_nonneg Z.size)] at hh
    dsimp [B]
    linarith [le_abs_self M]
  have hl : Real.log 4 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hl (div_pos hB hl4).le
  have he : B / Real.log 4 * Real.log 4 = B := by field_simp
  rw [he] at hh
  exact hr.trans hh

theorem riemann_von_mangoldt : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ Z : ComplexZeroSample 0 T, Z.IsComplete →
      |(Z.size : ℝ) - ClassicalInputs.zeroCountingMain T| ≤ C * Real.log (2 * T) := by
  obtain ⟨B, hB, hsmall⟩ := bounded_height
  obtain ⟨L, hL, hlarge⟩ := large_height
  refine ⟨B + L, by positivity, ?_⟩
  intro T hT Z hZ
  have hl : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  by_cases hT5 : 5 ≤ T
  · exact (hlarge T hT5 Z hZ).trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ B + L) hl)
  · exact (hsmall T hT (le_of_not_ge hT5) Z hZ).trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + L) hl)

end HardyNearZeros.ZetaCountingComplete
end
end
