import HardyNearZeros.DirichletPhases
import HardySupport.PerronMidpoint

/-!
# The actual right vertical integral in the Landau--Gonek contour

The Mangoldt expansion is integrated with absolute convergence. At an integer
base, the diagonal term is extracted exactly. This does not estimate the other
three contour sides or identify their total with a sum over zeros.
-/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.LandauRightVertical
open DirichletInterchange HardySupport.OscillatoryIntegral

def verticalIntegral (sigma x A B : ℝ) : ℂ :=
  ∫ t in A..B, (x : ℂ) ^ verticalPoint sigma t *
    (deriv riemannZeta (verticalPoint sigma t) / riemannZeta (verticalPoint sigma t))

def normalizedIntegral (sigma x A B : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * verticalIntegral sigma x A B

def kernelTerm (sigma x A B : ℝ) (n : ℕ) : ℂ :=
  ((x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n) *
    HardySupport.ExponentialKernel.kernel (Real.log x - Real.log (n : ℝ)) A B

theorem power_vertical {x : ℝ} (hx : 0 < x) (sigma t : ℝ) :
    (x : ℂ) ^ verticalPoint sigma t =
      (x : ℂ) ^ (sigma : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hxC]
  rw [← Complex.ofReal_log hx.le, ← Complex.exp_add]
  congr 1
  unfold verticalPoint
  ring

theorem continuous_power_vertical {x : ℝ} (hx : 0 < x) (sigma : ℝ) :
    Continuous (fun t : ℝ => (x : ℂ) ^ verticalPoint sigma t) := by
  have hc : Continuous (fun t : ℝ => verticalPoint sigma t) := by
    unfold verticalPoint
    fun_prop
  exact hc.const_cpow (Or.inl (by exact_mod_cast hx.ne'))

theorem power_mul_term {x : ℝ} (hx : 0 < x) (sigma t : ℝ) (n : ℕ) :
    (x : ℂ) ^ verticalPoint sigma t * LSeries.term mangoldtCoefficient (verticalPoint sigma t) n =
      ((x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n) *
        wave (fun y => (Real.log x - Real.log (n : ℝ)) * y) t := by
  have ht := term_add_imaginary mangoldtCoefficient (sigma : ℂ) t n
  change LSeries.term mangoldtCoefficient (verticalPoint sigma t) n = _ at ht
  rw [power_vertical hx, ht]
  have he : Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) *
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) =
      wave (fun y => (Real.log x - Real.log (n : ℝ)) * y) t := by
    rw [← Complex.exp_add]
    unfold wave
    congr 1
    push_cast
    ring
  calc
    _ = ((x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n) *
        (Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) := by ring
    _ = _ := by rw [he]

theorem integral_power_mul_term {x : ℝ} (hx : 0 < x) (sigma A B : ℝ) (n : ℕ) :
    (∫ t in A..B, (x : ℂ) ^ verticalPoint sigma t *
      LSeries.term mangoldtCoefficient (verticalPoint sigma t) n) = kernelTerm sigma x A B n := by
  simp_rw [power_mul_term hx]
  exact intervalIntegral.integral_const_mul
    (f := wave (fun y => (Real.log x - Real.log (n : ℝ)) * y))
    ((x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n)

theorem intervalIntegrable_vertical {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    IntervalIntegrable (fun t => (x : ℂ) ^ verticalPoint sigma t *
      (deriv riemannZeta (verticalPoint sigma t) / riemannZeta (verticalPoint sigma t))) volume A B := by
  have hi := intervalIntegrable_mul_negativeZetaLogDerivative hs continuous_id
    ((continuous_power_vertical hx sigma).intervalIntegrable A B)
  have he : (fun t => (x : ℂ) ^ verticalPoint sigma t *
      (deriv riemannZeta (verticalPoint sigma t) / riemannZeta (verticalPoint sigma t))) =
      -(fun t => (x : ℂ) ^ verticalPoint sigma t * negativeZetaLogDerivative (verticalPoint sigma t)) := by
    funext t
    simp only [negativeZetaLogDerivative, Pi.neg_apply, neg_div, mul_neg, neg_neg]
  rw [he]
  exact hi.neg

theorem hasSum_kernelTerms {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    HasSum (kernelTerm sigma x A B) (-verticalIntegral sigma x A B) := by
  have hh := hasSum_integral_negativeZetaLogDerivative hs continuous_id
    ((continuous_power_vertical hx sigma).intervalIntegrable A B)
  simp only [id_eq] at hh
  simp_rw [integral_power_mul_term hx] at hh
  simpa only [verticalIntegral, negativeZetaLogDerivative, neg_div, mul_neg,
    intervalIntegral.integral_neg] using hh

theorem summable_norm_kernelTerms {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    Summable (fun n => ‖kernelTerm sigma x A B n‖) :=
  (hasSum_kernelTerms hs hx).summable.norm

theorem verticalIntegral_eq_neg_tsum {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    verticalIntegral sigma x A B = -∑' n, kernelTerm sigma x A B n := by
  simpa only [neg_neg] using congrArg Neg.neg (hasSum_kernelTerms hs hx).tsum_eq.symm

theorem diagonal_term {k : ℕ} (hk : 0 < k) (sigma A B : ℝ) :
    kernelTerm sigma (k : ℝ) A B k = ((B - A) * ArithmeticFunction.vonMangoldt k : ℝ) := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkpow : (k : ℂ) ^ (sigma : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hkC)
  simp only [kernelTerm, sub_self, HardySupport.ExponentialKernel.kernel_zero]
  rw [LSeries.term_of_ne_zero hk.ne']
  simp only [mangoldtCoefficient]
  push_cast
  field_simp

theorem normalized_at_integer {sigma A B : ℝ} (hs : 1 < sigma) {k : ℕ} (hk : 0 < k) :
    normalizedIntegral sigma (k : ℝ) A B =
      (-((B - A) / (2 * Real.pi) * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, if n = k then 0 else kernelTerm sigma (k : ℝ) A B n := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := (hasSum_kernelTerms (A := A) (B := B) hs hx).summable.tsum_eq_add_tsum_ite k
  rw [diagonal_term hk] at ht
  rw [normalizedIntegral, verticalIntegral_eq_neg_tsum hs hx, ht]
  push_cast
  ring

theorem norm_kernelTerm_le {sigma x A B : ℝ} (hAB : A ≤ B) (n : ℕ)
    (hfreq : Real.log x - Real.log (n : ℝ) ≠ 0) :
    ‖kernelTerm sigma x A B n‖ ≤
      ‖(x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n‖ *
        min (B - A) (2 / |Real.log x - Real.log (n : ℝ)|) := by
  rw [kernelTerm, norm_mul]
  exact mul_le_mul_of_nonneg_left (HardySupport.ExponentialKernel.norm_kernel_le_min hAB hfreq)
    (norm_nonneg _)

/-- The real extension of Lambda is written out to match the manuscript's
definition without importing the still-unverified PaperStatements module. -/
theorem normalized_at_real {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    normalizedIntegral sigma x A B =
      (-((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, if (n : ℝ) = x then 0 else kernelTerm sigma x A B n := by
  by_cases hxn : x = (Nat.floor x : ℝ)
  · have hk : 0 < Nat.floor x := by
      have hh : (0 : ℝ) < (Nat.floor x : ℝ) := by simpa only [← hxn] using hx
      exact_mod_cast hh
    rw [if_pos hxn]
    simpa only [← Nat.cast_inj (R := ℝ), ← hxn] using
      normalized_at_integer (A := A) (B := B) hs hk
  · have hn : ∀ n : ℕ, (n : ℝ) ≠ x := by
      intro n he
      apply hxn
      rw [← he, Nat.floor_natCast]
    have heq : (∑' n : ℕ, if (n : ℝ) = x then 0 else kernelTerm sigma x A B n) =
        ∑' n : ℕ, kernelTerm sigma x A B n := by
      apply tsum_congr
      intro n
      exact if_neg (hn n)
    rw [if_neg hxn, mul_zero, Complex.ofReal_zero, neg_zero, zero_sub, heq,
      normalizedIntegral, verticalIntegral_eq_neg_tsum hs hx]
    ring

theorem summable_norm_offDiagonal {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    Summable (fun n : ℕ => ‖if (n : ℝ) = x then 0 else kernelTerm sigma x A B n‖) := by
  apply (summable_norm_kernelTerms (A := A) (B := B) hs hx).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  split_ifs
  · simp only [norm_zero, norm_nonneg]
  · exact le_rfl

theorem norm_offDiagonalTerm_le {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B)
    (n : ℕ) (hnx : (n : ℝ) ≠ x) :
    ‖kernelTerm sigma x A B n‖ ≤
      ‖(x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n‖ *
        min (B - A) (2 / |Real.log x - Real.log (n : ℝ)|) := by
  by_cases hn : n = 0
  · subst n
    simp only [kernelTerm, LSeries.term_zero, mul_zero, zero_mul, norm_zero, le_refl]
  · apply norm_kernelTerm_le hAB
    intro he
    have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact hnx (Real.log_injOn_pos hx hp (sub_eq_zero.mp he)).symm

theorem normalized_error_le {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    ‖normalizedIntegral sigma x A B +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) * ∑' n : ℕ, ‖if (n : ℝ) = x then 0 else kernelTerm sigma x A B n‖ := by
  rw [normalized_at_real hs hx]
  have hh : (-(((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, if (n : ℝ) = x then 0 else kernelTerm sigma x A B n) +
      (((B - A) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ) =
      -(((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, if (n : ℝ) = x then 0 else kernelTerm sigma x A B n) := by push_cast; ring
  rw [hh, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1 / (2 * Real.pi) : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (1 / (2 * Real.pi) : ℝ))
  exact norm_tsum_le_tsum_norm (summable_norm_offDiagonal hs hx)

end HardyNearZeros.LandauRightVertical
