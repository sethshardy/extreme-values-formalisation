import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.PeriodicBernoulli -/
section


/-! Periodic Bernoulli kernels and their absolutely convergent Fourier series.
The Fourier coefficients and completeness theorem come from pinned Mathlib.
The right derivative includes integer points, as required for integration by parts. -/
noncomputable section
open scoped Topology
namespace HardySupport.PeriodicBernoulli
open Set Filter MeasureTheory Complex

def first (u : ℝ) : ℝ := Int.fract u - 1 / 2
def second (u : ℝ) : ℝ := (Int.fract u) ^ 2 - Int.fract u + 1 / 6
def coefficient (n : ℤ) : ℂ := -2 / (2 * (Real.pi : ℂ) * Complex.I * n) ^ 2
def wave (n : ℤ) (u : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n * u)

theorem bernoulli_two (u : ℝ) : bernoulliFun 2 u = u ^ 2 - u + 1 / 6 := by
  norm_num [bernoulliFun, Polynomial.bernoulli, Finset.sum_range_succ, _root_.bernoulli]
  ring

theorem second_eq_periodized (u : ℝ) :
    second u = periodizedBernoulli 2 (u : UnitAddCircle) := by
  rw [← AddCircle.coe_fract u]
  unfold periodizedBernoulli
  rw [AddCircle.liftIco_coe_apply (by
    simpa using (show Int.fract u ∈ Ico (0 : ℝ) 1 from
      ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩))]
  rw [bernoulli_two]
  rfl

theorem continuous_second : Continuous second := by
  have hh : Continuous (fun u : ℝ => (u ^ 2 - u + 1 / 6 : ℝ)) := by fun_prop
  exact hh.continuousOn.comp_fract'' (by norm_num)

theorem second_bound (u : ℝ) : |second u| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  unfold second
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (Int.fract u - 1 / 2)]

theorem first_bound (u : ℝ) : |first u| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  unfold first
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem second_int (n : ℤ) : second n = 1 / 6 := by simp [second]

theorem second_right_derivative (u : ℝ) :
    HasDerivWithinAt second (2 * first u) (Ioi u) u := by
  let g : ℝ → ℝ := fun x => (x - (Int.floor u : ℝ)) ^ 2 -
    (x - (Int.floor u : ℝ)) + 1 / 6
  have hd : HasDerivAt g (2 * (u - (Int.floor u : ℝ)) - 1) u := by
    convert (((hasDerivAt_id u).sub_const (Int.floor u : ℝ)).pow 2).sub
      ((hasDerivAt_id u).sub_const (Int.floor u : ℝ)) |>.add_const (1 / 6 : ℝ) using 1 <;>
      simp [g] <;> ring
  have he : second =ᶠ[𝓝[Ioi u] u] g := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (Int.lt_floor_add_one u)).filter_mono inf_le_left] with x hx htop
    have hf : Int.floor x = Int.floor u := Int.floor_eq_iff.mpr
      ⟨(Int.floor_le u).trans hx.le, htop⟩
    simp only [second, Int.fract, hf, g]
  have hh := hd.hasDerivWithinAt.congr_of_eventuallyEq he (by rfl)
  convert hh using 1 <;> dsimp only [first, Int.fract] <;> ring

theorem summable_coefficient : Summable coefficient := by
  simpa only [coefficient, Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
    mul_one] using (summable_bernoulli_fourier (by norm_num : 2 ≤ 2))

theorem summable_norm_coefficient : Summable (fun n : ℤ => ‖coefficient n‖) :=
  summable_coefficient.norm

theorem norm_wave (n : ℤ) (u : ℝ) : ‖wave n u‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem fourier_series (u : ℝ) :
    HasSum (fun n : ℤ => coefficient n * wave n u) (second u : ℂ) := by
  let B : C(UnitAddCircle, ℂ) := ⟨fun z => (periodizedBernoulli 2 z : ℂ),
    Complex.continuous_ofReal.comp (periodizedBernoulli.continuous (by norm_num))⟩
  have hc (n : ℤ) : fourierCoeff B n = coefficient n := by
    simpa [B, coefficient] using (fourierCoeff_bernoulli_eq (by norm_num : 2 ≠ 0) n)
  have hs : Summable (fourierCoeff B) := summable_coefficient.congr (fun n => (hc n).symm)
  have hh : HasSum (fun n : ℤ => fourierCoeff B n • (fourier n (u : UnitAddCircle) : ℂ))
      (B (u : UnitAddCircle)) :=
    has_pointwise_sum_fourier_series_of_summable (f := B) hs (u : UnitAddCircle)
  have hv : B (u : UnitAddCircle) = (second u : ℂ) :=
    congrArg (fun x : ℝ => (x : ℂ)) (second_eq_periodized u).symm
  rw [hv] at hh
  apply hh.congr
  intro n
  apply Finset.sum_congr rfl
  intro m hm
  dsimp only
  rw [hc]
  change coefficient m * (fourier m (u : UnitAddCircle) : ℂ) = coefficient m * wave m u
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one, wave]

end HardySupport.PeriodicBernoulli
end
end

/-! ## HardySupport.BernoulliFourierIntegral -/
section


/-! Absolute termwise integration of the periodic B2 Fourier series.
The measure can be a finite interval or a half-line restriction. -/
noncomputable section
namespace HardySupport.BernoulliFourierIntegral
open MeasureTheory PeriodicBernoulli
variable {μ : Measure ℝ} {g : ℝ → ℂ}

theorem integrable_term (hg : Integrable g μ) (n : ℤ) :
    Integrable (fun u => coefficient n * wave n u * g u) μ := by
  have hh : Integrable (fun u => wave n u * g u) μ :=
    hg.bdd_mul (by unfold wave; fun_prop) ⟨1, fun u => (norm_wave n u).le⟩
  simpa only [mul_assoc] using hh.const_mul (coefficient n)

theorem summable_integral_norm (hg : Integrable g μ) :
    Summable (fun n : ℤ => ∫ u, ‖coefficient n * wave n u * g u‖ ∂μ) := by
  have hh := summable_norm_coefficient.mul_right (∫ u, ‖g u‖ ∂μ)
  simpa only [norm_mul, norm_wave, mul_one, integral_const_mul] using hh

theorem summable_integral (hg : Integrable g μ) :
    Summable (fun n : ℤ => coefficient n * ∫ u, wave n u * g u ∂μ) := by
  have hh : Summable (fun n : ℤ => ∫ u, coefficient n * wave n u * g u ∂μ) :=
    (summable_integral_norm hg).of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  simpa only [mul_assoc, integral_const_mul] using hh

theorem integral_fourier (hg : Integrable g μ) :
    (∫ u, (second u : ℂ) * g u ∂μ) =
      ∑' n : ℤ, coefficient n * ∫ u, wave n u * g u ∂μ := by
  have hh := integral_tsum_of_summable_integral_norm
    (fun n => integrable_term hg n) (summable_integral_norm hg)
  have he (u : ℝ) : (∑' n : ℤ, coefficient n * wave n u * g u) = (second u : ℂ) * g u :=
    ((fourier_series u).mul_right (g u)).tsum_eq
  simp only [he] at hh
  simpa only [mul_assoc, integral_const_mul] using hh.symm

end HardySupport.BernoulliFourierIntegral
end
end
