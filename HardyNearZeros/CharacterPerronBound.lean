import HardyNearZeros.CharacterGoodHeights
import HardySupport.PerronTruncation
import Mathlib.NumberTheory.Harmonic.Bounds
import HardyNearZeros.DirichletPhases
import HardySupport.PerronMidpoint

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.CharacterHorizontalLogDerivative -/
section


/-! Quantitative bounds and actual nonvanishing on both selected horizontal
segments. The height is constructed from GRH and proved finite zero counts. -/
noncomputable section
namespace HardyNearZeros.CharacterHorizontalLogDerivative
open Set Metric DirichletGRHAnalytic CharacterNormalizedLocalLog CharacterDiskEstimates CharacterGoodHeights

def point (σ y : ℝ) : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
def horizontalConstant : ℝ := 2 * derivativeConstant + countConstant * gapInverseConstant + 4

theorem horizontalConstant_pos : 0 < horizontalConstant := by
  unfold horizontalConstant
  have hD := derivativeConstant_pos
  have hZ := countConstant_pos
  have hK := gapInverseConstant_pos
  positivity

theorem point_mem_disk {σ y : ℝ} (hσ : σ ∈ Icc (3 / 8 : ℝ) 2) :
    point σ y ∈ closedBall (CharacterAnalyticZeros.center y) (13 / 8) := by
  change ‖point σ y - CharacterAnalyticZeros.center y‖ ≤ 13 / 8
  have he : point σ y - CharacterAnalyticZeros.center y = ((σ - 2 : ℝ) : ℂ) := by
    simp only [point, CharacterAnalyticZeros.center, Complex.ofReal_sub, Complex.ofReal_ofNat]
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

theorem point_ne_one {σ y : ℝ} (hy : 1 ≤ |y|) : point σ y ≠ 1 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [point, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, sub_zero, zero_add, add_zero, Complex.one_im] at hh
  rw [hh, abs_zero] at hy
  linarith

theorem LFunction_ne_zero_of_regularized_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hne : regularized χ s ≠ 0) : χ.LFunction s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · intro hz
    apply hne
    simp only [regularized, if_pos hχ, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs]
    have hh : DirichletCharacter.LFunctionTrivChar q s = 0 := by simpa only [hχ] using hz
    rw [hh, mul_zero]
  · simpa only [regularized, if_neg hχ] using hne

theorem regularized_ne_zero_of_gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ y δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → regularized χ ρ = 0 → δ ≤ |y - ρ.im|) :
    regularized χ (point σ y) ≠ 0 := by
  intro hz
  have hh := hsep (point σ y) (by simpa [point] using hσ) hz
  simp only [point, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, sub_zero, zero_add, add_zero, sub_self, abs_zero] at hh
  linarith

theorem LFunction_ne_zero_of_gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ y δ : ℝ} (hσ : 0 < σ) (hy : 1 ≤ |y|) (hδ : 0 < δ)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → regularized χ ρ = 0 → δ ≤ |y - ρ.im|) :
    χ.LFunction (point σ y) ≠ 0 :=
  LFunction_ne_zero_of_regularized_ne_zero χ (point_ne_one hy) (regularized_ne_zero_of_gap χ hσ hδ hsep)

theorem reciprocal_sum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ y : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → regularized χ ρ = 0 → δ ≤ |y - ρ.im|) :
    ‖∑ ρ ∈ CharacterAnalyticZeros.zeros χ y,
      ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (point σ y - ρ)‖ ≤
        (countConstant / δ) * Real.log (scale q y) := by
  have hterm : ∀ ρ ∈ CharacterAnalyticZeros.zeros χ y,
      ‖((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (point σ y - ρ)‖ ≤
        ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / δ := by
    intro ρ hρ
    have hz := (CharacterAnalyticZeros.mem_zeros χ y ρ).mp hρ
    have hh := hsep ρ (CharacterGRHLogDerivative.disk_re_pos hz.1) hz.2
    have hn : δ ≤ ‖point σ y - ρ‖ := hh.trans (by
      simpa only [point, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, sub_zero, zero_add, add_zero] using
        Complex.abs_im_le_norm (point σ y - ρ))
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ hn
  have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.sum_div, ← Nat.cast_sum] at hh
  apply hh.trans
  convert div_le_div_of_nonneg_right (count_bound χ y) hδ.le using 1 <;> ring

theorem regularized_bound_of_gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hσ : σ ∈ Icc (3 / 8 : ℝ) 2)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → regularized χ ρ = 0 → δ ≤ |y - ρ.im|) :
    ‖logDeriv (regularized χ) (point σ y)‖ ≤
      (derivativeConstant + countConstant / δ) * Real.log (scale q y) := by
  have hne := regularized_ne_zero_of_gap χ (by linarith [hσ.1] : 0 < σ) hδ hsep
  have hh := norm_add_le
    (logDeriv (regularized χ) (point σ y) - ∑ ρ ∈ CharacterAnalyticZeros.zeros χ y,
      ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (point σ y - ρ))
    (∑ ρ ∈ CharacterAnalyticZeros.zeros χ y,
      ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) / (point σ y - ρ))
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add
    (CharacterDiskEstimates.logDerivative_bound χ y (point σ y) (point_mem_disk hσ) hne)
    (reciprocal_sum_bound χ σ y hδ hsep)).trans_eq (by ring))

theorem LFunction_bound_of_gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hy : 1 ≤ |y|) (hσ : σ ∈ Icc (3 / 8 : ℝ) 2)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → regularized χ ρ = 0 → δ ≤ |y - ρ.im|) :
    ‖logDeriv χ.LFunction (point σ y)‖ ≤
      (derivativeConstant + countConstant / δ) * Real.log (scale q y) + 1 := by
  have hne := LFunction_ne_zero_of_gap χ (by linarith [hσ.1] : 0 < σ) hy hδ hsep
  have he : logDeriv χ.LFunction (point σ y) = logDeriv (regularized χ) (point σ y) -
      principalIndicator χ / (point σ y - 1) := by
    rw [CharacterGRHLogDerivative.regularized_logDeriv_identity χ (point_ne_one hy) hne]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add (regularized_bound_of_gap χ σ y hδ hσ hsep)
  have hn : 1 ≤ ‖point σ y - 1‖ := hy.trans (by
    simpa [point] using Complex.abs_im_le_norm (point σ y - 1))
  rw [norm_div]
  exact (div_le_one (by linarith : 0 < ‖point σ y - 1‖)).mpr
    ((CharacterGRHLogDerivative.indicator_norm_le_one χ).trans hn)

theorem selected_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T y : ℝ} (hT : 2 ≤ T) (hy : |y| ∈ Ioo T (T + 1))
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → regularized χ ρ = 0 → gap χ T ≤ |y - ρ.im|)
    {σ : ℝ} (hσ : σ ∈ Icc (3 / 8 : ℝ) 2) :
    ‖logDeriv χ.LFunction (point σ y)‖ ≤ horizontalConstant * (logHeight q T) ^ 2 := by
  have hg := gap_pos χ T
  have hh := LFunction_bound_of_gap χ σ y hg (by linarith [hy.1]) hσ hsep
  have hlog := log_scale_le q hT hy.2.le
  have hln : 0 ≤ Real.log (scale q y) := Real.log_nonneg (by linarith [scale_ge_six q y])
  have hc : derivativeConstant + countConstant / gap χ T ≤
      derivativeConstant + countConstant * gapInverseConstant * logHeight q T := by
    have hb := mul_le_mul_of_nonneg_left (inverse_gap_bound χ hT) countConstant_pos.le
    convert add_le_add_left hb derivativeConstant using 1 <;> ring
  have hb := mul_le_mul hc hlog hln (by
    have hL : 0 < logHeight q T := by linarith [logHeight_ge_half q hT]
    have hD := derivativeConstant_pos
    have hZ := countConstant_pos
    have hK := gapInverseConstant_pos
    positivity)
  have hbase := hh.trans (add_le_add_right hb 1)
  have hl := logHeight_ge_half q hT
  have hquad : logHeight q T ≤ 2 * (logHeight q T) ^ 2 := by nlinarith
  have hD := mul_le_mul_of_nonneg_left hquad derivativeConstant_pos.le
  have hone : 1 ≤ 4 * (logHeight q T) ^ 2 := by nlinarith
  unfold horizontalConstant
  nlinarith

theorem exists_horizontal_estimates {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) : ∃ t ∈ Ioo T (T + 1), ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0 ∧
      ‖logDeriv χ.LFunction (point σ t)‖ ≤ horizontalConstant * (logHeight q T) ^ 2 ∧
      ‖logDeriv χ.LFunction (point σ (-t))‖ ≤ horizontalConstant * (logHeight q T) ^ 2 := by
  obtain ⟨t, ht, hsep⟩ := exists_separated_height hGRH χ hT
  have ht0 : 0 < t := by linarith [ht.1]
  have hp : |t| ∈ Ioo T (T + 1) := by rwa [abs_of_pos ht0]
  have hn : |-t| ∈ Ioo T (T + 1) := by rwa [abs_neg, abs_of_pos ht0]
  have hsp := fun ρ hr hz => (hsep ρ hr hz).1
  have hsn := fun ρ hr hz => (hsep ρ hr hz).2
  refine ⟨t, ht, ?_⟩
  intro σ hσ
  refine ⟨LFunction_ne_zero_of_gap χ (by linarith [hσ.1]) (by linarith [hp.1]) (gap_pos χ T) hsp,
    LFunction_ne_zero_of_gap χ (by linarith [hσ.1]) (by linarith [hn.1]) (gap_pos χ T) hsn,
    selected_bound χ hT hp hsp hσ, selected_bound χ hT hn hsn hσ⟩

end HardyNearZeros.CharacterHorizontalLogDerivative
end
end

/-! ## HardyNearZeros.CharacterPerronHorizontal -/
section




/-! Actual Perron horizontal integrals at the constructed two-sided height.
At a height at least x^2 the coarse bound is already logarithmic squared. -/
noncomputable section
namespace HardyNearZeros.CharacterPerronHorizontal
open Set Metric MeasureTheory DirichletGRHAnalytic CharacterGoodHeights CharacterHorizontalLogDerivative

def horizontal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x b y : ℝ) : ℂ :=
  ∫ σ in (3 / 8 : ℝ)..b, DirichletPerronContour.integrand χ x (point σ y)

theorem weight_bound {x σ y : ℝ} (hx : 1 ≤ x) (hσ : σ ≤ 2) (hy : y ≠ 0) :
    ‖DirichletPerronContour.weight x (point σ y)‖ ≤ x ^ 2 / |y| := by
  have hx0 : 0 < x := by linarith
  have he : DirichletPerronContour.weight x (point σ y) =
      HardySupport.PerronKernelBounds.kernel (Real.log x) (point σ y) := by
    unfold DirichletPerronContour.weight HardySupport.PerronKernelBounds.kernel
    rw [mul_comm (Real.log x : ℂ)]
  rw [he]
  have hh := HardySupport.PerronKernelBounds.norm_kernel_im (ell := Real.log x) (u := σ) hy
  rw [← Real.rpow_def_of_pos hx0] at hh
  have hp := Real.rpow_le_rpow_of_exponent_le hx hσ
  norm_num only [Real.rpow_two] at hp
  exact hh.trans (div_le_div_of_nonneg_right hp (abs_nonneg y))

theorem integrand_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {y : ℝ} (hy : 1 ≤ |y|) (hne : ∀ σ ∈ Icc (3 / 8 : ℝ) 2, χ.LFunction (point σ y) ≠ 0) :
    ContinuousOn (fun σ : ℝ => DirichletPerronContour.integrand χ x (point σ y)) (Icc (3 / 8 : ℝ) 2) := by
  intro σ hσ
  have hp : 0 < (point σ y).re := by simpa [point] using (show 0 < σ by linarith [hσ.1])
  have hL : AnalyticAt ℂ χ.LFunction (point σ y) := by
    apply DifferentiableOn.analyticAt (s := {s : ℂ | s ≠ 1})
    · intro s hs
      exact (χ.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt
    · exact isOpen_ne.mem_nhds (point_ne_one hy)
  have hlog : AnalyticAt ℂ (logDeriv χ.LFunction) (point σ y) :=
    hL.deriv.div hL (hne σ hσ)
  have hf : ContinuousAt (DirichletPerronContour.integrand χ x) (point σ y) :=
    ((DirichletPerronContour.weight_analyticAt x (Complex.ne_zero_of_re_pos hp)).mul hlog.neg).continuousAt
  apply ContinuousAt.continuousWithinAt
  exact hf.comp (f := fun u : ℝ => point u y)
    (show ContinuousAt (fun u : ℝ => point u y) σ by unfold point; fun_prop)

theorem horizontal_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {b y : ℝ} (hy : 1 ≤ |y|) (hb : b ∈ Icc (3 / 8 : ℝ) 2)
    (hne : ∀ σ ∈ Icc (3 / 8 : ℝ) 2, χ.LFunction (point σ y) ≠ 0) :
    IntervalIntegrable (fun σ : ℝ => DirichletPerronContour.integrand χ x (point σ y)) volume (3 / 8) b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hb.1
  exact (integrand_continuousOn χ x hy hne).mono (Icc_subset_Icc le_rfl hb.2)

theorem horizontal_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x T b y : ℝ} (hx : 1 ≤ x) (hT : 2 ≤ T) (hy : T ≤ |y|) (hb : b ∈ Icc (3 / 8 : ℝ) 2)
    (hbound : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      ‖logDeriv χ.LFunction (point σ y)‖ ≤ horizontalConstant * (logHeight q T) ^ 2) :
    ‖horizontal χ x b y‖ ≤ (2 * horizontalConstant * x ^ 2 / T) * (logHeight q T) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hy0 : y ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  let M := (x ^ 2 / T) * (horizontalConstant * (logHeight q T) ^ 2)
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (div_nonneg (sq_nonneg x) hT0.le)
      (mul_nonneg horizontalConstant_pos.le (sq_nonneg _))
  have hi : ∀ σ ∈ uIoc (3 / 8 : ℝ) b, ‖DirichletPerronContour.integrand χ x (point σ y)‖ ≤ M := by
    intro σ hσ
    have hm : σ ∈ Icc (3 / 8 : ℝ) 2 := by
      have hs : σ ∈ Ioc (3 / 8 : ℝ) b := by simpa only [uIoc_of_le hb.1] using hσ
      exact ⟨hs.1.le, hs.2.trans hb.2⟩
    have hw := (weight_bound hx hm.2 hy0).trans
      (div_le_div_of_nonneg_left (sq_nonneg x) hT0 hy)
    rw [DirichletPerronContour.integrand, norm_mul, norm_neg]
    exact mul_le_mul hw (hbound σ hm) (norm_nonneg _) (div_nonneg (sq_nonneg x) hT0.le)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hi
  rw [abs_of_nonneg (sub_nonneg.mpr hb.1)] at hh
  have hlen : b - 3 / 8 ≤ (2 : ℝ) := by linarith [hb.2]
  exact hh.trans ((mul_le_mul_of_nonneg_left hlen hM).trans_eq (by dsimp [M]; ring))

theorem exists_horizontal_bounds {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) : ∃ t ∈ Ioo T (T + 1), ∀ x : ℝ, 1 ≤ x →
      ∀ b ∈ Icc (3 / 8 : ℝ) 2,
        IntervalIntegrable (fun σ : ℝ => DirichletPerronContour.integrand χ x (point σ t)) volume (3 / 8) b ∧
        IntervalIntegrable (fun σ : ℝ => DirichletPerronContour.integrand χ x (point σ (-t))) volume (3 / 8) b ∧
        ‖horizontal χ x b t‖ ≤ (2 * horizontalConstant * x ^ 2 / T) * (logHeight q T) ^ 2 ∧
        ‖horizontal χ x b (-t)‖ ≤ (2 * horizontalConstant * x ^ 2 / T) * (logHeight q T) ^ 2 := by
  obtain ⟨t, ht, hest⟩ := exists_horizontal_estimates hGRH χ hT
  have ht0 : 0 < t := by linarith [ht.1]
  have htp : T ≤ |t| := by rw [abs_of_pos ht0]; exact ht.1.le
  have htn : T ≤ |-t| := by rw [abs_neg, abs_of_pos ht0]; exact ht.1.le
  refine ⟨t, ht, ?_⟩
  intro x hx b hb
  exact ⟨horizontal_integrable χ x (by linarith) hb (fun σ hσ => (hest σ hσ).1),
    horizontal_integrable χ x (by linarith) hb (fun σ hσ => (hest σ hσ).2.1),
    horizontal_bound χ hx hT htp hb (fun σ hσ => (hest σ hσ).2.2.1),
    horizontal_bound χ hx hT htn hb (fun σ hσ => (hest σ hσ).2.2.2)⟩

theorem quadratic_height_comparison {q : ℕ} [NeZero q] {x T : ℝ} (hT : 0 < T) (hxT : x ^ 2 ≤ T) :
    (2 * horizontalConstant * x ^ 2 / T) * (logHeight q T) ^ 2 ≤
      2 * horizontalConstant * (logHeight q T) ^ 2 := by
  have hh : x ^ 2 / T ≤ 1 := (div_le_one hT).mpr hxT
  have hb := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by linarith [horizontalConstant_pos] : 0 ≤ 2 * horizontalConstant) (sq_nonneg (logHeight q T)))
  convert hb using 1 <;> ring

end HardyNearZeros.CharacterPerronHorizontal
end
end

/-! ## HardyNearZeros.CharacterZeroRectangle -/
section


/-! The actual finite zero set enclosed by the shifted Perron rectangle.
GRH and the constructed horizontal nonvanishing put every pole strictly inside. -/
noncomputable section
namespace HardyNearZeros.CharacterZeroRectangle
open Set Metric DirichletGRHAnalytic CharacterHorizontalLogDerivative
open HardySupport.RectangleBoundary

def zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : Finset ℂ :=
  (CharacterAnalyticZeros.finite_zeros_in_compact χ
    (show IsCompact (closedRect (3 / 8) 2 (-t) t) from isCompact_Icc.reProdIm isCompact_Icc)).toFinset

theorem mem_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) :
    s ∈ zeros χ t ↔ s ∈ closedRect (3 / 8) 2 (-t) t ∧ regularized χ s = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, mem_setOf_eq]

theorem zero_re {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {t : ℝ} {s : ℂ} (hs : s ∈ zeros χ t) : s.re = 1 / 2 := by
  have hm := (mem_zeros χ t s).mp hs
  exact CharacterGRHLogDerivative.zero_location hGRH χ (by linarith [hm.1.1.1]) hm.2

theorem mem_zeros_iff_critical {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (s : ℂ) : s ∈ zeros χ t ↔ s.re = 1 / 2 ∧ |s.im| ≤ t ∧ regularized χ s = 0 := by
  constructor
  · intro hs
    have hm := (mem_zeros χ t s).mp hs
    exact ⟨zero_re hGRH χ hs, abs_le.mpr hm.1.2, hm.2⟩
  · rintro ⟨hr, hi, hz⟩
    apply (mem_zeros χ t s).mpr
    refine ⟨⟨?_, abs_le.mp hi⟩, hz⟩
    change 3 / 8 ≤ s.re ∧ s.re ≤ 2
    rw [hr]
    norm_num

theorem one_not_mem_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 : ℂ) ∉ zeros χ t := by
  intro hs
  exact CharacterGRHLogDerivative.regularized_at_one_ne_zero χ ((mem_zeros χ t 1).mp hs).2

theorem zero_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {t : ℝ} {s : ℂ}
    (hs : s ∈ zeros χ t) : s ≠ 0 :=
  Complex.ne_zero_of_re_pos (by linarith [((mem_zeros χ t s).mp hs).1.1.1])

theorem boundary_ne_one {b t : ℝ} (hb : 1 < b) (ht : 0 < t) {s : ℂ}
    (hs : s ∈ boundary (3 / 8) b (-t) t) : s ≠ 1 := by
  intro he
  subst s
  rcases hs.2 with he | he | he | he <;> norm_num at he <;> linarith

theorem LFunction_ne_zero_boundary {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {b t : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    ∀ s ∈ boundary (3 / 8) b (-t) t, χ.LFunction s ≠ 0 := by
  intro s hs
  have hp : 0 < s.re := by linarith [hs.1.1.1]
  have h1 := boundary_ne_one hb ht hs
  rcases hs.2 with he | he | he | he
  · exact CharacterGRHLogDerivative.LFunction_ne_zero_off_critical hGRH χ hp
      (by rw [he]; norm_num) (Or.inl h1)
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inr h1) (by linarith)
  · have hh := (hhor s.re ⟨hs.1.1.1, hs.1.1.2.trans hb2⟩).2
    have hpoint : point s.re (-t) = s := by rw [← he]; exact Complex.re_add_im s
    rwa [hpoint] at hh
  · have hh := (hhor s.re ⟨hs.1.1.1, hs.1.1.2.trans hb2⟩).1
    have hpoint : point s.re t = s := by rw [← he]; exact Complex.re_add_im s
    rwa [hpoint] at hh

theorem regularized_ne_zero_boundary {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {b t : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    ∀ s ∈ boundary (3 / 8) b (-t) t, regularized χ s ≠ 0 := by
  intro s hs
  exact CharacterGRHLogDerivative.regularized_ne_zero_of_LFunction_ne_zero χ
    (boundary_ne_one hb ht hs) (LFunction_ne_zero_boundary hGRH χ hb hb2 ht hhor s hs)

theorem zeros_interior {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {b t : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    ∀ s ∈ zeros χ t, 3 / 8 < s.re ∧ s.re < b ∧ -t < s.im ∧ s.im < t := by
  intro s hs
  have hm := (mem_zeros χ t s).mp hs
  have hr := zero_re hGRH χ hs
  have hrect : s ∈ closedRect (3 / 8) b (-t) t := by
    exact ⟨⟨by rw [hr]; norm_num, by rw [hr]; linarith⟩, hm.1.2⟩
  have hne := regularized_ne_zero_boundary hGRH χ hb hb2 ht hhor
  refine ⟨by rw [hr]; norm_num, by rw [hr]; linarith, ?_, ?_⟩
  · by_contra he
    have heq : s.im = -t := by linarith [hm.1.2.1]
    exact hne s ⟨hrect, Or.inr (Or.inr (Or.inl heq))⟩ hm.2
  · by_contra he
    have heq : s.im = t := by linarith [hm.1.2.2]
    exact hne s ⟨hrect, Or.inr (Or.inr (Or.inr heq))⟩ hm.2

theorem regularized_ne_zero_off_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {b t : ℝ} (hb2 : b ≤ 2) {s : ℂ} (hs : s ∈ closedRect (3 / 8) b (-t) t)
    (hnot : s ∉ zeros χ t) : regularized χ s ≠ 0 := by
  intro hz
  exact hnot ((mem_zeros χ t s).mpr ⟨⟨⟨hs.1.1, hs.1.2.trans hb2⟩, hs.2⟩, hz⟩)

end HardyNearZeros.CharacterZeroRectangle
end
end

/-! ## HardyNearZeros.CharacterShiftedPerron -/
section


/-! The exact shifted Perron rectangle formula for the actual character
L-function. The principal pole and actual analytic zero multiplicities
are both included; the zero contribution has its negative sign. -/
noncomputable section
namespace HardyNearZeros.CharacterShiftedPerron
open Set Filter Topology DirichletGRHAnalytic CharacterHorizontalLogDerivative
open HardySupport.RectangleBoundary HardySupport.RectangleResidues
open HardySupport.RectangleKernel (boundaryIntegral)
open DirichletPerronContour (weight integrand weight_analyticAt weight_one)

def regularizedIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  weight x s * logDeriv (regularized χ) s
def principalIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  principalIndicator χ * weight x s / (s - 1)
def zeroSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x t : ℝ) : ℂ :=
  ∑ ρ ∈ CharacterZeroRectangle.zeros χ t, ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) * weight x ρ

theorem regularizedIntegrand_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {s : ℂ} (hs : s ≠ 0) (hne : regularized χ s ≠ 0) : AnalyticAt ℂ (regularizedIntegrand χ x) s :=
  (weight_analyticAt x hs).mul ((regularized_analyticAt χ s).deriv.div (regularized_analyticAt χ s) hne)

theorem principalIntegrand_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {s : ℂ} (hs : s ≠ 0) (hs1 : s ≠ 1) : AnalyticAt ℂ (principalIntegrand χ x) s :=
  (analyticAt_const.mul (weight_analyticAt x hs)).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs1)

theorem zero_regular_part {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {t : ℝ} {ρ : ℂ} (hρ : ρ ∈ CharacterZeroRectangle.zeros χ t) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      (fun s => regularizedIntegrand χ x s -
        (((analyticOrderAt (regularized χ) ρ).toNat : ℂ) * weight x ρ) / (s - ρ)) =ᶠ[𝓝[≠] ρ] G := by
  simpa only [regularizedIntegrand, logDeriv_apply] using
    HardySupport.WeightedLogDerivativeRegularPart.exists_regular_part (regularized_analyticAt χ ρ)
      (CharacterAnalyticZeros.order_ne_top χ ρ) (weight_analyticAt x (CharacterZeroRectangle.zero_ne_zero χ hρ))

theorem principal_regular_part {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 < x) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧
      (fun s => principalIntegrand χ x s - (principalIndicator χ * (x : ℂ)) / (s - 1)) =ᶠ[𝓝[≠] 1] G := by
  let G : ℂ → ℂ := fun s => principalIndicator χ * dslope (weight x) 1 s
  refine ⟨G, analyticAt_const.mul (HardySupport.WeightedLogDerivativeRegularPart.analyticAt_dslope
    (weight_analyticAt x (by norm_num : (1 : ℂ) ≠ 0))), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold principalIntegrand G
  rw [dslope_of_ne (weight x) hs, slope_def_field, weight_one hx]
  ring

theorem principal_rectangle_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x b t : ℝ} (hx : 0 < x) (hb : 1 < b) (ht : 0 < t) :
    boundaryIntegral (principalIntegrand χ x) (3 / 8) b (-t) t =
      (2 * Real.pi * Complex.I) * (principalIndicator χ * (x : ℂ)) := by
  have hh := integral_eq_sum_residues (s := ({1} : Finset ℂ)) (fun _ => principalIndicator χ * (x : ℂ))
    (by linarith : (3 / 8 : ℝ) ≤ b) (by linarith : -t ≤ t)
    (by
      intro p hp
      have he : p = 1 := by simpa only [Finset.mem_singleton] using hp
      subst p
      change (3 / 8 : ℝ) < 1 ∧ 1 < b ∧ -t < 0 ∧ 0 < t
      exact ⟨by norm_num, hb, by linarith, ht⟩)
    (by
      intro s hs hnot
      have hp : 0 < s.re := by linarith [hs.1.1]
      exact (principalIntegrand_analyticAt χ x (Complex.ne_zero_of_re_pos hp)
        (by simpa only [Finset.mem_singleton] using hnot)).differentiableAt)
    (by
      intro p hp
      have he : p = 1 := by simpa only [Finset.mem_singleton] using hp
      subst p
      obtain ⟨G, hg, hG⟩ := principal_regular_part χ hx
      exact ⟨G, hg.continuousAt, hG⟩)
  simpa using hh

theorem regularized_rectangle_identity {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (x : ℝ) {b t : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    boundaryIntegral (regularizedIntegrand χ x) (3 / 8) b (-t) t =
      (2 * Real.pi * Complex.I) * zeroSum χ x t := by
  have hh := integral_eq_sum_residues (s := CharacterZeroRectangle.zeros χ t)
    (fun ρ => ((analyticOrderAt (regularized χ) ρ).toNat : ℂ) * weight x ρ)
    (by linarith : (3 / 8 : ℝ) ≤ b) (by linarith : -t ≤ t)
    (CharacterZeroRectangle.zeros_interior hGRH χ hb hb2 ht hhor)
    (by
      intro s hs hnot
      have hp : 0 < s.re := by linarith [hs.1.1]
      exact (regularizedIntegrand_analyticAt χ x (Complex.ne_zero_of_re_pos hp)
        (CharacterZeroRectangle.regularized_ne_zero_off_zeros χ hb2 hs hnot)).differentiableAt)
    (by
      intro ρ hρ
      obtain ⟨G, hg, hG⟩ := zero_regular_part χ x hρ
      exact ⟨G, hg.continuousAt, hG⟩)
  exact hh

theorem integrand_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {s : ℂ} (hs1 : s ≠ 1) (hne : χ.LFunction s ≠ 0) :
    integrand χ x s = principalIntegrand χ x s - regularizedIntegrand χ x s := by
  unfold integrand principalIntegrand regularizedIntegrand
  rw [CharacterGRHLogDerivative.regularized_logDeriv_identity χ hs1 hne]
  ring

theorem principal_edges_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {b t : ℝ} (hb : 1 < b) (ht : 0 < t) : EdgesIntegrable (principalIntegrand χ x) (3 / 8) b (-t) t := by
  apply edgesIntegrable_of_continuousAt (by linarith) (by linarith)
  intro s hs
  exact (principalIntegrand_analyticAt χ x (Complex.ne_zero_of_re_pos (by linarith [hs.1.1.1]))
    (CharacterZeroRectangle.boundary_ne_one hb ht hs)).continuousAt

theorem regularized_edges_integrable {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (x : ℝ) {b t : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    EdgesIntegrable (regularizedIntegrand χ x) (3 / 8) b (-t) t := by
  apply edgesIntegrable_of_continuousAt (by linarith) (by linarith)
  intro s hs
  exact (regularizedIntegrand_analyticAt χ x (Complex.ne_zero_of_re_pos (by linarith [hs.1.1.1]))
    (CharacterZeroRectangle.regularized_ne_zero_boundary hGRH χ hb hb2 ht hhor s hs)).continuousAt

theorem actual_edges_integrable {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (x : ℝ) {b t : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    EdgesIntegrable (integrand χ x) (3 / 8) b (-t) t := by
  apply edgesIntegrable_of_continuousAt (by linarith) (by linarith)
  intro s hs
  have hs1 := CharacterZeroRectangle.boundary_ne_one hb ht hs
  have hL : AnalyticAt ℂ χ.LFunction s := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1})
    · intro z hz
      exact (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
    · exact isOpen_ne.mem_nhds hs1
  have hlog := hL.deriv.div hL (CharacterZeroRectangle.LFunction_ne_zero_boundary hGRH χ hb hb2 ht hhor s hs)
  exact ((weight_analyticAt x (Complex.ne_zero_of_re_pos (by linarith [hs.1.1.1]))).mul hlog.neg).continuousAt

theorem contour_identity {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x b t : ℝ} (hx : 0 < x) (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    boundaryIntegral (integrand χ x) (3 / 8) b (-t) t =
      (2 * Real.pi * Complex.I) * (principalIndicator χ * (x : ℂ) - zeroSum χ x t) := by
  have he := integral_congr (by linarith : (3 / 8 : ℝ) ≤ b) (by linarith : -t ≤ t)
    (f := integrand χ x) (g := fun s => principalIntegrand χ x s - regularizedIntegrand χ x s)
    (fun s hs => integrand_split χ x (CharacterZeroRectangle.boundary_ne_one hb ht hs)
      (CharacterZeroRectangle.LFunction_ne_zero_boundary hGRH χ hb hb2 ht hhor s hs))
  rw [he, integral_sub (principal_edges_integrable χ x hb ht)
    (regularized_edges_integrable hGRH χ x hb hb2 ht hhor), principal_rectangle_identity χ hx hb ht,
    regularized_rectangle_identity hGRH χ x hb hb2 ht hhor]
  ring

theorem exists_contour_identity {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) : ∃ t ∈ Ioo T (T + 1),
      (∀ σ ∈ Icc (3 / 8 : ℝ) 2,
        χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0 ∧
        ‖logDeriv χ.LFunction (point σ t)‖ ≤ horizontalConstant * (CharacterGoodHeights.logHeight q T) ^ 2 ∧
        ‖logDeriv χ.LFunction (point σ (-t))‖ ≤ horizontalConstant * (CharacterGoodHeights.logHeight q T) ^ 2) ∧
      ∀ b : ℝ, 1 < b → b ≤ 2 → ∀ x : ℝ, 0 < x →
        EdgesIntegrable (integrand χ x) (3 / 8) b (-t) t ∧
        boundaryIntegral (integrand χ x) (3 / 8) b (-t) t =
          (2 * Real.pi * Complex.I) * (principalIndicator χ * (x : ℂ) - zeroSum χ x t) := by
  obtain ⟨t, ht, hest⟩ := exists_horizontal_estimates hGRH χ hT
  have ht0 : 0 < t := by linarith [ht.1]
  have hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0 :=
    fun σ hσ => ⟨(hest σ hσ).1, (hest σ hσ).2.1⟩
  exact ⟨t, ht, hest, fun b hb hb2 x hx => ⟨actual_edges_integrable hGRH χ x hb hb2 ht0 hhor,
    contour_identity hGRH χ hx hb hb2 ht0 hhor⟩⟩

theorem weight_norm {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖weight x s‖ = x ^ s.re / ‖s‖ := by
  rw [weight, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [Real.rpow_def_of_pos hx]
  congr 2
  ring

theorem zeroSum_norm_le {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖zeroSum χ x t‖ ≤ Real.sqrt x *
      ∑ ρ ∈ CharacterZeroRectangle.zeros χ t, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖ := by
  unfold zeroSum
  apply (norm_sum_le _ _).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [norm_mul, Complex.norm_natCast, weight_norm hx, CharacterZeroRectangle.zero_re hGRH χ hρ,
    ← Real.sqrt_eq_rpow]
  ring

end HardyNearZeros.CharacterShiftedPerron
end
end

/-! ## HardyNearZeros.CharacterPerronLeft -/
section


/-! The actual weighted left-vertical Perron integral. The logarithmic
integration factor is proved, rather than bounding the length by the height. -/
noncomputable section
namespace HardyNearZeros.CharacterPerronLeft
open Set Metric MeasureTheory DirichletGRHAnalytic CharacterHorizontalLogDerivative CharacterGoodHeights
open CharacterDiskEstimates

def leftConstant : ℝ := derivativeConstant + 8 * countConstant + 4
def decay (y : ℝ) : ℝ := 1 / (1 + |y|)
def left {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x t : ℝ) : ℂ :=
  ∫ y in -t..t, DirichletPerronContour.integrand χ x (point (3 / 8) y)

theorem leftConstant_pos : 0 < leftConstant := by
  unfold leftConstant
  linarith [derivativeConstant_pos, countConstant_pos]

theorem decay_continuous : Continuous decay := by
  exact continuous_const.div (continuous_const.add continuous_abs) (fun y => by positivity)

theorem decay_integral {t : ℝ} (ht : 0 ≤ t) : (∫ y in -t..t, decay y) = 2 * Real.log (1 + t) := by
  have hp : (∫ y in (0 : ℝ)..t, decay y) = Real.log (1 + t) := by
    have he : (∫ y in (0 : ℝ)..t, decay y) = ∫ y in (0 : ℝ)..t, 1 / (y + 1) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le ht] at hy
      simp only [decay, abs_of_nonneg hy.1, add_comm 1 y]
    rw [he, intervalIntegral.integral_comp_add_right (f := fun y : ℝ => 1 / y) 1]
    rw [integral_one_div_of_pos (by norm_num) (by linarith)]
    simp only [zero_add, div_one, add_comm t 1]
  have hn := intervalIntegral.integral_comp_neg (f := decay) (a := 0) (b := t)
  simp only [decay, abs_neg, neg_zero] at hn
  change (∫ y in (0 : ℝ)..t, decay y) = ∫ y in -t..(0 : ℝ), decay y at hn
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (decay_continuous.intervalIntegrable (-t) 0) (decay_continuous.intervalIntegrable 0 t)
  rw [← ha, ← hn, hp]
  ring

theorem denominator_bound (y : ℝ) : 1 + |y| ≤ 4 * ‖point (3 / 8) y‖ := by
  have hr := Complex.abs_re_le_norm (point (3 / 8) y)
  have hi := Complex.abs_im_le_norm (point (3 / 8) y)
  norm_num [point] at hr hi ⊢
  linarith

theorem weight_bound {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖DirichletPerronContour.weight x (point (3 / 8) y)‖ ≤
      4 * x ^ (3 / 8 : ℝ) / (1 + |y|) := by
  have hn : 0 < ‖point (3 / 8) y‖ := by linarith [denominator_bound y, abs_nonneg y]
  have hr : (point (3 / 8) y).re = 3 / 8 := by norm_num [point]
  rw [CharacterShiftedPerron.weight_norm hx, hr]
  apply (div_le_div_iff₀ hn (by positivity : 0 < 1 + |y|)).mpr
  convert mul_le_mul_of_nonneg_left (denominator_bound y) (Real.rpow_nonneg hx.le (3 / 8)) using 1 <;> ring

theorem left_integrable {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (x t : ℝ) : IntervalIntegrable
      (fun y : ℝ => DirichletPerronContour.integrand χ x (point (3 / 8) y)) volume (-t) t := by
  apply Continuous.intervalIntegrable
  apply continuous_iff_continuousAt.mpr
  intro y
  have hr : (point (3 / 8) y).re = 3 / 8 := by norm_num [point]
  have hs1 : point (3 / 8) y ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    rw [hr] at hh
    norm_num at hh
  have hne := CharacterGRHLogDerivative.LFunction_ne_zero_off_critical hGRH χ
    (by rw [hr]; norm_num) (by rw [hr]; norm_num) (Or.inl hs1)
  have hL : AnalyticAt ℂ χ.LFunction (point (3 / 8) y) := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1})
    · intro z hz
      exact (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
    · exact isOpen_ne.mem_nhds hs1
  have hlog := hL.deriv.div hL hne
  have hf : ContinuousAt (DirichletPerronContour.integrand χ x) (point (3 / 8) y) :=
    ((DirichletPerronContour.weight_analyticAt x (Complex.ne_zero_of_re_pos (by rw [hr]; norm_num))).mul hlog.neg).continuousAt
  exact hf.comp (show ContinuousAt (point (3 / 8)) y by unfold point; fun_prop)

theorem pointwise_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x T t y : ℝ} (hx : 0 < x) (hT : 2 ≤ T) (ht : t ≤ T + 1) (hy : |y| ≤ t) :
    ‖DirichletPerronContour.integrand χ x (point (3 / 8) y)‖ ≤
      (4 * leftConstant * x ^ (3 / 8 : ℝ) * logHeight q T) * decay y := by
  have he : point (3 / 8) y = (3 / 8 : ℂ) + (y : ℂ) * Complex.I := by norm_num [point]
  have hh : ‖logDeriv χ.LFunction (point (3 / 8) y)‖ ≤
      leftConstant * Real.log (CharacterNormalizedLocalLog.scale q y) := by
    rw [he]
    exact CharacterGRHLogDerivative.left_line_logDerivative_bound hGRH χ y
  have hlog := hh.trans (mul_le_mul_of_nonneg_left (log_scale_le q hT (hy.trans ht)) leftConstant_pos.le)
  rw [DirichletPerronContour.integrand, norm_mul, norm_neg]
  have hp := mul_le_mul (weight_bound hx y) hlog (norm_nonneg _) (by positivity : 0 ≤ 4 * x ^ (3 / 8 : ℝ) / (1 + |y|))
  exact hp.trans_eq (by unfold decay; ring)

theorem left_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x T t : ℝ} (hx : 0 < x) (hT : 2 ≤ T) (ht0 : 0 ≤ t) (ht : t ≤ T + 1) :
    ‖left χ x t‖ ≤ 8 * leftConstant * x ^ (3 / 8 : ℝ) * logHeight q T * Real.log (1 + t) := by
  let M : ℝ := 4 * leftConstant * x ^ (3 / 8 : ℝ) * logHeight q T
  have hb : IntervalIntegrable (fun y => M * decay y) volume (-t) t :=
    (decay_continuous.intervalIntegrable (-t) t).const_mul M
  have hh := intervalIntegral.norm_integral_le_of_norm_le (f := fun y : ℝ =>
      DirichletPerronContour.integrand χ x (point (3 / 8) y)) (by linarith : -t ≤ t)
    (Filter.Eventually.of_forall (fun y hy => pointwise_bound hGRH χ hx hT ht
      (abs_le.mpr ⟨hy.1.le, hy.2⟩))) hb
  rw [intervalIntegral.integral_const_mul, decay_integral ht0] at hh
  exact hh.trans_eq (by ring)

theorem sqrt_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x T t : ℝ} (hx : 1 ≤ x) (hT : 2 ≤ T) (ht0 : 0 ≤ t) (ht : t ≤ T + 1) :
    ‖left χ x t‖ ≤ 8 * leftConstant * Real.sqrt x * (logHeight q T) ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hbase : 1 + t ≤ (q : ℝ) * (T + 8) := by
    have hh := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ T + 8)
    linarith
  have hl : Real.log (1 + t) ≤ logHeight q T := Real.log_le_log (by linarith) hbase
  have hp : x ^ (3 / 8 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hn : 0 ≤ logHeight q T := by linarith [logHeight_ge_half q hT]
  have hh := (left_bound hGRH χ (by linarith : 0 < x) hT ht0 ht).trans
    (mul_le_mul_of_nonneg_left hl (by
      have hC := leftConstant_pos
      positivity : 0 ≤ 8 * leftConstant * x ^ (3 / 8 : ℝ) * logHeight q T))
  have hb := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by linarith [leftConstant_pos] : 0 ≤ 8 * leftConstant) (sq_nonneg (logHeight q T)))
  apply hh.trans
  convert hb using 1 <;> ring

end HardyNearZeros.CharacterPerronLeft
end
end

/-! ## HardyNearZeros.CharacterReciprocalZeros -/
section



/-! The reciprocal sum over the actual enclosed zeros, with analytic
multiplicities. The local counting bound is uniform in the character and
modulus; harmonic summation gives one logarithmic square. -/
noncomputable section
namespace HardyNearZeros.CharacterReciprocalZeros
open Set DirichletGRHAnalytic CharacterNormalizedLocalLog CharacterDiskEstimates
open CharacterGoodHeights

def band {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (k : ℕ) : Finset ℂ :=
  (CharacterZeroRectangle.zeros χ t).filter (fun ρ => ⌊|ρ.im|⌋₊ = k)

theorem band_ordinate {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} {k : ℕ} {ρ : ℂ} (hρ : ρ ∈ band χ t k) :
    (k : ℝ) ≤ |ρ.im| ∧ |ρ.im| < k + 1 := by
  have hk := (Finset.mem_filter.mp hρ).2
  constructor
  · simpa only [hk] using Nat.floor_le (abs_nonneg ρ.im)
  · simpa only [hk] using Nat.lt_floor_add_one |ρ.im|

theorem band_reciprocal_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {t : ℝ} {k : ℕ} {ρ : ℂ} (hρ : ρ ∈ band χ t k) :
    1 / ‖ρ‖ ≤ 3 / ((k : ℝ) + 1) := by
  have hm := (Finset.mem_filter.mp hρ).1
  have hr := CharacterZeroRectangle.zero_re hGRH χ hm
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr (CharacterZeroRectangle.zero_ne_zero χ hm)
  have hhalf : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
    simpa only [hr, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using Complex.abs_re_le_norm ρ
  have hk : (k : ℝ) ≤ ‖ρ‖ := (band_ordinate χ hρ).1.trans (Complex.abs_im_le_norm ρ)
  apply (div_le_div_iff₀ hn (by positivity : (0 : ℝ) < k + 1)).mpr
  nlinarith

theorem band_log_scale_le (q : ℕ) [NeZero q] {T : ℝ} {k : ℕ}
    (hk : (k : ℝ) ≤ T + 1) :
    Real.log (scale q ((k : ℝ) + 1 / 2)) ≤ logHeight q T := by
  apply Real.log_le_log (by linarith [scale_ge_six q ((k : ℝ) + 1 / 2)])
  unfold scale
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1 / 2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)

theorem band_count_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {t T : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ T + 1) :
    (∑ ρ ∈ band χ t k, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ)) ≤
      2 * countConstant * logHeight q T := by
  classical
  let S := band χ t k
  have hp := window_count_bound χ ((k : ℝ) + 1 / 2) (S.filter (fun ρ => 0 ≤ ρ.im)) (by
    intro ρ hρ
    obtain ⟨hb, hsign⟩ := Finset.mem_filter.mp hρ
    have hm := (Finset.mem_filter.mp hb).1
    have hr := CharacterZeroRectangle.zero_re hGRH χ hm
    have ho := band_ordinate χ hb
    rw [abs_of_nonneg hsign] at ho
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
      ((CharacterZeroRectangle.mem_zeros χ t ρ).mp hm).2⟩)
  have hn := window_count_bound χ (-((k : ℝ) + 1 / 2)) (S.filter (fun ρ => ¬ 0 ≤ ρ.im)) (by
    intro ρ hρ
    obtain ⟨hb, hsign⟩ := Finset.mem_filter.mp hρ
    have hm := (Finset.mem_filter.mp hb).1
    have hr := CharacterZeroRectangle.zero_re hGRH χ hm
    have ho := band_ordinate χ hb
    rw [abs_of_neg (lt_of_not_ge hsign)] at ho
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
      ((CharacterZeroRectangle.mem_zeros χ t ρ).mp hm).2⟩)
  have hl := band_log_scale_le q hk
  have hln : Real.log (scale q (-((k : ℝ) + 1 / 2))) ≤ logHeight q T := by
    simpa only [scale, abs_neg] using hl
  have hp' : (∑ ρ ∈ S.filter (fun ρ => 0 ≤ ρ.im), ((analyticOrderAt (regularized χ) ρ).toNat : ℝ)) ≤
      countConstant * logHeight q T := by
    simpa only [Nat.cast_sum] using hp.trans (mul_le_mul_of_nonneg_left hl countConstant_pos.le)
  have hn' : (∑ ρ ∈ S.filter (fun ρ => ¬ 0 ≤ ρ.im), ((analyticOrderAt (regularized χ) ρ).toNat : ℝ)) ≤
      countConstant * logHeight q T := by
    simpa only [Nat.cast_sum] using hn.trans (mul_le_mul_of_nonneg_left hln countConstant_pos.le)
  have he := Finset.sum_filter_add_sum_filter_not S (fun ρ => 0 ≤ ρ.im)
    (fun ρ => ((analyticOrderAt (regularized χ) ρ).toNat : ℝ))
  change (∑ ρ ∈ S, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ)) ≤ _
  linarith

theorem band_weighted_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {t T : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ T + 1) :
    (∑ ρ ∈ band χ t k, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖) ≤
      (6 * countConstant * logHeight q T) / ((k : ℝ) + 1) := by
  have hh : (∑ ρ ∈ band χ t k, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖) ≤
      (∑ ρ ∈ band χ t k, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ)) * (3 / ((k : ℝ) + 1)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ hρ
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left (band_reciprocal_bound hGRH χ hρ)
        (Nat.cast_nonneg (α := ℝ) (analyticOrderAt (regularized χ) ρ).toNat)
  exact hh.trans ((mul_le_mul_of_nonneg_right (band_count_bound hGRH χ hk)
    (by positivity : (0 : ℝ) ≤ 3 / ((k : ℝ) + 1))).trans_eq (by ring))

theorem reciprocal_sum_eq_bands {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    (∑ ρ ∈ CharacterZeroRectangle.zeros χ t, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖) =
      ∑ k ∈ Finset.range (⌊t⌋₊ + 1),
        ∑ ρ ∈ band χ t k, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖ := by
  classical
  symm
  apply Finset.sum_fiberwise_of_maps_to
  intro ρ hρ
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor
    ((CharacterZeroRectangle.mem_zeros_iff_critical hGRH χ t ρ).mp hρ).2.1))

theorem harmonic_log_bound (q : ℕ) [NeZero q] {T t : ℝ}
    (hT : 2 ≤ T) (ht0 : 0 ≤ t) (ht : t ≤ T + 1) :
    (∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / ((k : ℝ) + 1)) ≤ 3 * logHeight q T := by
  have he : (∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / ((k : ℝ) + 1)) =
      (harmonic (⌊t⌋₊ + 1) : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one, one_div]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have harg : (⌊t⌋₊ + 1 : ℝ) ≤ (q : ℝ) * (T + 8) := by
    have hf := Nat.floor_le ht0
    have hm := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ T + 8)
    linarith
  have hl : Real.log (⌊t⌋₊ + 1 : ℝ) ≤ logHeight q T :=
    Real.log_le_log (by positivity) harg
  rw [he]
  have hh := harmonic_le_one_add_log (⌊t⌋₊ + 1)
  norm_num only [Nat.cast_add, Nat.cast_one] at hh
  linarith [logHeight_ge_half q hT]

def reciprocalConstant : ℝ := 18 * countConstant

theorem reciprocalConstant_pos : 0 < reciprocalConstant := by
  unfold reciprocalConstant
  exact mul_pos (by norm_num) countConstant_pos

theorem reciprocal_sum_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T t : ℝ} (hT : 2 ≤ T) (ht0 : 0 ≤ t) (ht : t ≤ T + 1) :
    (∑ ρ ∈ CharacterZeroRectangle.zeros χ t, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖) ≤
      reciprocalConstant * (logHeight q T) ^ 2 := by
  rw [reciprocal_sum_eq_bands hGRH χ t]
  have hstep : (∑ k ∈ Finset.range (⌊t⌋₊ + 1),
      ∑ ρ ∈ band χ t k, ((analyticOrderAt (regularized χ) ρ).toNat : ℝ) / ‖ρ‖) ≤
      ∑ k ∈ Finset.range (⌊t⌋₊ + 1), (6 * countConstant * logHeight q T) / ((k : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro k hk
    apply band_weighted_bound hGRH χ
    have hk' : k ≤ ⌊t⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact (show (k : ℝ) ≤ ⌊t⌋₊ from by exact_mod_cast hk').trans ((Nat.floor_le ht0).trans ht)
  have he : (∑ k ∈ Finset.range (⌊t⌋₊ + 1), (6 * countConstant * logHeight q T) / ((k : ℝ) + 1)) =
      (6 * countConstant * logHeight q T) * ∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  apply hstep.trans
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (harmonic_log_bound q hT ht0 ht)
    (show 0 ≤ 6 * countConstant * logHeight q T by
      have hl := logHeight_ge_half q hT
      have hC := countConstant_pos
      positivity)
  exact hh.trans_eq (by unfold reciprocalConstant; ring)

theorem zeroSum_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x T t : ℝ} (hx : 0 < x) (hT : 2 ≤ T) (ht0 : 0 ≤ t) (ht : t ≤ T + 1) :
    ‖CharacterShiftedPerron.zeroSum χ x t‖ ≤
      reciprocalConstant * Real.sqrt x * (logHeight q T) ^ 2 := by
  exact (CharacterShiftedPerron.zeroSum_norm_le hGRH χ hx t).trans
    ((mul_le_mul_of_nonneg_left (reciprocal_sum_bound hGRH χ hT ht0 ht)
      (Real.sqrt_nonneg x)).trans_eq (by ring))

end HardyNearZeros.CharacterReciprocalZeros
end
end

/-! ## HardyNearZeros.PerronSeriesExpansion -/
section





/-! Absolutely convergent termwise Perron inversion on a finite vertical line. -/
noncomputable section
namespace HardyNearZeros.PerronSeriesExpansion
open Set MeasureTheory DirichletInterchange
open HardySupport.PerronKernelBounds HardySupport.PerronTruncation

def integral (f : ℕ → ℂ) (x c T : ℝ) : ℂ := (1 / (2 * Real.pi) : ℂ) *
  ∫ t in -T..T, DirichletPerronContour.weight x (verticalPoint c t) * LSeries f (verticalPoint c t)

def term (f : ℕ → ℂ) (x c T : ℝ) (n : ℕ) : ℂ :=
  f (n + 1) * truncated (Real.log (x / (n + 1 : ℕ))) c T

def mass (f : ℕ → ℂ) (c : ℝ) : ℝ := ∑' n, ‖LSeries.term f (c : ℂ) (n + 1)‖

theorem weighted_term_identity {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (f : ℕ → ℂ) (s : ℂ) :
    DirichletPerronContour.weight x s * LSeries.term f s n = f n * kernel (Real.log (x / n)) s := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hnC, hlog]
  unfold DirichletPerronContour.weight kernel
  rw [Real.log_div hx.ne' hnR.ne', Complex.ofReal_sub]
  have he : Complex.exp (s * (Real.log x : ℂ)) /
      Complex.exp ((Real.log (n : ℝ) : ℂ) * s) =
      Complex.exp ((((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) * s) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  calc
    _ = f n * (Complex.exp (s * (Real.log x : ℂ)) /
      Complex.exp ((Real.log (n : ℝ) : ℂ) * s)) / s := by ring
    _ = _ := by rw [he]; ring

theorem mass_summable {f : ℕ → ℂ} {c : ℝ} (hf : LSeriesSummable f (c : ℂ)) :
    Summable (fun n => ‖LSeries.term f (c : ℂ) (n + 1)‖) := by
  have hsum : Summable (LSeries.term f (c : ℂ)) := hf
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term f (c : ℂ) n‖) := hsum.norm
  exact hnorm.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
    fun _ _ h => Nat.add_right_cancel h)

set_option maxHeartbeats 800000 in
theorem hasSum_terms {f : ℕ → ℂ} {x c T : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hf : LSeriesSummable f (c : ℂ)) : HasSum (term f x c T) (integral f x c T) := by
  have hG : Continuous (fun t : ℝ => DirichletPerronContour.weight x (verticalPoint c t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hp : Continuous (fun t : ℝ => verticalPoint c t) := by unfold verticalPoint; fun_prop
    exact (DirichletPerronContour.weight_analyticAt x
      (Complex.ne_zero_of_re_pos (by simpa using hc))).continuousAt.comp hp.continuousAt
  have hs := HardySupport.SeriesInterchange.hasSum_intervalIntegral_mul
    (f := fun n t => LSeries.term f (verticalPoint c t) (n + 1))
    (u := fun n => ‖LSeries.term f (c : ℂ) (n + 1)‖) (hG.intervalIntegrable (-T) T)
    (fun n => by simpa only [id_eq] using (continuous_verticalTerm f c continuous_id (n + 1)).continuousOn)
    (mass_summable hf) (fun n t _ => (verticalTerm_norm f c t (n + 1)).le)
  have hL : ∀ t : ℝ, (∑' n, LSeries.term f (verticalPoint c t) (n + 1)) = LSeries f (verticalPoint c t) := by
    intro t
    have hh := (verticalTerm_summable hf t).tsum_eq_zero_add
    simpa only [LSeries.term_zero, zero_add, LSeries] using hh.symm
  simp only [hL] at hs
  have hs' := hs.mul_left (1 / (2 * Real.pi) : ℂ)
  convert hs' using 1
  funext n
  unfold term truncated vertical
  rw [← intervalIntegral.integral_const_mul]
  have he : (∫ t in -T..T, DirichletPerronContour.weight x (verticalPoint c t) *
      LSeries.term f (verticalPoint c t) (n + 1)) =
      f (n + 1) * ∫ t in -T..T, kernel (Real.log (x / (n + 1 : ℕ))) ((c : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [id_eq]
    rw [weighted_term_identity hx (by omega)]
    simp only [verticalPoint, mul_comm Complex.I]
  rw [intervalIntegral.integral_const_mul, he]
  ring

theorem log_pos_midpoint_iff (N n : ℕ) :
    0 < Real.log (((N : ℝ) + 1 / 2) / (n + 1 : ℕ)) ↔ n < N := by
  have hx : 0 < (N : ℝ) + 1 / 2 := by positivity
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_pos_iff (div_pos hx hn).le, one_lt_div hn]
  constructor
  · intro h
    by_contra he
    have hNat : N ≤ n := Nat.le_of_not_gt he
    have hh : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNat
    push_cast at h
    linarith
  · intro h
    have hh : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n + 1 ≤ N by omega)
    linarith

theorem hasSum_midpoint_main (f : ℕ → ℂ) (N : ℕ) :
    HasSum (fun n => if n < N then f (n + 1) else 0) (∑ n ∈ Finset.range N, f (n + 1)) := by
  have hs := hasSum_sum_of_ne_finset_zero (s := Finset.range N) (L := .unconditional ℕ)
    (f := fun n => if n < N then f (n + 1) else 0) (by
      intro n hn
      exact if_neg (by simpa only [Finset.mem_range] using hn))
  convert hs using 1
  apply Finset.sum_congr rfl
  intro n hn
  exact (if_pos (Finset.mem_range.mp hn)).symm

end HardyNearZeros.PerronSeriesExpansion
end
end

/-! ## HardyNearZeros.PerronSeriesError -/
section


/-! A quantitative truncated Perron formula at half-integer cutoffs. The
coarse error is sufficient when the contour height is quadratic in x. -/
noncomputable section
namespace HardyNearZeros.PerronSeriesError
open PerronSeriesExpansion HardySupport.PerronTruncation

theorem midpoint_term_error (f : ℕ → ℂ) (N n : ℕ) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖term f x c T n - (if n < N then f (n + 1) else 0)‖ ≤
      ((2 * x + 1) * x ^ c / (Real.pi * T)) * ‖LSeries.term f (c : ℂ) (n + 1)‖ := by
  dsimp only
  let x : ℝ := (N : ℝ) + 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hg := HardySupport.PerronMidpoint.half_integer_log_gap N (Nat.succ_pos n)
  change 1 / (2 * x + 1) ≤ |Real.log (x / (n + 1 : ℕ))| at hg
  have hden : 0 < 2 * x + 1 := by positivity
  have hell : Real.log (x / (n + 1 : ℕ)) ≠ 0 := by
    intro he
    rw [he, abs_zero] at hg
    linarith [one_div_pos.mpr hden]
  have hrec : 1 / |Real.log (x / (n + 1 : ℕ))| ≤ 2 * x + 1 := by
    have hh := one_div_le_one_div_of_le (one_div_pos.mpr hden) hg
    simpa only [one_div_one_div] using hh
  have hi := truncated_error hell hc hT
  have he : term f x c T n - (if n < N then f (n + 1) else 0) =
      f (n + 1) * (truncated (Real.log (x / (n + 1 : ℕ))) c T -
        (if 0 < Real.log (x / (n + 1 : ℕ)) then (1 : ℂ) else 0)) := by
    unfold term
    simp only [show (0 < Real.log (x / (n + 1 : ℕ))) ↔ n < N from log_pos_midpoint_iff N n]
    split_ifs <;> ring
  change ‖term f x c T n - (if n < N then f (n + 1) else 0)‖ ≤ _
  rw [he, norm_mul]
  have hnorm := mul_le_mul_of_nonneg_left hi (norm_nonneg (f (n + 1)))
  have hmajor : Real.exp (Real.log (x / (n + 1 : ℕ)) * c) /
      (Real.pi * T * |Real.log (x / (n + 1 : ℕ))|) ≤
      ((x / (n + 1 : ℕ)) ^ c / (Real.pi * T)) * (2 * x + 1) := by
    rw [← Real.rpow_def_of_pos (div_pos hx hn)]
    calc
      _ = ((x / (n + 1 : ℕ)) ^ c / (Real.pi * T)) * (1 / |Real.log (x / (n + 1 : ℕ))|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  have hh := hnorm.trans (mul_le_mul_of_nonneg_left hmajor (norm_nonneg (f (n + 1))))
  have hcalc : ‖f (n + 1)‖ * (((x / (n + 1 : ℕ)) ^ c / (Real.pi * T)) * (2 * x + 1)) =
      ((2 * x + 1) * x ^ c / (Real.pi * T)) * ‖LSeries.term f (c : ℂ) (n + 1)‖ := by
    rw [Real.div_rpow hx.le hn.le, LSeries.norm_term_eq]
    simp only [Nat.add_one_ne_zero, if_false, Complex.ofReal_re]
    ring
  exact hh.trans_eq hcalc

theorem midpoint_error (f : ℕ → ℂ) (N : ℕ) {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hf : LSeriesSummable f (c : ℂ)) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖integral f x c T - (∑ n ∈ Finset.range N, f (n + 1))‖ ≤
      ((2 * x + 1) * x ^ c / (Real.pi * T)) * mass f c := by
  let x : ℝ := (N : ℝ) + 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hdiff := (hasSum_terms (T := T) hx hc hf).sub (hasSum_midpoint_main f N)
  have hM := (mass_summable hf).mul_left ((2 * x + 1) * x ^ c / (Real.pi * T))
  have hb := tsum_of_norm_bounded hM.hasSum (midpoint_term_error f N · hc hT)
  rw [hdiff.tsum_eq] at hb
  simpa only [tsum_mul_left, mass] using hb

end HardyNearZeros.PerronSeriesError
end
end

/-! ## HardyNearZeros.CharacterPerronApproximation -/
section


/-! Quantitative truncated Perron approximation for the actual character
Mangoldt sum. No GRH or admitted classical theorem is used. -/
noncomputable section
namespace HardyNearZeros.CharacterPerronApproximation
open DirichletInterchange PerronSeriesExpansion
open scoped Topology
open Filter

def coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def characterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

def perron {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t in -T..T,
    DirichletPerronContour.integrand χ x (verticalPoint c t)

theorem coefficient_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {c : ℝ} (hc : 1 < c) :
    LSeriesSummable (coefficient χ) (c : ℂ) :=
  χ.LSeriesSummable_twist_vonMangoldt (by simpa using hc)

theorem prefix_eq_range {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    characterSum χ N = ∑ n ∈ Finset.range N, coefficient χ (n + 1) := by
  have hh : (∑ n ∈ Finset.range N, coefficient χ (n + 1)) =
      ∑ n ∈ Finset.Ioc 0 N, coefficient χ n := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]
  rw [hh, characterSum, ← Finset.Icc_add_one_left_eq_Ioc]
  apply Finset.sum_congr rfl
  intro n _
  exact mul_comm _ _

theorem perron_eq_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x T : ℝ) {c : ℝ} (hc : 1 < c) : perron χ x c T = integral (coefficient χ) x c T := by
  unfold perron integral
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have hs : 1 < (verticalPoint c t).re := by simpa using hc
  have hL : LSeries (coefficient χ) (verticalPoint c t) = -logDeriv χ.LFunction (verticalPoint c t) := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    simpa only [coefficient, neg_div] using χ.LSeries_twist_vonMangoldt_eq hs
  simp only [DirichletPerronContour.integrand, hL]

theorem mass_le {q : ℕ} (χ : DirichletCharacter ℂ q) {c : ℝ} (hc : 1 < c) :
    mass (coefficient χ) c ≤ mangoldtDirichletMass c := by
  apply Summable.tsum_le_tsum _ (mass_summable (coefficient_summable χ hc)) (mangoldt_mass_comparison hc).1
  intro n
  simpa only [DirichletMangoldtSeries.term, coefficient, Complex.ofReal_re] using
    DirichletMangoldtSeries.norm_term_le χ (c : ℂ) n

theorem midpoint_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ)
    {c T : ℝ} (hc : 1 < c) (hT : 0 < T) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖perron χ x c T - characterSum χ N‖ ≤
      ((2 * x + 1) * x ^ c / (Real.pi * T)) * mangoldtDirichletMass c := by
  dsimp only
  rw [perron_eq_integral χ _ _ hc, prefix_eq_range]
  have hh := PerronSeriesError.midpoint_error (coefficient χ) N (by linarith : 0 < c) hT
    (coefficient_summable χ hc)
  exact hh.trans (mul_le_mul_of_nonneg_left (mass_le χ hc) (by positivity))

def constant : ℝ := 6 * Real.exp 1 * mangoldtChebyshevConstant / Real.pi

theorem constant_pos : 0 < constant := by
  unfold constant
  have hm := mangoldtChebyshevConstant_pos
  positivity

theorem eventually_error : ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, x = (N : ℝ) + 1 / 2 →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), 0 < T →
      ‖perron χ x (1 + 1 / Real.log x) T - characterSum χ N‖ ≤ constant * x ^ 2 * Real.log x / T := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log, eventually_gt_atTop (2 : ℝ)] with x hm hx
  intro N hxN q _ χ T hT
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 1 < 1 + 1 / Real.log x := by linarith [one_div_pos.mpr hl]
  have hh := midpoint_error χ N hc hT
  dsimp only at hh
  rw [← hxN] at hh
  have hp : x ^ (1 + 1 / Real.log x) = Real.exp 1 * x := by
    rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
    have he : Real.log x * (1 / Real.log x) = 1 := by field_simp
    rw [he]
    ring
  rw [hp] at hh
  have hcoef : (2 * x + 1) * (Real.exp 1 * x) / (Real.pi * T) ≤
      (3 * x) * (Real.exp 1 * x) / (Real.pi * T) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith : 2 * x + 1 ≤ 3 * x) (by positivity)
  have hmass : 0 ≤ mangoldtDirichletMass (1 + 1 / Real.log x) :=
    tsum_nonneg (fun n => mangoldtDirichletWeight_nonneg _ n)
  have hb := mul_le_mul hcoef hm.2 hmass (by positivity : 0 ≤ (3 * x) * (Real.exp 1 * x) / (Real.pi * T))
  exact hh.trans (hb.trans_eq (by unfold constant; ring))

theorem eventually_quadratic_height_error : ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, x = (N : ℝ) + 1 / 2 →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖perron χ x (1 + 1 / Real.log x) (x ^ 2) - characterSum χ N‖ ≤ constant * Real.log x := by
  filter_upwards [eventually_error, eventually_gt_atTop (0 : ℝ)] with x he hx
  intro N hxN q _ χ
  have hh := he N hxN q χ (x ^ 2) (sq_pos_of_pos hx)
  exact hh.trans_eq (by field_simp <;> ring)

end HardyNearZeros.CharacterPerronApproximation
end
end

/-! ## HardyNearZeros.CharacterPerronBound -/
section




/-! Normalize the exact contour identity and bound all of its actual
terms at one common good height. No contour estimate is assumed. -/
noncomputable section
namespace HardyNearZeros.CharacterPerronBound
open Set DirichletGRHAnalytic CharacterHorizontalLogDerivative CharacterGoodHeights
open CharacterPerronHorizontal CharacterPerronApproximation

theorem rectangle_algebra (B A V U D Z : ℂ)
    (h : B - A + Complex.I * V - Complex.I * U =
      (2 * Real.pi * Complex.I) * (D - Z)) :
    (1 / (2 * Real.pi) : ℂ) * V - D =
      -Z + (1 / (2 * Real.pi) : ℂ) * (U + Complex.I * B - Complex.I * A) := by
  have hh : -Complex.I * B + Complex.I * A + V - U = (2 * Real.pi : ℂ) * (D - Z) := by
    calc
      _ = -Complex.I * (B - A + Complex.I * V - Complex.I * U) := by
        simp only [mul_sub, mul_add, neg_mul, ← mul_assoc, Complex.I_mul_I]
        ring
      _ = -Complex.I * ((2 * Real.pi * Complex.I) * (D - Z)) := by rw [h]
      _ = (2 * Real.pi : ℂ) * (D - Z) := by
        calc
          _ = (2 * Real.pi : ℂ) * (-(Complex.I * Complex.I)) * (D - Z) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp
  linear_combination hh

theorem normalization_norm_le_one : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact (div_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])

theorem rectangle_norm_bound (B A V U D Z : ℂ)
    (h : B - A + Complex.I * V - Complex.I * U =
      (2 * Real.pi * Complex.I) * (D - Z)) :
    ‖(1 / (2 * Real.pi) : ℂ) * V - D‖ ≤ ‖Z‖ + ‖U‖ + ‖B‖ + ‖A‖ := by
  rw [rectangle_algebra B A V U D Z h]
  have hi : ‖U + Complex.I * B - Complex.I * A‖ ≤ ‖U‖ + ‖B‖ + ‖A‖ := by
    apply (norm_sub_le _ _).trans
    simpa only [norm_mul, Complex.norm_I, one_mul] using
      add_le_add_right (norm_add_le U (Complex.I * B)) ‖Complex.I * A‖
  have hc := mul_le_mul normalization_norm_le_one hi (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hn := norm_add_le (-Z) ((1 / (2 * Real.pi) : ℂ) * (U + Complex.I * B - Complex.I * A))
  rw [norm_neg, norm_mul] at hn
  have he := add_le_add_left hc ‖Z‖
  norm_num only [one_mul] at he
  exact hn.trans (by linarith [he])

theorem perron_norm_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {x b t : ℝ} (hx : 0 < x) (hb : 1 < b) (hb2 : b ≤ 2) (ht : 0 < t)
    (hhor : ∀ σ ∈ Icc (3 / 8 : ℝ) 2,
      χ.LFunction (point σ t) ≠ 0 ∧ χ.LFunction (point σ (-t)) ≠ 0) :
    ‖perron χ x b t - principalIndicator χ * (x : ℂ)‖ ≤
      ‖CharacterShiftedPerron.zeroSum χ x t‖ + ‖CharacterPerronLeft.left χ x t‖ +
        ‖horizontal χ x b (-t)‖ + ‖horizontal χ x b t‖ := by
  have hh := CharacterShiftedPerron.contour_identity hGRH χ hx hb hb2 ht hhor
  change horizontal χ x b (-t) - horizontal χ x b t +
    Complex.I * (∫ y in -t..t, DirichletPerronContour.integrand χ x (point b y)) -
    Complex.I * CharacterPerronLeft.left χ x t = _ at hh
  have hp : perron χ x b t = (1 / (2 * Real.pi) : ℂ) *
      ∫ y in -t..t, DirichletPerronContour.integrand χ x (point b y) := by
    unfold perron
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    exact congrArg (DirichletPerronContour.integrand χ x) (by
      unfold DirichletInterchange.verticalPoint point
      rw [mul_comm Complex.I])
  rw [hp]
  exact rectangle_norm_bound _ _ _ _ _ _ hh

def contourConstant : ℝ := CharacterReciprocalZeros.reciprocalConstant +
  8 * CharacterPerronLeft.leftConstant + 4 * horizontalConstant

theorem contourConstant_pos : 0 < contourConstant := by
  unfold contourConstant
  have hz := CharacterReciprocalZeros.reciprocalConstant_pos
  have hl := CharacterPerronLeft.leftConstant_pos
  have hh := horizontalConstant_pos
  positivity

theorem exists_perron_bound {q : ℕ} [NeZero q] (hGRH : GRH) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 2 ≤ T) : ∃ t ∈ Ioo T (T + 1),
      ∀ x : ℝ, 1 ≤ x → x ^ 2 ≤ T → ∀ b : ℝ, 1 < b → b ≤ 2 →
        ‖perron χ x b t - principalIndicator χ * (x : ℂ)‖ ≤
          contourConstant * Real.sqrt x * (logHeight q T) ^ 2 := by
  obtain ⟨t, ht, hest, _⟩ := CharacterShiftedPerron.exists_contour_identity hGRH χ hT
  refine ⟨t, ht, ?_⟩
  intro x hx hxT b hb hb2
  have ht0 : 0 < t := by linarith [ht.1]
  have hh := perron_norm_bound hGRH χ (x := x) (by linarith) hb hb2 ht0
    (fun σ hσ => ⟨(hest σ hσ).1, (hest σ hσ).2.1⟩)
  have hz := CharacterReciprocalZeros.zeroSum_bound hGRH χ (by linarith : 0 < x) hT ht0.le ht.2.le
  have hl := CharacterPerronLeft.sqrt_bound hGRH χ hx hT ht0.le ht.2.le
  have htop := (horizontal_bound χ hx hT
    (by rw [abs_of_pos ht0]; exact ht.1.le) ⟨by linarith, hb2⟩ (fun σ hσ => (hest σ hσ).2.2.1)).trans
      (quadratic_height_comparison (q := q) (by linarith : 0 < T) hxT)
  have hbottom := (horizontal_bound χ hx hT
    (by rw [abs_neg, abs_of_pos ht0]; exact ht.1.le) ⟨by linarith, hb2⟩ (fun σ hσ => (hest σ hσ).2.2.2)).trans
      (quadratic_height_comparison (q := q) (by linarith : 0 < T) hxT)
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 4 * horizontalConstant * (logHeight q T) ^ 2 by
      have hC := horizontalConstant_pos
      positivity)
  unfold contourConstant
  nlinarith

end HardyNearZeros.CharacterPerronBound
end
end
