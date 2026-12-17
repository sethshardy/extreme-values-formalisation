import HardySupport.FiniteSingularityPatch
import HardySupport.MorseAmplitudeFamily

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.MorseAmplitudeResidual -/
section



/-! Uniform regularity of the removable residual amplitude for the actual
logarithmic Morse coordinate. No oscillatory estimate is assumed. -/
noncomputable section
namespace HardySupport.MorseAmplitudeResidual
open Set Filter Topology LogarithmicMorse MorseAmplitudeFamily

def denominator (u : ℝ) : ℝ := rootFactor u * deriv coordinate u
def inverseDenominator (u : ℝ) : ℝ := 1 / denominator u
def numerator (m : ℕ) (p : ℝ × ℝ) (u : ℝ) : ℝ := family m p u - deriv coordinate u
def residual (m : ℕ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  dslope (numerator m p) 1 u * inverseDenominator u

theorem denominator_one : denominator 1 = 1 := by
  simp [denominator, rootFactor_one, coordinate_hasDerivAt_one.deriv]

theorem inverse_analyticAt_one : AnalyticAt ℝ inverseDenominator 1 :=
  analyticAt_const.div (rootFactor_analyticAt_one.mul coordinate_analyticAt_one.deriv)
    (by change denominator 1 ≠ 0; rw [denominator_one]; norm_num)

theorem numerator_one (m : ℕ) (p : ℝ × ℝ) : numerator m p 1 = 0 := by
  simp [numerator, family_one, coordinate_hasDerivAt_one.deriv]

theorem fixed_geometry : ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < B ∧
    ∀ u ∈ Icc (1 - δ) (1 + δ),
      0 < u ∧ AnalyticAt ℝ coordinate u ∧ AnalyticAt ℝ inverseDenominator u ∧
      denominator u ≠ 0 ∧ 0 < deriv coordinate u ∧ coordinate u ^ 2 = 2 * entropy u ∧
      ‖inverseDenominator u‖ ≤ B ∧ ‖deriv inverseDenominator u‖ ≤ B ∧
      ‖deriv (deriv coordinate) u‖ ≤ B ∧ ‖deriv (deriv (deriv coordinate)) u‖ ≤ B := by
  have hd : AnalyticAt ℝ denominator 1 := rootFactor_analyticAt_one.mul coordinate_analyticAt_one.deriv
  have he : ∀ᶠ u : ℝ in 𝓝 1,
      0 < u ∧ AnalyticAt ℝ coordinate u ∧ AnalyticAt ℝ inverseDenominator u ∧
      denominator u ≠ 0 ∧ 0 < deriv coordinate u ∧ coordinate u ^ 2 = 2 * entropy u := by
    have hp : ∀ᶠ u : ℝ in 𝓝 1, 0 < deriv coordinate u :=
      coordinate_analyticAt_one.deriv.continuousAt.eventually
        (eventually_gt_nhds (by rw [coordinate_hasDerivAt_one.deriv]; norm_num : (0 : ℝ) < deriv coordinate 1))
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1),
      coordinate_analyticAt_one.eventually_analyticAt, inverse_analyticAt_one.eventually_analyticAt,
      hd.continuousAt.eventually_ne (by rw [denominator_one]; norm_num : denominator 1 ≠ 0),
      hp, quadratic_identity] with u hu hc hi hn hp hq
    exact ⟨hu, hc, hi, hn, hp, hq⟩
  obtain ⟨ε, hε, heε⟩ := Metric.eventually_nhds_iff.mp he
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hh : ∀ u ∈ Icc (1 - δ) (1 + δ),
      0 < u ∧ AnalyticAt ℝ coordinate u ∧ AnalyticAt ℝ inverseDenominator u ∧
      denominator u ≠ 0 ∧ 0 < deriv coordinate u ∧ coordinate u ^ 2 = 2 * entropy u := by
    intro u hu
    apply heε
    rw [Real.dist_eq]
    have ha : |u - 1| ≤ δ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ha.trans_lt (by dsimp [δ]; linarith [min_le_left (ε / 2) (1 / 2)])
  let weight := fun u => ‖inverseDenominator u‖ + ‖deriv inverseDenominator u‖ +
      ‖deriv (deriv coordinate) u‖ + ‖deriv (deriv (deriv coordinate)) u‖
  have hc : ContinuousOn weight (Icc (1 - δ) (1 + δ)) := by
    intro u hu
    have hg := hh u hu
    exact (((hg.2.2.1.continuousAt.norm.add hg.2.2.1.deriv.continuousAt.norm).add
      hg.2.1.deriv.deriv.continuousAt.norm).add
      hg.2.1.deriv.deriv.deriv.continuousAt.norm).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨δ, max 1 B, hδ, hδ2, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro u hu
  obtain ⟨hu0, hc, hi, hn, hp, hq⟩ := hh u hu
  have hb := hB u hu
  change |‖inverseDenominator u‖ + ‖deriv inverseDenominator u‖ +
    ‖deriv (deriv coordinate) u‖ + ‖deriv (deriv (deriv coordinate)) u‖| ≤ B at hb
  rw [abs_of_nonneg (by positivity)] at hb
  refine ⟨hu0, hc, hi, hn, hp, hq, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [norm_nonneg (inverseDenominator u), norm_nonneg (deriv inverseDenominator u),
      norm_nonneg (deriv (deriv coordinate) u), norm_nonneg (deriv (deriv (deriv coordinate)) u),
      le_max_right (1 : ℝ) B]

theorem residual_identity (m : ℕ) (p : ℝ × ℝ) {u : ℝ} (hn : denominator u ≠ 0) :
    family m p u - deriv coordinate u =
      coordinate u * deriv coordinate u * residual m p u := by
  have hh : (u - 1) * dslope (numerator m p) 1 u = numerator m p u := by
    simpa only [smul_eq_mul, numerator_one, sub_zero] using sub_smul_dslope (numerator m p) 1 u
  have he : coordinate u * deriv coordinate u * residual m p u =
      (u - 1) * dslope (numerator m p) 1 u := by
    change ((u - 1) * rootFactor u) * deriv coordinate u *
      (dslope (numerator m p) 1 u * (1 / (rootFactor u * deriv coordinate u))) = _
    obtain ⟨hr, hd⟩ := mul_ne_zero_iff.mp hn
    field_simp [hr, hd] <;> ring
  rw [he]
  exact hh.symm

theorem uniform_residual_bounds (m : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (1 - δ) (1 + δ),
      AnalyticAt ℝ (residual m (σ, ell)) u ∧
      ‖residual m (σ, ell) u‖ ≤ C ∧ ‖deriv (residual m (σ, ell)) u‖ ≤ C ∧
      family m (σ, ell) u - deriv coordinate u =
        coordinate u * deriv coordinate u * residual m (σ, ell) u := by
  obtain ⟨δ, B, hδ, hδ2, hB, hg⟩ := fixed_geometry
  obtain ⟨M, hM, hf⟩ := uniform_derivative_bounds m
  refine ⟨δ, 2 * (M + B) * B, hδ, hδ2, by positivity, ?_⟩
  intro σ hσ ell hell u hu
  let p : ℝ × ℝ := (σ, ell)
  have hone : (1 : ℝ) ∈ Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have hsub : uIcc 1 u ⊆ Icc (1 - δ) (1 + δ) := uIcc_subset_Icc hone hu
  have hsmall : ∀ x ∈ Icc (1 - δ) (1 + δ), x ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hNa : ∀ x ∈ Icc (1 - δ) (1 + δ), AnalyticAt ℝ (numerator m p) x := by
    intro x hx
    exact (family_analyticAt m p (hg x hx).1).sub (hg x hx).2.1.deriv
  have hN1 : ∀ x ∈ uIcc 1 u, ‖deriv (numerator m p) x‖ ≤ M + B := by
    intro x hx
    have hx' := hsub hx
    have he : deriv (numerator m p) x = first m p x - deriv (deriv coordinate) x :=
      (((family_analyticAt m p (hg x hx').1).differentiableAt.hasDerivAt).sub
        (hg x hx').2.1.deriv.differentiableAt.hasDerivAt).deriv
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hf σ hσ ell hell x (hsmall x hx')).1
      (hg x hx').2.2.2.2.2.2.2.2.1)
  have hN2 : ∀ x ∈ uIcc 1 u, ‖deriv (deriv (numerator m p)) x‖ ≤ M + B := by
    intro x hx
    have hx' := hsub hx
    have he : deriv (deriv (numerator m p)) x = second m p x - deriv (deriv (deriv coordinate)) x := by
      have hEq : deriv (numerator m p) =ᶠ[𝓝 x]
          (fun y => first m p y - deriv (deriv coordinate) y) := by
        filter_upwards [(family_analyticAt m p (hg x hx').1).eventually_analyticAt,
          (hg x hx').2.1.eventually_analyticAt] with y hy hc
        exact (hy.differentiableAt.hasDerivAt.sub hc.deriv.differentiableAt.hasDerivAt).deriv
      have hd := ((family_analyticAt m p (hg x hx').1).deriv.differentiableAt.hasDerivAt.sub
        (hg x hx').2.1.deriv.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq hEq
      exact hd.deriv
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hf σ hσ ell hell x (hsmall x hx')).2
      (hg x hx').2.2.2.2.2.2.2.2.2)
  have hD := DividedSlopeBounds.value_bound (fun x hx => (hNa x (hsub hx)).differentiableAt) hN1
  have hD' := DividedSlopeBounds.derivative_bound (by positivity : 0 ≤ M + B)
    (hNa 1 hone) (fun x hx => hNa x (hsub hx)) hN2
  have hDa := DividedSlopeBounds.analyticAt_dslope (hNa 1 hone) (hNa u hu)
  have hgu := hg u hu
  have hv : ‖residual m p u‖ ≤ (M + B) * B := by
    rw [residual, norm_mul]
    exact mul_le_mul hD hgu.2.2.2.2.2.2.1 (norm_nonneg _) (by positivity)
  have hv' : ‖deriv (residual m p) u‖ ≤ 2 * (M + B) * B := by
    have he := (hDa.differentiableAt.hasDerivAt.mul hgu.2.2.1.differentiableAt.hasDerivAt).deriv
    rw [show deriv (residual m p) u = _ from he]
    have h1 := mul_le_mul hD' hgu.2.2.2.2.2.2.1 (norm_nonneg _) (by positivity : 0 ≤ M + B)
    have h2 := mul_le_mul hD hgu.2.2.2.2.2.2.2.1 (norm_nonneg _) (by positivity : 0 ≤ M + B)
    calc
      _ ≤ ‖deriv (dslope (numerator m p) 1) u‖ * ‖inverseDenominator u‖ +
          ‖dslope (numerator m p) 1 u‖ * ‖deriv inverseDenominator u‖ := by
        simpa only [norm_mul] using norm_add_le
          (deriv (dslope (numerator m p) 1) u * inverseDenominator u)
          (dslope (numerator m p) 1 u * deriv inverseDenominator u)
      _ ≤ _ := by nlinarith
  exact ⟨hDa.mul hgu.2.2.1, by nlinarith [mul_pos (add_pos hM hB) hB], hv',
    residual_identity m p hgu.2.2.2.1⟩

end HardySupport.MorseAmplitudeResidual
end
end

/-! ## HardySupport.MorseCompactAmplitude -/
section



/-! Uniform MorseAmplitudeResidual.residual control on compact positive intervals containing one. -/
noncomputable section
namespace HardySupport.MorseCompactAmplitude
open Set Filter Topology LogarithmicMorse MorseAmplitudeFamily MorseAmplitudeResidual

theorem compact_derivative_bounds (m : ℕ) {l h : ℝ} (hl : 0 < l) : ∃ M : ℝ, 0 < M ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc l h,
      ‖first m (σ, ell) u‖ ≤ M ∧ ‖second m (σ, ell) u‖ ≤ M := by
  let S : Set ((ℝ × ℝ) × ℝ) := (Icc 0 2 ×ˢ Icc 0 1) ×ˢ Icc l h
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × ℝ =>
      ‖first m z.1 z.2‖ + ‖second m z.1 z.2‖) S := by
    intro z hz
    have hu : 0 < z.2 := hl.trans_le hz.2.1
    exact ((first_joint_smooth m z.1 hu).continuousAt.norm.add
      (second_joint_smooth m z.1 hu).continuousAt.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro σ hσ ell hell u hu
  have hh := hM ((σ, ell), u) ⟨⟨hσ, hell⟩, hu⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  constructor <;> nlinarith [norm_nonneg (first m (σ, ell) u), norm_nonneg (second m (σ, ell) u), le_max_right (1 : ℝ) M]

theorem inverse_analyticAt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ inverseDenominator u := by
  have hd : denominator u ≠ 0 := mul_ne_zero (LogarithmicMorseGlobal.rootFactor_pos u).ne'
    (LogarithmicMorseGlobal.derivative_pos hu).ne'
  exact analyticAt_const.div ((LogarithmicMorseGlobal.rootFactor_analyticAt hu).mul
    (LogarithmicMorseGlobal.coordinate_analyticAt hu).deriv) hd

theorem compact_geometry {l h : ℝ} (hl : 0 < l) : ∃ B : ℝ, 0 < B ∧
    ∀ u ∈ Icc l h,
      0 < u ∧ AnalyticAt ℝ coordinate u ∧ AnalyticAt ℝ inverseDenominator u ∧
      denominator u ≠ 0 ∧ 0 < deriv coordinate u ∧ coordinate u ^ 2 = 2 * entropy u ∧
      ‖inverseDenominator u‖ ≤ B ∧ ‖deriv inverseDenominator u‖ ≤ B ∧
      ‖deriv (deriv coordinate) u‖ ≤ B ∧ ‖deriv (deriv (deriv coordinate)) u‖ ≤ B := by
  let weight := fun u => ‖inverseDenominator u‖ + ‖deriv inverseDenominator u‖ +
      ‖deriv (deriv coordinate) u‖ + ‖deriv (deriv (deriv coordinate)) u‖
  have hc : ContinuousOn weight (Icc l h) := by
    intro u hu
    have hu0 := hl.trans_le hu.1
    have hi := inverse_analyticAt hu0
    have hq := LogarithmicMorseGlobal.coordinate_analyticAt hu0
    exact (((hi.continuousAt.norm.add hi.deriv.continuousAt.norm).add
      hq.deriv.deriv.continuousAt.norm).add hq.deriv.deriv.deriv.continuousAt.norm).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 B, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro u hu
  have hu0 := hl.trans_le hu.1
  have hb := hB u hu
  change |‖inverseDenominator u‖ + ‖deriv inverseDenominator u‖ +
    ‖deriv (deriv coordinate) u‖ + ‖deriv (deriv (deriv coordinate)) u‖| ≤ B at hb
  rw [abs_of_nonneg (by positivity)] at hb
  refine ⟨hu0, LogarithmicMorseGlobal.coordinate_analyticAt hu0, inverse_analyticAt hu0,
    mul_ne_zero (LogarithmicMorseGlobal.rootFactor_pos u).ne' (LogarithmicMorseGlobal.derivative_pos hu0).ne',
    LogarithmicMorseGlobal.derivative_pos hu0, LogarithmicMorseGlobal.quadratic_identity hu0, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [norm_nonneg (inverseDenominator u), norm_nonneg (deriv inverseDenominator u),
      norm_nonneg (deriv (deriv coordinate) u), norm_nonneg (deriv (deriv (deriv coordinate)) u),
      le_max_right (1 : ℝ) B]

theorem uniform_residual_bounds_on (m : ℕ) {l h : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (h1h : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc l h,
      AnalyticAt ℝ (MorseAmplitudeResidual.residual m (σ, ell)) u ∧
      ‖MorseAmplitudeResidual.residual m (σ, ell) u‖ ≤ C ∧ ‖deriv (MorseAmplitudeResidual.residual m (σ, ell)) u‖ ≤ C ∧
      family m (σ, ell) u - deriv coordinate u =
        coordinate u * deriv coordinate u * MorseAmplitudeResidual.residual m (σ, ell) u := by
  obtain ⟨B, hB, hg⟩ := compact_geometry hl
  obtain ⟨M, hM, hf⟩ := compact_derivative_bounds m hl
  refine ⟨2 * (M + B) * B, by positivity, ?_⟩
  intro σ hσ ell hell u hu
  let p : ℝ × ℝ := (σ, ell)
  have hone : (1 : ℝ) ∈ Icc l h := ⟨hl1, h1h⟩
  have hsub : uIcc 1 u ⊆ Icc l h := uIcc_subset_Icc hone hu
  have hNa : ∀ x ∈ Icc l h, AnalyticAt ℝ (numerator m p) x := by
    intro x hx
    exact (family_analyticAt m p (hg x hx).1).sub (hg x hx).2.1.deriv
  have hN1 : ∀ x ∈ uIcc 1 u, ‖deriv (numerator m p) x‖ ≤ M + B := by
    intro x hx
    have hx' := hsub hx
    have he : deriv (numerator m p) x = first m p x - deriv (deriv coordinate) x :=
      (((family_analyticAt m p (hg x hx').1).differentiableAt.hasDerivAt).sub
        (hg x hx').2.1.deriv.differentiableAt.hasDerivAt).deriv
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hf σ hσ ell hell x hx').1
      (hg x hx').2.2.2.2.2.2.2.2.1)
  have hN2 : ∀ x ∈ uIcc 1 u, ‖deriv (deriv (numerator m p)) x‖ ≤ M + B := by
    intro x hx
    have hx' := hsub hx
    have he : deriv (deriv (numerator m p)) x = second m p x - deriv (deriv (deriv coordinate)) x := by
      have hEq : deriv (numerator m p) =ᶠ[𝓝 x]
          (fun y => first m p y - deriv (deriv coordinate) y) := by
        filter_upwards [(family_analyticAt m p (hg x hx').1).eventually_analyticAt,
          (hg x hx').2.1.eventually_analyticAt] with y hy hc
        exact (hy.differentiableAt.hasDerivAt.sub hc.deriv.differentiableAt.hasDerivAt).deriv
      have hd := ((family_analyticAt m p (hg x hx').1).deriv.differentiableAt.hasDerivAt.sub
        (hg x hx').2.1.deriv.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq hEq
      exact hd.deriv
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hf σ hσ ell hell x hx').2
      (hg x hx').2.2.2.2.2.2.2.2.2)
  have hD := DividedSlopeBounds.value_bound (fun x hx => (hNa x (hsub hx)).differentiableAt) hN1
  have hD' := DividedSlopeBounds.derivative_bound (by positivity : 0 ≤ M + B)
    (hNa 1 hone) (fun x hx => hNa x (hsub hx)) hN2
  have hDa := DividedSlopeBounds.analyticAt_dslope (hNa 1 hone) (hNa u hu)
  have hgu := hg u hu
  have hv : ‖MorseAmplitudeResidual.residual m p u‖ ≤ (M + B) * B := by
    rw [MorseAmplitudeResidual.residual, norm_mul]
    exact mul_le_mul hD hgu.2.2.2.2.2.2.1 (norm_nonneg _) (by positivity)
  have hv' : ‖deriv (MorseAmplitudeResidual.residual m p) u‖ ≤ 2 * (M + B) * B := by
    have he := (hDa.differentiableAt.hasDerivAt.mul hgu.2.2.1.differentiableAt.hasDerivAt).deriv
    rw [show deriv (MorseAmplitudeResidual.residual m p) u = _ from he]
    have h1 := mul_le_mul hD' hgu.2.2.2.2.2.2.1 (norm_nonneg _) (by positivity : 0 ≤ M + B)
    have h2 := mul_le_mul hD hgu.2.2.2.2.2.2.2.1 (norm_nonneg _) (by positivity : 0 ≤ M + B)
    calc
      _ ≤ ‖deriv (dslope (numerator m p) 1) u‖ * ‖inverseDenominator u‖ +
          ‖dslope (numerator m p) 1 u‖ * ‖deriv inverseDenominator u‖ := by
        simpa only [norm_mul] using norm_add_le
          (deriv (dslope (numerator m p) 1) u * inverseDenominator u)
          (dslope (numerator m p) 1 u * deriv inverseDenominator u)
      _ ≤ _ := by nlinarith
  exact ⟨hDa.mul hgu.2.2.1, by nlinarith [mul_pos (add_pos hM hB) hB], hv',
    residual_identity m p hgu.2.2.2.1⟩

end HardySupport.MorseCompactAmplitude
end
end
