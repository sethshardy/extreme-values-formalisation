import Mathlib

/-! Exact scalar complex ODE propagation on a compact real interval. -/
noncomputable section
namespace HardySupport.ScalarComplexODE
open Complex Set MeasureTheory intervalIntegral

theorem terminal_eq (f e : ℝ → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (he : ContinuousOn e (Icc 0 b))
    (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (e x * f x) x) :
    f b = f 0 * Complex.exp (∫ x in 0..b, e x) := by
  let c : ℝ → ℝ := fun x => max 0 (min b x)
  have hc : ∀ x : ℝ, c x ∈ Icc 0 b := by
    intro x
    exact ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  have hceq : ∀ x ∈ Icc 0 b, c x = x := by
    intro x hx
    simp only [c, min_eq_right hx.2, max_eq_right hx.1]
  let g : ℝ → ℂ := fun x => e (c x)
  have hg : Continuous g := he.comp_continuous (by unfold c; fun_prop) hc
  let A : ℝ → ℂ := fun x => ∫ t in 0..x, g t
  let F : ℝ → ℂ := fun x => f x * Complex.exp (-A x)
  have hA : ∀ x : ℝ, HasDerivAt A (g x) x := by
    intro x
    exact integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hF : ∀ x ∈ Icc 0 b, HasDerivAt F 0 x := by
    intro x hx
    have hh := (hf x hx).mul (hA x).neg.cexp
    convert hh using 1
    dsimp only [g]
    rw [hceq x hx]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (f := F) (f' := fun _ => (0 : ℂ))
    (fun x hx => hF x (by simpa only [uIcc_of_le hb] using hx)) (intervalIntegrable_const)
  have hends : f b * Complex.exp (-A b) = f 0 := by
    have hh : F b = F 0 := sub_eq_zero.mp (by simpa using hftc.symm)
    simpa [F, A] using hh
  have hInt : A b = ∫ x in 0..b, e x := by
    apply integral_congr
    intro x hx
    have hx' : x ∈ Icc 0 b := by simpa only [uIcc_of_le hb] using hx
    simp only [g, hceq x hx']
  calc
    f b = f b * (Complex.exp (-A b) * Complex.exp (A b)) := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = (f b * Complex.exp (-A b)) * Complex.exp (A b) := by ring
    _ = f 0 * Complex.exp (A b) := by rw [hends]
    _ = _ := by rw [hInt]

theorem initial_eq (f e : ℝ → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (he : ContinuousOn e (Icc 0 b))
    (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (e x * f x) x) :
    f 0 = f b * Complex.exp (-(∫ x in 0..b, e x)) := by
  rw [terminal_eq f e hb he hf, mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

theorem norm_terminal_sub_initial_le (f e : ℝ → ℂ) {b K : ℝ} (hb : 0 ≤ b)
    (he : ContinuousOn e (Icc 0 b))
    (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (e x * f x) x)
    (hK : ‖∫ x in 0..b, e x‖ ≤ K) (hK1 : K ≤ 1) :
    ‖f b - f 0‖ ≤ ‖f 0‖ * (2 * K) := by
  rw [terminal_eq f e hb he hf,
    show f 0 * Complex.exp (∫ x in 0..b, e x) - f 0 =
      f 0 * (Complex.exp (∫ x in 0..b, e x) - 1) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((Complex.norm_exp_sub_one_le (hK.trans hK1)).trans (by linarith)) (norm_nonneg _)

theorem norm_initial_sub_terminal_le (f e : ℝ → ℂ) {b K : ℝ} (hb : 0 ≤ b)
    (he : ContinuousOn e (Icc 0 b))
    (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (e x * f x) x)
    (hK : ‖∫ x in 0..b, e x‖ ≤ K) (hK1 : K ≤ 1) :
    ‖f 0 - f b‖ ≤ ‖f b‖ * (2 * K) := by
  rw [initial_eq f e hb he hf,
    show f b * Complex.exp (-(∫ x in 0..b, e x)) - f b =
      f b * (Complex.exp (-(∫ x in 0..b, e x)) - 1) by ring, norm_mul]
  have hk : ‖-(∫ x in 0..b, e x)‖ ≤ K := by simpa only [norm_neg] using hK
  exact mul_le_mul_of_nonneg_left
    ((Complex.norm_exp_sub_one_le (hk.trans hK1)).trans (by simpa only [norm_neg] using mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2)))
    (norm_nonneg _)

end HardySupport.ScalarComplexODE
