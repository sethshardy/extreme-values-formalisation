import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.ComplexGaussianTail -/
section


/-! Gaussian tail estimates uniform up to the imaginary axis. All integrals at
zero damping are finite interval integrals, not totalised integrals on the line. -/
noncomputable section
namespace HardySupport.ComplexGaussianTail
open Complex Set MeasureTheory intervalIntegral

def gaussian (b : ℂ) (t : ℝ) : ℂ := Complex.exp (-b * (t : ℂ) ^ 2)

theorem continuous_gaussian (b : ℂ) : Continuous (gaussian b) := by unfold gaussian; fun_prop

theorem gaussian_hasDerivAt (b : ℂ) (t : ℝ) :
    HasDerivAt (gaussian b) ((-2 * b * (t : ℂ)) * gaussian b t) t := by
  have hh := ((((hasDerivAt_id (t : ℂ)).pow 2).const_mul (-b)).cexp).comp_ofReal
  convert hh using 1 <;> simp [gaussian, Pi.pow_apply] <;> ring

theorem norm_gaussian_le {b : ℂ} (hb : 0 ≤ b.re) (t : ℝ) : ‖gaussian b t‖ ≤ 1 := by
  rw [gaussian, Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have h : (-b * (t : ℂ) ^ 2).re = -b.re * t ^ 2 := by
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [h]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg t)

theorem inverse_square_integral {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) :
    (∫ t in R..S, 1 / t ^ 2) = 1 / R - 1 / S := by
  have hd : ∀ t ∈ uIcc R S, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := hR.trans_le ((uIcc_of_le hRS ▸ ht).1)
    convert ((hasDerivAt_id t).inv ht0.ne').neg using 1
    · funext x
      simp only [Pi.neg_apply, Pi.inv_apply, id_eq, one_div]
    · simp only [id_eq, one_mul, neg_div, neg_neg, one_div]
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume R S := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (continuous_id.pow 2).continuousOn
    intro t ht
    have ht0 : 0 < t := hR.trans_le ((uIcc_of_le hRS ▸ ht).1)
    positivity
  simpa [sub_eq_add_neg, add_comm] using integral_eq_sub_of_hasDerivAt hd hi

theorem divided_gaussian_derivative {b : ℂ} (hb : b ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => gaussian b x / (-2 * b * (x : ℂ)))
      (gaussian b t + gaussian b t / (2 * b * (t : ℂ) ^ 2)) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hlin : HasDerivAt (fun x : ℝ => -2 * b * (x : ℂ)) (-2 * b) t := by
    convert ((hasDerivAt_id (t : ℂ)).const_mul (-2 * b)).comp_ofReal using 1 <;> simp
  have hh := (gaussian_hasDerivAt b t).div hlin
    (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hb) ht0)
  convert hh using 1
  field_simp [hb, ht0] <;> ring

theorem finite_tail_identity {b : ℂ} (hb : b ≠ 0) {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) :
    (∫ t in R..S, gaussian b t) =
      gaussian b S / (-2 * b * (S : ℂ)) - gaussian b R / (-2 * b * (R : ℂ)) -
        ∫ t in R..S, gaussian b t / (2 * b * (t : ℂ) ^ 2) := by
  have hc : ContinuousOn (fun t : ℝ => gaussian b t / (2 * b * (t : ℂ) ^ 2)) (uIcc R S) := by
    apply ContinuousOn.div (continuous_gaussian b).continuousOn (by fun_prop)
    intro t ht
    have ht0 : 0 < t := hR.trans_le ((uIcc_of_le hRS ▸ ht).1)
    have hc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 2 hc)
  have hd := integral_eq_sub_of_hasDerivAt (a := R) (b := S)
    (fun t ht => divided_gaussian_derivative hb (hR.trans_le ((uIcc_of_le hRS ▸ ht).1)))
    (((continuous_gaussian b).intervalIntegrable R S).add hc.intervalIntegrable)
  rw [intervalIntegral.integral_add ((continuous_gaussian b).intervalIntegrable R S) hc.intervalIntegrable] at hd
  linear_combination hd

theorem finite_tail_bound {b : ℂ} (hb : 0 ≤ b.re) (hb0 : b ≠ 0)
    {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) :
    ‖∫ t in R..S, gaussian b t‖ ≤ 1 / (‖b‖ * R) := by
  have hS : 0 < S := hR.trans_le hRS
  have hbN : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hpoint : ∀ t : ℝ, 0 < t → ‖gaussian b t / (-2 * b * (t : ℂ))‖ ≤ 1 / (2 * ‖b‖ * t) := by
    intro t ht
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (norm_gaussian_le hb t) (by positivity)
  have hi : ‖∫ t in R..S, gaussian b t / (2 * b * (t : ℂ) ^ 2)‖ ≤
      (1 / (2 * ‖b‖)) * (1 / R - 1 / S) := by
    calc
      _ ≤ ∫ t in R..S, (1 / (2 * ‖b‖)) * (1 / t ^ 2) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hRS
        · filter_upwards [] with t ht
          rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (hR.trans ht.1)]
          calc
            _ ≤ 1 / (2 * ‖b‖ * t ^ 2) :=
              div_le_div_of_nonneg_right (norm_gaussian_le hb t) (by positivity)
            _ = _ := by ring
        · apply ContinuousOn.intervalIntegrable
          apply continuousOn_const.mul
          apply ContinuousOn.div continuousOn_const (continuous_id.pow 2).continuousOn
          intro t ht
          have ht0 : 0 < t := hR.trans_le ((uIcc_of_le hRS ▸ ht).1)
          positivity
      _ = _ := by rw [intervalIntegral.integral_const_mul, inverse_square_integral hR hRS]
  rw [finite_tail_identity hb0 hR hRS]
  have hn := norm_sub_le (gaussian b S / (-2 * b * (S : ℂ)) - gaussian b R / (-2 * b * (R : ℂ)))
    (∫ t in R..S, gaussian b t / (2 * b * (t : ℂ) ^ 2))
  have hn' := norm_sub_le (gaussian b S / (-2 * b * (S : ℂ))) (gaussian b R / (-2 * b * (R : ℂ)))
  have hsum : 1 / (2 * ‖b‖ * S) + 1 / (2 * ‖b‖ * R) +
      (1 / (2 * ‖b‖)) * (1 / R - 1 / S) = 1 / (‖b‖ * R) := by ring
  linarith [hpoint S hS, hpoint R hR]

end HardySupport.ComplexGaussianTail
end
end

/-! ## HardySupport.ComplexGaussianLimit -/
section


/-! Removal of real damping in a finite Gaussian integral, and the quantitative
half-line Gaussian remainder where Mathlib's absolutely convergent formula applies. -/
noncomputable section
namespace HardySupport.ComplexGaussianLimit
open ComplexGaussianTail Complex Set Filter Topology MeasureTheory intervalIntegral

def halfMain (b : ℂ) : ℂ := ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) / 2

theorem half_line_tendsto {b : ℂ} (hb : 0 < b.re) :
    Tendsto (fun S : ℝ => ∫ t in 0..S, gaussian b t) atTop (𝓝 (halfMain b)) := by
  have hh := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrable_cexp_neg_mul_sq hb).integrableOn tendsto_id
  simpa only [gaussian, integral_gaussian_complex_Ioi hb, halfMain] using hh

theorem half_error_bound {b : ℂ} (hb : 0 < b.re) {R : ℝ} (hR : 0 < R) :
    ‖(∫ t in 0..R, gaussian b t) - halfMain b‖ ≤ 1 / (‖b‖ * R) := by
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  have ht := ((half_line_tendsto hb).sub_const (∫ t in 0..R, gaussian b t)).norm
  have he : ∀ᶠ S : ℝ in atTop,
      ‖(∫ t in 0..S, gaussian b t) - (∫ t in 0..R, gaussian b t)‖ ≤ 1 / (‖b‖ * R) := by
    filter_upwards [eventually_ge_atTop R] with S hRS
    have hh := integral_add_adjacent_intervals (μ := volume) ((continuous_gaussian b).intervalIntegrable 0 R)
      ((continuous_gaussian b).intervalIntegrable R S)
    have hid : (∫ t in 0..S, gaussian b t) - (∫ t in 0..R, gaussian b t) = ∫ t in R..S, gaussian b t := by
      linear_combination -hh
    rw [hid]
    exact finite_tail_bound hb.le hb0 hR hRS
  have hh := le_of_tendsto_of_tendsto ht tendsto_const_nhds he
  rw [norm_sub_rev] at hh
  exact hh

theorem damping_identity (b : ℂ) (ε t : ℝ) :
    gaussian (b + (ε : ℂ)) t = gaussian b t * (Real.exp (-ε * t ^ 2) : ℂ) := by
  rw [Complex.ofReal_exp, gaussian, gaussian, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem damping_pointwise_bound {b : ℂ} (hb : 0 ≤ b.re) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    ‖gaussian (b + (ε : ℂ)) t - gaussian b t‖ ≤ ε * t ^ 2 := by
  have hv : 0 ≤ ε * t ^ 2 := mul_nonneg hε (sq_nonneg _)
  have he : Real.exp (-ε * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hl := Real.add_one_le_exp (-ε * t ^ 2)
  have ha : |Real.exp (-ε * t ^ 2) - 1| ≤ ε * t ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [damping_identity, show gaussian b t * (Real.exp (-ε * t ^ 2) : ℂ) - gaussian b t =
      gaussian b t * ((Real.exp (-ε * t ^ 2) : ℂ) - 1) by ring, norm_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (norm_gaussian_le hb t) ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem damping_integral_bound {b : ℂ} (hb : 0 ≤ b.re) {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    ‖(∫ t in 0..R, gaussian (b + (ε : ℂ)) t) - (∫ t in 0..R, gaussian b t)‖ ≤ ε * R ^ 3 := by
  rw [← intervalIntegral.integral_sub ((continuous_gaussian _).intervalIntegrable 0 R)
    ((continuous_gaussian _).intervalIntegrable 0 R)]
  have hi := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
    (f := fun t => gaussian (b + (ε : ℂ)) t - gaussian b t) (C := ε * R ^ 2)
    (fun t ht => by
      have ht' : t ∈ Ioc 0 R := by simpa only [uIoc_of_le hR] using ht
      exact (damping_pointwise_bound hb hε t).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.1.le ht'.2 2) hε))
  have he : (ε * R ^ 2) * |R - 0| = ε * R ^ 3 := by rw [sub_zero, abs_of_nonneg hR]; ring
  exact hi.trans_eq he

theorem damping_integral_tendsto {b : ℂ} (hb : 0 ≤ b.re) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ t in 0..R, gaussian (b + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) t)
      atTop (𝓝 (∫ t in 0..R, gaussian b t)) := by
  have hu : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * R ^ 3) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (R ^ 3)
  have hd : Tendsto (fun n : ℕ =>
      (∫ t in 0..R, gaussian (b + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) t) -
      (∫ t in 0..R, gaussian b t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _)
      (fun n => damping_integral_bound hb (by positivity) hR) hu
  simpa only [sub_add_cancel, zero_add] using hd.add_const (∫ t in 0..R, gaussian b t)

end HardySupport.ComplexGaussianLimit
end
end
