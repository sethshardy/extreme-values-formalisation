import HardySupport.RectangleResidues
import HardySupport.WeightedLogDerivativeRegularPart

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.PerronKernelBounds -/
section



/-! Finite-contour estimates for the classical Perron kernel. All vertical
integrals are finite; absolute integrability on the infinite line is not used. -/
noncomputable section
namespace HardySupport.PerronKernelBounds
open Set MeasureTheory Filter Topology RectangleBoundary RectangleResidues

def kernel (ell : ℝ) (s : ℂ) : ℂ := Complex.exp ((ell : ℂ) * s) / s
def horizontal (ell a b t : ℝ) : ℂ := ∫ u in a..b, kernel ell ((u : ℂ) + (t : ℂ) * Complex.I)
def vertical (ell c T : ℝ) : ℂ := ∫ t in -T..T, kernel ell ((c : ℂ) + (t : ℂ) * Complex.I)

theorem analyticAt_kernel (ell : ℝ) {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℂ (kernel ell) s :=
  ((Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)).div analyticAt_id hs

theorem kernel_regular_part (ell : ℝ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
    (fun s => kernel ell s - 1 / s) =ᶠ[𝓝[≠] 0] G := by
  let f := fun s : ℂ => Complex.exp ((ell : ℂ) * s)
  have hf : AnalyticAt ℂ f 0 := (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  refine ⟨dslope f 0, WeightedLogDerivativeRegularPart.analyticAt_dslope hf, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dslope_of_ne f hs]
  simp only [slope_def_field, sub_zero]
  change Complex.exp ((ell : ℂ) * s) / s - 1 / s = (Complex.exp ((ell : ℂ) * s) - Complex.exp ((ell : ℂ) * 0)) / s
  simp only [mul_zero, Complex.exp_zero]
  ring

theorem rectangle_pole {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) (ell : ℝ) :
    RectangleKernel.boundaryIntegral (kernel ell) a b (-T) T = 2 * Real.pi * Complex.I := by
  have hh := integral_eq_sum_residues (s := ({0} : Finset ℂ)) (fun _ => (1 : ℂ))
    (show a ≤ b by linarith) (show -T ≤ T by linarith)
    (by
      intro p hp
      have he : p = 0 := by simpa only [Finset.mem_singleton] using hp
      subst p
      change a < 0 ∧ 0 < b ∧ -T < 0 ∧ 0 < T
      exact ⟨ha, hb, by linarith, hT⟩)
    (by
      intro s _ hs
      exact (analyticAt_kernel ell (by simpa only [Finset.mem_singleton] using hs)).differentiableAt)
    (by
      intro p hp
      have he : p = 0 := by simpa only [Finset.mem_singleton] using hp
      subst p
      obtain ⟨G, hg, heq⟩ := kernel_regular_part ell
      exact ⟨G, hg.continuousAt, by simpa only [sub_zero] using heq⟩)
  simpa using hh

theorem rectangle_zero {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) (ell : ℝ) :
    RectangleKernel.boundaryIntegral (kernel ell) a b (-T) T = 0 := by
  have hh := integral_eq_sum_residues (s := (∅ : Finset ℂ)) (fun _ => (0 : ℂ)) hab
    (show -T ≤ T by linarith) (by simp)
    (by
      intro s hs _
      have hs0 : 0 < s.re := ha.trans_le hs.1.1
      exact (analyticAt_kernel ell (Complex.ne_zero_of_re_pos hs0)).differentiableAt)
    (by simp)
  simpa using hh

theorem norm_kernel_im {ell u t : ℝ} (ht : t ≠ 0) :
    ‖kernel ell ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Real.exp (ell * u) / |t| := by
  have hd : |t| ≤ ‖(u : ℂ) + (t : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((u : ℂ) + (t : ℂ) * Complex.I)
  rw [kernel, norm_div, Complex.norm_exp]
  have he : (((ell : ℂ) * ((u : ℂ) + (t : ℂ) * Complex.I))).re = ell * u := by simp
  rw [he]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht) hd

theorem norm_kernel_re {ell u t : ℝ} (hu : u ≠ 0) :
    ‖kernel ell ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Real.exp (ell * u) / |u| := by
  have hd : |u| ≤ ‖(u : ℂ) + (t : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((u : ℂ) + (t : ℂ) * Complex.I)
  rw [kernel, norm_div, Complex.norm_exp]
  have he : (((ell : ℂ) * ((u : ℂ) + (t : ℂ) * Complex.I))).re = ell * u := by simp
  rw [he]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr hu) hd

theorem horizontal_bound {ell a b t : ℝ} (hell : ell ≠ 0) (hab : a ≤ b) (ht : t ≠ 0) :
    ‖horizontal ell a b t‖ ≤ (Real.exp (ell * b) - Real.exp (ell * a)) / (ell * |t|) := by
  have hi : IntervalIntegrable (fun u : ℝ => Real.exp (ell * u) / |t|) volume a b := by
    exact (show Continuous (fun u : ℝ => Real.exp (ell * u) / |t|) by fun_prop).intervalIntegrable a b
  have hh : ‖horizontal ell a b t‖ ≤ ∫ u in a..b, Real.exp (ell * u) / |t| := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ hi
    filter_upwards [] with u _
    exact norm_kernel_im ht
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun x : ℝ => Real.exp (ell * x) / (ell * |t|))
      (Real.exp (ell * u) / |t|) u := by
    intro u _
    convert (((hasDerivAt_id u).const_mul ell).exp).div_const (ell * |t|) using 1
    simp only [id_eq]
    field_simp <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [he] at hh
  exact hh.trans_eq (by ring)

theorem horizontal_positive {ell a b t : ℝ} (hell : 0 < ell) (hab : a ≤ b) (ht : t ≠ 0) :
    ‖horizontal ell a b t‖ ≤ Real.exp (ell * b) / (ell * |t|) := by
  have hh := horizontal_bound hell.ne' hab ht
  exact hh.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ell * a)]) (by positivity))

theorem horizontal_negative {ell a b t : ℝ} (hell : ell < 0) (hab : a ≤ b) (ht : t ≠ 0) :
    ‖horizontal ell a b t‖ ≤ Real.exp (ell * a) / ((-ell) * |t|) := by
  have hh := horizontal_bound hell.ne hab ht
  have he : (Real.exp (ell * b) - Real.exp (ell * a)) / (ell * |t|) =
      (Real.exp (ell * a) - Real.exp (ell * b)) / ((-ell) * |t|) := by ring
  rw [he] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ell * b)])
    (mul_nonneg (neg_nonneg.mpr hell.le) (abs_nonneg t)))

theorem vertical_bound {ell c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) (hdecay : ell * c ≤ 0) :
    ‖vertical ell c T‖ ≤ 2 * T / |c| := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    (f := fun t => kernel ell ((c : ℂ) + (t : ℂ) * Complex.I)) (C := 1 / |c|)
    (fun t _ => (norm_kernel_re hc).trans (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr hdecay) (abs_nonneg c)))
  change ‖vertical ell c T‖ ≤ _ at hh
  rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)] at hh
  exact hh.trans_eq (by ring)

end HardySupport.PerronKernelBounds
end
end

/-! ## HardySupport.PerronTruncation -/
section


/-! Quantitative truncated Perron inversion for a single exponential. The
proof closes finite rectangles and lets their remote vertical side recede. -/
noncomputable section
namespace HardySupport.PerronTruncation
open PerronKernelBounds Filter Topology

def truncated (ell c T : ℝ) : ℂ := (1 / (2 * Real.pi) : ℂ) * vertical ell c T

theorem right_side_bound {Hbot Htop Va Vb M : ℂ}
    (h : Hbot - Htop + Complex.I * Vb - Complex.I * Va = Complex.I * M) :
    ‖Vb - M‖ ≤ ‖Hbot‖ + ‖Htop‖ + ‖Va‖ := by
  have he : Complex.I * (Vb - M) = Htop - Hbot + Complex.I * Va := by linear_combination h
  have hh := norm_add_le (Htop - Hbot) (Complex.I * Va)
  rw [← he, norm_mul, Complex.norm_I, one_mul] at hh
  have hsub := norm_sub_le Htop Hbot
  simp only [norm_mul, Complex.norm_I, one_mul] at hh
  linarith

theorem left_side_bound {Hbot Htop Va Vb : ℂ}
    (h : Hbot - Htop + Complex.I * Vb - Complex.I * Va = 0) :
    ‖Va‖ ≤ ‖Hbot‖ + ‖Htop‖ + ‖Vb‖ := by
  have he : Complex.I * Va = Hbot - Htop + Complex.I * Vb := by linear_combination -h
  have hh := norm_add_le (Hbot - Htop) (Complex.I * Vb)
  rw [← he, norm_mul, Complex.norm_I, one_mul] at hh
  have hsub := norm_sub_le Hbot Htop
  simp only [norm_mul, Complex.norm_I, one_mul] at hh
  linarith

theorem unnormalized_positive {ell c T : ℝ} (hell : 0 < ell) (hc : 0 < c) (hT : 0 < T) :
    ‖vertical ell c T - (2 * Real.pi : ℂ)‖ ≤ 2 * (Real.exp (ell * c) / (ell * T)) := by
  have hb : ∀ R : ℝ, 0 < R →
      ‖vertical ell c T - (2 * Real.pi : ℂ)‖ ≤
        2 * (Real.exp (ell * c) / (ell * T)) + 2 * T / R := by
    intro R hR
    have hrect := rectangle_pole (neg_neg_of_pos hR) hc hT ell
    have hn := right_side_bound (M := (2 * Real.pi : ℂ)) (by
      simpa only [RectangleKernel.boundaryIntegral, horizontal, vertical, mul_comm Complex.I] using hrect)
    change ‖vertical ell c T - (2 * Real.pi : ℂ)‖ ≤
      ‖horizontal ell (-R) c (-T)‖ + ‖horizontal ell (-R) c T‖ + ‖vertical ell (-R) T‖ at hn
    have hlo := horizontal_positive hell (show -R ≤ c by linarith) (neg_ne_zero.mpr hT.ne')
    have hhi := horizontal_positive hell (show -R ≤ c by linarith) hT.ne'
    have hv := vertical_bound (ell := ell) (c := -R) (T := T) (neg_ne_zero.mpr hR.ne') hT.le
      (mul_nonpos_of_nonneg_of_nonpos hell.le (neg_nonpos.mpr hR.le))
    rw [abs_neg, abs_of_pos hT] at hlo
    rw [abs_of_pos hT] at hhi
    rw [abs_neg, abs_of_pos hR] at hv
    linarith
  have hlim : Tendsto (fun R : ℝ => 2 * (Real.exp (ell * c) / (ell * T)) + 2 * T / R)
      atTop (𝓝 (2 * (Real.exp (ell * c) / (ell * T)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => 2 * T / R) atTop (𝓝 0))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hb R hR)

theorem unnormalized_negative {ell c T : ℝ} (hell : ell < 0) (hc : 0 < c) (hT : 0 < T) :
    ‖vertical ell c T‖ ≤ 2 * (Real.exp (ell * c) / ((-ell) * T)) := by
  have hb : ∀ R : ℝ, c ≤ R →
      ‖vertical ell c T‖ ≤ 2 * (Real.exp (ell * c) / ((-ell) * T)) + 2 * T / R := by
    intro R hR
    have hR0 := hc.trans_le hR
    have hrect := rectangle_zero hc hR hT ell
    have hn := left_side_bound (by
      simpa only [RectangleKernel.boundaryIntegral, horizontal, vertical] using hrect)
    change ‖vertical ell c T‖ ≤ ‖horizontal ell c R (-T)‖ +
      ‖horizontal ell c R T‖ + ‖vertical ell R T‖ at hn
    have hlo := horizontal_negative hell hR (neg_ne_zero.mpr hT.ne')
    have hhi := horizontal_negative hell hR hT.ne'
    have hv := vertical_bound (ell := ell) (c := R) (T := T) hR0.ne' hT.le
      (mul_nonpos_of_nonpos_of_nonneg hell.le hR0.le)
    rw [abs_neg, abs_of_pos hT] at hlo
    rw [abs_of_pos hT] at hhi
    rw [abs_of_pos hR0] at hv
    linarith
  have hlim : Tendsto (fun R : ℝ => 2 * (Real.exp (ell * c) / ((-ell) * T)) + 2 * T / R)
      atTop (𝓝 (2 * (Real.exp (ell * c) / ((-ell) * T)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => 2 * T / R) atTop (𝓝 0))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (by filter_upwards [eventually_ge_atTop c] with R hR using hb R hR)

theorem truncated_error {ell c T : ℝ} (hell : ell ≠ 0) (hc : 0 < c) (hT : 0 < T) :
    ‖truncated ell c T - (if 0 < ell then (1 : ℂ) else 0)‖ ≤
      Real.exp (ell * c) / (Real.pi * T * |ell|) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hconst : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  by_cases hp : 0 < ell
  · rw [if_pos hp]
    have he : truncated ell c T - 1 = (1 / (2 * Real.pi) : ℂ) *
        (vertical ell c T - (2 * Real.pi : ℂ)) := by unfold truncated; field_simp <;> ring
    rw [he, norm_mul, hconst, abs_of_pos hp]
    have hh := mul_le_mul_of_nonneg_left (unnormalized_positive hp hc hT)
      (by positivity : 0 ≤ 1 / (2 * Real.pi))
    exact hh.trans_eq (by field_simp <;> ring)
  · rw [if_neg hp, sub_zero, truncated, norm_mul, hconst, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hell)]
    have hh := mul_le_mul_of_nonneg_left
      (unnormalized_negative (lt_of_le_of_ne (le_of_not_gt hp) hell) hc hT)
      (by positivity : 0 ≤ 1 / (2 * Real.pi))
    exact hh.trans_eq (by field_simp <;> ring)

end HardySupport.PerronTruncation
end
end
