import HardyNearZeros.ChiStirlingLargeHeight
import HardySupport.GammaRightHalfPlane
import HardySupport.GammaSectorGeometry
import HardySupport.StirlingNaturalRemainder
import HardySupport.ScalarComplexODE
import HardySupport.GammaRayBounds

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.GammaStirlingFunction -/
section



/-! The actual normalised Gamma function and its exact logarithmic derivative. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingFunction
open Complex ClassicalInputs

def ratio (z : ℂ) : ℂ := Complex.Gamma z / stirlingMain z
def error (z : ℂ) : ℂ := logDeriv Complex.Gamma z - Complex.log z + 1 / (2 * z)

theorem main_ne_zero (z : ℂ) : stirlingMain z ≠ 0 := ChiStirlingModel.stirlingMain_ne_zero z

theorem gamma_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero (HardySupport.GammaRightHalfPlane.ne_neg_nat hz)

theorem main_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt stirlingMain (stirlingMain z * (Complex.log z - 1 / (2 * z))) z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hlog := Complex.hasDerivAt_log hz
  have hg0 := (((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).mul hlog).sub (hasDerivAt_id z)
  have hg : HasDerivAt (fun w : ℂ => (w - 1 / 2) * Complex.log w - w)
      (Complex.log z - 1 / (2 * z)) z := by
    convert hg0 using 1
    simp only [id_eq]
    field_simp [hz0] <;> ring
  have hh := hg.cexp.const_mul (Real.sqrt (2 * Real.pi) : ℂ)
  convert hh using 1 <;> unfold stirlingMain <;> ring

theorem ratio_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt ratio (error z * ratio z) z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hγ := (Complex.differentiableAt_Gamma z
    (HardySupport.GammaRightHalfPlane.ne_neg_nat hz)).hasDerivAt
  have hh := hγ.div (main_hasDerivAt hz) (main_ne_zero z)
  have hγ0 := gamma_ne_zero hz
  have hM0 := main_ne_zero z
  convert hh using 1
  simp only [error, ratio, logDeriv_apply]
  field_simp [hγ0, hM0, hz0] <;> ring

theorem ratio_continuousAt {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContinuousAt ratio z :=
  (ratio_hasDerivAt hz).continuousAt

theorem error_continuousAt {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContinuousAt error z := by
  exact HardySupport.GammaRightHalfPlane.error_continuousAt hz

theorem affine_hasDerivAt {w v : ℂ} {x : ℝ} (hx : w + (x : ℂ) * v ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => ratio (w + (t : ℂ) * v))
      (v * error (w + (x : ℂ) * v) * ratio (w + (x : ℂ) * v)) x := by
  have hlin : HasDerivAt (fun z : ℂ => w + z * v) v (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).mul_const v).const_add w
  have hh := (ratio_hasDerivAt hx).comp (x : ℂ) hlin
  convert hh.comp_ofReal using 1 <;> ring

theorem error_affine_continuousAt {w v : ℂ} {x : ℝ}
    (hx : w + (x : ℂ) * v ∈ Complex.slitPlane) :
    ContinuousAt (fun t : ℝ => error (w + (t : ℂ) * v)) x := by
  exact ContinuousAt.comp (g := error) (f := fun t : ℝ => w + (t : ℂ) * v)
    (error_continuousAt hx) (by fun_prop)

end HardyNearZeros.GammaStirlingFunction
end
end

/-! ## HardyNearZeros.GammaStirlingCompact -/
section



/-! Compact-radius extension of the Gamma relative-error estimate on a closed sector. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingCompact
open Complex Set GammaStirlingFunction HardySupport.GammaSector

def region (η R : ℝ) : Set ℂ :=
  {z | ‖z‖ ∈ Icc 2 R ∧ -Real.cos η * ‖z‖ ≤ z.re}

theorem region_compact (η R : ℝ) : IsCompact (region η R) := by
  have hn : IsClosed {z : ℂ | ‖z‖ ∈ Icc 2 R} := isClosed_Icc.preimage continuous_norm
  have hp : IsClosed {z : ℂ | -Real.cos η * ‖z‖ ≤ z.re} :=
    isClosed_le (continuous_const.mul continuous_norm) Complex.continuous_re
  apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (hn.inter hp)
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1.2

theorem region_slit {η R : ℝ} (hη : 0 < η) (hηπ : η < Real.pi)
    {z : ℂ} (hz : z ∈ region η R) : z ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hre : 0 < z.re
  · exact Or.inl hre
  right
  intro him
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hn : ‖z‖ = -z.re := by
    calc
      ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm he
      _ = |z.re| := Complex.norm_real z.re
      _ = -z.re := abs_of_nonpos (le_of_not_gt hre)
  have hk := separation_pos hη hηπ
  have hnorm : 0 < ‖z‖ := by linarith [hz.1.1]
  have hp := hz.2
  have hmul := mul_pos hk hnorm
  unfold separation at hmul
  nlinarith

theorem exists_bound {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi)
    (R : ℝ) (hR : 2 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ R → |arg z| ≤ Real.pi - η →
      ‖ratio z - 1‖ ≤ B / ‖z‖ := by
  have hc : ContinuousOn (fun z : ℂ => ratio z - 1) (region η R) := by
    intro z hz
    exact ((ratio_continuousAt (region_slit hη hηπ hz)).sub continuousAt_const).continuousWithinAt
  obtain ⟨M, hM⟩ := (region_compact η R).exists_bound_of_continuousOn hc
  refine ⟨R * (|M| + 1), by positivity, ?_⟩
  intro z hn hnr harg
  have hz : z ∈ region η R := ⟨⟨hn, hnr⟩, re_lower_bound hη harg⟩
  have hb := (hM z hz).trans (show M ≤ |M| + 1 by linarith [le_abs_self M])
  apply (le_div_iff₀ (by linarith : 0 < ‖z‖)).mpr
  calc
    ‖ratio z - 1‖ * ‖z‖ ≤ (|M| + 1) * ‖z‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg z)
    _ ≤ (|M| + 1) * R := mul_le_mul_of_nonneg_left hnr (by positivity)
    _ = _ := mul_comm _ _

end HardyNearZeros.GammaStirlingCompact
end
end

/-! ## HardyNearZeros.GammaStirlingNaturals -/
section



/-! Calibration of the complex Gamma Stirling ratio by the factorial Stirling limit. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingNaturals
open Complex Filter Topology ClassicalInputs GammaStirlingFunction
open HardySupport.StirlingNatural

theorem main_ofReal {x : ℝ} (hx : 0 < x) :
    stirlingMain (x : ℂ) =
      ((Real.sqrt (2 * Real.pi) * Real.exp ((x - 1 / 2) * Real.log x - x) : ℝ) : ℂ) := by
  unfold stirlingMain
  rw [← Complex.ofReal_log hx.le, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2 <;> push_cast <;> ring

theorem ratio_nat_eq {n : ℕ} (hn : n ≠ 0) :
    ratio ((n : ℂ) + 1) = Complex.exp ((logRemainder n + shiftCorrection n : ℝ) : ℂ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hc := shifted_log_identity hn
  have hpow : (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 := by ring
  unfold ratio
  rw [Complex.Gamma_nat_eq_factorial]
  have hM : stirlingMain ((n : ℂ) + 1) =
      ((Real.sqrt (2 * Real.pi) * Real.exp (((n : ℝ) + 1 - 1 / 2) *
        Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    simpa only [ofReal_add, ofReal_one] using main_ofReal hn1
  have he : Real.exp (logRemainder n + shiftCorrection n) =
      (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi) *
        Real.exp (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1))) := by
    rw [← hc, Real.exp_sub, Real.exp_sub, Real.exp_log hf, Real.exp_log hs]
    ring
  rw [hM, ← Complex.ofReal_exp, he, hpow]
  push_cast
  rfl

theorem ratio_nat_tendsto :
    Tendsto (fun n : ℕ => ratio ((n : ℂ) + 2)) atTop (𝓝 1) := by
  have hr := logRemainder_tendsto.add shiftCorrection_tendsto
  have hrc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have he := Complex.continuous_exp.continuousAt.tendsto.comp hrc
  have hid : (fun n : ℕ => ratio ((n : ℂ) + 2)) =
      fun n : ℕ => Complex.exp ((logRemainder (n + 1) + shiftCorrection ((n : ℝ) + 1) : ℝ) : ℂ) := by
    funext n
    have hh := ratio_nat_eq (Nat.succ_ne_zero n)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hh
  rw [hid]
  simpa [Function.comp_def] using he

end HardyNearZeros.GammaStirlingNaturals
end
end

/-! ## HardyNearZeros.GammaStirlingPaths -/
section



/-! Exact path propagation for the normalised Gamma function, with no Stirling premise. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingPaths
open Complex Set MeasureTheory intervalIntegral GammaStirlingFunction
open HardySupport.ScalarComplexODE

theorem affine_continuousOn {w v : ℂ} {b : ℝ}
    (hs : ∀ x ∈ Icc 0 b, w + (x : ℂ) * v ∈ slitPlane) :
    ContinuousOn (fun x : ℝ => v * error (w + (x : ℂ) * v)) (Icc 0 b) := by
  intro x hx
  exact (continuousAt_const.mul (error_affine_continuousAt (hs x hx))).continuousWithinAt

theorem affine_terminal_eq {w v : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x ∈ Icc 0 b, w + (x : ℂ) * v ∈ slitPlane) :
    ratio (w + (b : ℂ) * v) = ratio w *
      Complex.exp (∫ x in 0..b, v * error (w + (x : ℂ) * v)) := by
  simpa using terminal_eq (fun x : ℝ => ratio (w + (x : ℂ) * v))
    (fun x : ℝ => v * error (w + (x : ℂ) * v)) hb (affine_continuousOn hs)
    (fun x hx => affine_hasDerivAt (hs x hx))

theorem affine_forward_bound {w v : ℂ} {b K : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x ∈ Icc 0 b, w + (x : ℂ) * v ∈ slitPlane)
    (hK : ‖∫ x in 0..b, v * error (w + (x : ℂ) * v)‖ ≤ K) (hK1 : K ≤ 1) :
    ‖ratio (w + (b : ℂ) * v) - ratio w‖ ≤ ‖ratio w‖ * (2 * K) := by
  simpa using norm_terminal_sub_initial_le (fun x : ℝ => ratio (w + (x : ℂ) * v))
    (fun x : ℝ => v * error (w + (x : ℂ) * v)) hb (affine_continuousOn hs)
    (fun x hx => affine_hasDerivAt (hs x hx)) hK hK1

theorem affine_reverse_bound {w v : ℂ} {b K : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x ∈ Icc 0 b, w + (x : ℂ) * v ∈ slitPlane)
    (hK : ‖∫ x in 0..b, v * error (w + (x : ℂ) * v)‖ ≤ K) (hK1 : K ≤ 1) :
    ‖ratio w - ratio (w + (b : ℂ) * v)‖ ≤ ‖ratio (w + (b : ℂ) * v)‖ * (2 * K) := by
  simpa using norm_initial_sub_terminal_le (fun x : ℝ => ratio (w + (x : ℂ) * v))
    (fun x : ℝ => v * error (w + (x : ℂ) * v)) hb (affine_continuousOn hs)
    (fun x hx => affine_hasDerivAt (hs x hx)) hK hK1

end HardyNearZeros.GammaStirlingPaths
end
end

/-! ## HardyNearZeros.GammaStirlingRay -/
section




/-! Propagation of the actual Gamma ratio along horizontal rays in the slit plane. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingRay
open Complex Set MeasureTheory intervalIntegral GammaStirlingFunction
open HardySupport.GammaSector

def derivativeConstant (κ : ℝ) : ℝ := 3 + 2 / κ + 2 / κ ^ 3

theorem derivativeConstant_pos {κ : ℝ} (hκ : 0 < κ) : 0 < derivativeConstant κ := by
  unfold derivativeConstant
  positivity

theorem error_bound {κ : ℝ} {w : ℂ} (h : RayControl κ w) :
    ‖error w‖ ≤ derivativeConstant κ / ‖w‖ ^ 2 := by
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  by_cases hre : 0 ≤ w.re
  · have hb := HardySupport.GammaRightHalfPlane.stirling hre h.norm_ge
    change ‖error w‖ ≤ 3 / ‖w‖ ^ 2 at hb
    exact hb.trans (div_le_div_of_nonneg_right (by
      unfold derivativeConstant
      have hk := h.pos
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) hk,
        div_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hk 3)]) (sq_nonneg _))
  · have hb := HardySupport.GammaRay.digamma_stirling h
      (integerComplement_of_re_neg h.slit (lt_of_not_ge hre))
    have hid : HardySupport.GammaSeries.digamma w - log w + (1 / 2 : ℂ) / w = error w := by
      unfold error HardySupport.GammaSeries.digamma
      congr 1
      ring
    rw [hid] at hb
    exact hb.trans (div_le_div_of_nonneg_right (by unfold derivativeConstant; linarith) (sq_nonneg _))

theorem shifted_control {κ : ℝ} {w : ℂ} (h : RayControl κ w)
    {x : ℝ} (hx : 0 ≤ x) (hn : 2 ≤ ‖(x : ℂ) + w‖) :
    RayControl κ ((x : ℂ) + w) := by
  refine ⟨h.pos, hn, HardySupport.GammaSlit.add_mem_slitPlane h.slit hx, ?_⟩
  intro y hy
  have hb := h.bound (y + x) (add_nonneg hy hx)
  have hn' : ‖(x : ℂ) + w‖ ≤ x + ‖w‖ := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using norm_add_le (x : ℂ) w
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hn' y) h.pos.le
  calc
    κ * (y + ‖(x : ℂ) + w‖) ≤ κ * ((y + x) + ‖w‖) := by linarith
    _ ≤ ‖(y : ℂ) + ((x : ℂ) + w)‖ := by simpa only [ofReal_add, add_assoc] using hb

theorem shifted_error_bound {κ : ℝ} {w : ℂ} (h : RayControl κ w)
    (hr : 2 ≤ κ * ‖w‖) {x : ℝ} (hx : 0 ≤ x) :
    ‖error ((x : ℂ) + w)‖ ≤ (derivativeConstant κ / κ ^ 2) / (x + ‖w‖) ^ 2 := by
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  have hxw : 0 < x + ‖w‖ := by positivity
  have hl := h.bound x hx
  have hnorm : 2 ≤ ‖(x : ℂ) + w‖ := by nlinarith [mul_nonneg h.pos.le hx]
  have hc := derivativeConstant_pos h.pos
  have hk := h.pos
  calc
    _ ≤ derivativeConstant κ / ‖(x : ℂ) + w‖ ^ 2 := error_bound (shifted_control h hx hnorm)
    _ ≤ derivativeConstant κ / (κ * (x + ‖w‖)) ^ 2 := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      exact pow_le_pow_left₀ (by positivity) hl 2
    _ = _ := by field_simp <;> ring

theorem inverse_square_integral {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    (∫ x in 0..b, 1 / (x + r) ^ 2) = 1 / r - 1 / (b + r) := by
  have hd : ∀ x ∈ uIcc 0 b, HasDerivAt (fun t : ℝ => -(1 / (t + r))) (1 / (x + r) ^ 2) x := by
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le hb ▸ hx).1
    have hxne : x + r ≠ 0 := by positivity
    convert (((hasDerivAt_id x).add_const r).inv hxne).neg using 1
    · funext t
      simp only [Pi.neg_apply, Pi.inv_apply, id_eq, one_div]
    · simp only [id_eq, one_mul, neg_div, neg_neg, one_div]
  have hi : IntervalIntegrable (fun x : ℝ => 1 / (x + r) ^ 2) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
      ((continuous_id.add continuous_const).pow 2).continuousOn
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le hb ▸ hx).1
    positivity
  simpa [sub_eq_add_neg, add_comm] using integral_eq_sub_of_hasDerivAt hd hi

theorem error_integral_bound {κ : ℝ} {w : ℂ} (h : RayControl κ w)
    (hr : 2 ≤ κ * ‖w‖) {b : ℝ} (hb : 0 ≤ b) :
    ‖∫ x in 0..b, error ((x : ℂ) + w)‖ ≤ (derivativeConstant κ / κ ^ 2) / ‖w‖ := by
  let L := derivativeConstant κ / κ ^ 2
  have hL : 0 ≤ L := (div_pos (derivativeConstant_pos h.pos) (sq_pos_of_pos h.pos)).le
  have hn : 0 < ‖w‖ := by linarith [h.norm_ge]
  have he : ContinuousOn (fun x : ℝ => error ((x : ℂ) + w)) (uIcc 0 b) := by
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le hb ▸ hx).1
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.comp (g := error) (f := fun x : ℝ => (x : ℂ) + w)
      (error_continuousAt (HardySupport.GammaSlit.add_mem_slitPlane h.slit hx0)) (by fun_prop)
  have hmaj : ContinuousOn (fun x : ℝ => L / (x + ‖w‖) ^ 2) (uIcc 0 b) := by
    apply ContinuousOn.div continuousOn_const
      ((continuous_id.add continuous_const).pow 2).continuousOn
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le hb ▸ hx).1
    positivity
  calc
    _ ≤ ∫ x in 0..b, L / (x + ‖w‖) ^ 2 := by
      apply intervalIntegral.norm_integral_le_of_norm_le hb
      · filter_upwards [] with x hx
        exact shifted_error_bound h hr (le_of_lt hx.1)
      · exact hmaj.intervalIntegrable
    _ = L * (1 / ‖w‖ - 1 / (b + ‖w‖)) := by
      conv_lhs => arg 1; ext x; rw [div_eq_mul_one_div]
      rw [intervalIntegral.integral_const_mul, inverse_square_integral hn hb]
    _ ≤ L / ‖w‖ := by
      have hz : 0 ≤ L * (1 / (b + ‖w‖)) := mul_nonneg hL (by positivity)
      change L * (1 / ‖w‖ - 1 / (b + ‖w‖)) ≤ L / ‖w‖
      calc
        _ = L / ‖w‖ - L / (b + ‖w‖) := by ring
        _ ≤ _ := sub_le_self _ (div_nonneg hL (by positivity))

end HardyNearZeros.GammaStirlingRay
end
end

/-! ## HardyNearZeros.GammaStirlingTranslation -/
section



/-! The Stirling ratio tends to one on every fixed horizontal translate. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingTranslation
open Complex Set MeasureTheory intervalIntegral Filter Topology GammaStirlingFunction

theorem segment_re_bound {v : ℂ} {R x : ℝ} (hR : 2 * ‖v‖ + 4 ≤ R)
    (hx : x ∈ Icc 0 1) : R / 2 ≤ ((R : ℂ) + (x : ℂ) * v).re := by
  have hv := Complex.abs_re_le_norm v
  have hlow := (abs_le.mp hv).1
  have hmul := mul_le_mul_of_nonneg_left hlow hx.1
  have hupper := mul_le_mul_of_nonneg_right hx.2 (norm_nonneg v)
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith

theorem segment_integral_bound {v : ℂ} {R : ℝ} (hR : 2 * ‖v‖ + 4 ≤ R) :
    ‖∫ x in (0 : ℝ)..1, v * error ((R : ℂ) + (x : ℂ) * v)‖ ≤ 12 * ‖v‖ / R ^ 2 := by
  have hR0 : 0 < R := by linarith [norm_nonneg v]
  have hb : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖v * error ((R : ℂ) + (x : ℂ) * v)‖ ≤ 12 * ‖v‖ / R ^ 2 := by
    intro x hx
    have hre := segment_re_bound hR hx
    have hn := (Complex.re_le_norm ((R : ℂ) + (x : ℂ) * v))
    have hz : 2 ≤ ‖(R : ℂ) + (x : ℂ) * v‖ := by linarith [norm_nonneg v]
    have he := HardySupport.GammaRightHalfPlane.stirling (by linarith :
      0 ≤ ((R : ℂ) + (x : ℂ) * v).re) hz
    change ‖error ((R : ℂ) + (x : ℂ) * v)‖ ≤ 3 / ‖(R : ℂ) + (x : ℂ) * v‖ ^ 2 at he
    rw [norm_mul]
    calc
      _ ≤ ‖v‖ * (3 / ‖(R : ℂ) + (x : ℂ) * v‖ ^ 2) := mul_le_mul_of_nonneg_left he (norm_nonneg v)
      _ ≤ ‖v‖ * (3 / (R / 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (hre.trans hn) 2
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (fun x hx => hb x (by
      have hx' : x ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hx
      exact ⟨le_of_lt hx'.1, hx'.2⟩))
  simpa using hi

theorem translated_tendsto (w : ℂ) :
    Tendsto (fun n : ℕ => ratio ((n : ℂ) + w)) atTop (𝓝 1) := by
  let v := w - 2
  let K : ℕ → ℝ := fun n => 12 * ‖v‖ / ((n : ℝ) + 2) ^ 2
  have hi : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hK : Tendsto K atTop (𝓝 0) := by
    have hid : K = fun n : ℕ => 12 * ‖v‖ * (1 / ((n : ℝ) + 2)) ^ 2 := by
      funext n
      dsimp [K]
      simp only [div_pow, one_pow]
      ring
    rw [hid]
    simpa using (hi.pow 2).const_mul (12 * ‖v‖)
  have hdiffBound : ∀ᶠ n : ℕ in atTop,
      ‖ratio ((n : ℂ) + w) - ratio ((n : ℂ) + 2)‖ ≤ ‖ratio ((n : ℂ) + 2)‖ * (2 * K n) := by
    have hn : ∀ᶠ n : ℕ in atTop, 12 * ‖v‖ + 4 ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hn] with n hn
    have hR : 2 * ‖v‖ + 4 ≤ (n : ℝ) + 2 := by nlinarith [norm_nonneg v]
    have hs : ∀ x ∈ Icc (0 : ℝ) 1, ((n : ℂ) + 2) + (x : ℂ) * v ∈ slitPlane := by
      intro x hx
      apply Complex.mem_slitPlane_iff.mpr
      left
      have hh := segment_re_bound hR hx
      push_cast at hh
      linarith [norm_nonneg v]
    have hInt := segment_integral_bound hR
    push_cast at hInt
    have hK1 : K n ≤ 1 := by
      dsimp [K]
      apply (div_le_one (by positivity : 0 < ((n : ℝ) + 2) ^ 2)).mpr
      nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) n]
    have hh := GammaStirlingPaths.affine_forward_bound (by norm_num : (0 : ℝ) ≤ 1) hs hInt hK1
    simpa [v, sub_eq_add_neg, add_assoc] using hh
  have hupper : Tendsto (fun n : ℕ => ‖ratio ((n : ℂ) + 2)‖ * (2 * K n)) atTop (𝓝 0) := by
    simpa using GammaStirlingNaturals.ratio_nat_tendsto.norm.mul (hK.const_mul 2)
  have hd : Tendsto (fun n : ℕ => ratio ((n : ℂ) + w) - ratio ((n : ℂ) + 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hdiffBound hupper
  have hh := hd.add GammaStirlingNaturals.ratio_nat_tendsto
  simpa using hh

end HardyNearZeros.GammaStirlingTranslation
end
end

/-! ## HardyNearZeros.GammaStirlingLargeRadius -/
section




/-! Uniform relative Gamma Stirling error on a sector outside an explicit radius. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingLargeRadius
open Complex Set Filter Topology GammaStirlingFunction GammaStirlingRay
open HardySupport.GammaSector

theorem ray_bound {κ : ℝ} {w : ℂ} (h : RayControl κ w)
    (hr : 2 ≤ κ * ‖w‖) (hK : (derivativeConstant κ / κ ^ 2) / ‖w‖ ≤ 1) :
    ‖ratio w - 1‖ ≤ 2 * (derivativeConstant κ / κ ^ 2) / ‖w‖ := by
  let K := (derivativeConstant κ / κ ^ 2) / ‖w‖
  have ht := GammaStirlingTranslation.translated_tendsto w
  have hl : Tendsto (fun n : ℕ => ‖ratio w - ratio ((n : ℂ) + w)‖) atTop
      (𝓝 ‖ratio w - 1‖) := (tendsto_const_nhds.sub ht).norm
  have hu := ht.norm.mul_const (2 * K)
  have hb : ∀ᶠ n : ℕ in atTop,
      ‖ratio w - ratio ((n : ℂ) + w)‖ ≤ ‖ratio ((n : ℂ) + w)‖ * (2 * K) := by
    apply Eventually.of_forall
    intro n
    have hs : ∀ x ∈ Icc (0 : ℝ) (n : ℝ), w + (x : ℂ) * 1 ∈ slitPlane := by
      intro x hx
      simpa [add_comm] using HardySupport.GammaSlit.add_mem_slitPlane h.slit hx.1
    have hi := error_integral_bound h hr (Nat.cast_nonneg (α := ℝ) n)
    have hh := GammaStirlingPaths.affine_reverse_bound (Nat.cast_nonneg (α := ℝ) n) hs
      (by simpa only [one_mul, mul_one, add_comm] using hi) hK
    simpa [K, add_comm] using hh
  have hh := le_of_tendsto_of_tendsto hl hu hb
  simpa only [norm_one, one_mul, K, mul_div_assoc] using hh

theorem sector_bound {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi)
    {w : ℂ} (hn : 2 ≤ ‖w‖) (harg : |arg w| ≤ Real.pi - η)
    (hr : 2 / separation η + derivativeConstant (separation η) / (separation η) ^ 2 + 2 ≤ ‖w‖) :
    ‖ratio w - 1‖ ≤ (2 * (derivativeConstant (separation η) / (separation η) ^ 2)) / ‖w‖ := by
  have hk := separation_pos hη hηπ
  have hL := div_pos (derivativeConstant_pos hk) (sq_pos_of_pos hk)
  have ht := control_of_sector hη hηπ hn harg
  apply ray_bound ht
  · have hh : 2 / separation η ≤ ‖w‖ := by linarith
    simpa only [mul_comm (separation η)] using (div_le_iff₀ hk).mp hh
  · apply (div_le_one (by linarith : 0 < ‖w‖)).mpr
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hk]

end HardyNearZeros.GammaStirlingLargeRadius
end
end

/-! ## HardyNearZeros.GammaStirlingConsequences -/
section



/-! Full closed-sector relative complex Stirling from the pinned factorial limit and Gamma series. -/
noncomputable section
namespace HardyNearZeros.GammaStirlingConsequences
open Complex ClassicalInputs GammaStirlingFunction GammaStirlingRay
open HardySupport.GammaSector

theorem exists_estimate : ComplexStirlingEstimate := by
  intro η hη hηπ
  let κ := separation η
  let L := derivativeConstant κ / κ ^ 2
  let R := 2 / κ + L + 2
  have hk : 0 < κ := separation_pos hη hηπ
  have hL : 0 < L := div_pos (derivativeConstant_pos hk) (sq_pos_of_pos hk)
  have hR : 2 ≤ R := by
    dsimp [R]
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hk]
  obtain ⟨B, hB, hb⟩ := GammaStirlingCompact.exists_bound hη hηπ R hR
  refine ⟨2 * L + B, by positivity, ?_⟩
  intro z hn harg
  change ‖ratio z - 1‖ ≤ (2 * L + B) / ‖z‖
  by_cases hr : ‖z‖ ≤ R
  · exact (hb z hn hr harg).trans (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hlarge := GammaStirlingLargeRadius.sector_bound hη hηπ hn harg (le_of_not_ge hr)
    exact hlarge.trans (div_le_div_of_nonneg_right (by dsimp [L, κ]; linarith) (norm_nonneg _))

end HardyNearZeros.GammaStirlingConsequences
end
end
