import HardySupport.MonotoneFirstDerivative
import HardySupport.NonstationaryPhase

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.NonstationaryVariation -/
section


/-! A first-derivative estimate using explicit amplitude and derivative bounds. -/
noncomputable section
namespace HardySupport.OscillatoryIntegral
open MeasureTheory Set

theorem quotient_derivative_bound {u v u' v' M N a : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hv : 1 ≤ |v|) (hu : |u| ≤ M) (hu' : |u'| ≤ N / a)
    (hv' : |v'| ≤ 1 / a) :
    |(u' * v - u * v') / v ^ 2| ≤ (N + M) / a := by
  have hv0 : v ≠ 0 := by intro h; norm_num [h] at hv
  have hs : 1 ≤ |v| ^ 2 := by nlinarith [sq_nonneg (|v| - 1)]
  have he : (u' * v - u * v') / v ^ 2 = u' / v - u * v' / v ^ 2 := by
    field_simp <;> ring
  rw [he]
  calc
    _ ≤ |u' / v| + |u * v' / v ^ 2| := abs_sub _ _
    _ ≤ |u'| + |u| * |v'| := by
      rw [abs_div, abs_div, abs_mul, abs_pow]
      exact add_le_add (div_le_self (abs_nonneg _) hv)
        (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs)
    _ ≤ N / a + M * (1 / a) := add_le_add hu' (mul_le_mul hu hv' (abs_nonneg _) hM)
    _ = _ := by ring

theorem bounded_variation_first_derivative
    {a b M N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 20 * a)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (F F' F'' G G' : ℝ → ℝ)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc a b, HasDerivAt F' (F'' x) x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (G' x) x)
    (hcF'' : ContinuousOn F'' (Icc a b)) (hcG' : ContinuousOn G' (Icc a b))
    (hgap : ∀ x ∈ Icc a b, 1 ≤ |F' x|)
    (hcurv : ∀ x ∈ Icc a b, |F'' x| ≤ 1 / a)
    (hamp : ∀ x ∈ Icc a b, |G x| ≤ M)
    (hamp' : ∀ x ∈ Icc a b, |G' x| ≤ N / a) :
    ‖∫ x in a..b, (G x : ℂ) * wave F x‖ ≤ 22 * M + 20 * N := by
  let H := fun x => G x / F' x
  let H' := fun x => (G' x * F' x - G x * F'' x) / (F' x) ^ 2
  have hn : ∀ x ∈ Icc a b, F' x ≠ 0 := by
    intro x hx he
    have hh := hgap x hx
    norm_num [he] at hh
  have hd : ∀ x ∈ Icc a b, HasDerivAt H (H' x) x :=
    fun x hx => (hG x hx).div (hF' x hx) (hn x hx)
  have hcF' : ContinuousOn F' (Icc a b) :=
    fun x hx => (hF' x hx).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Icc a b) :=
    fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hcH' : ContinuousOn H' (Icc a b) :=
    ((hcG'.mul hcF').sub (hcG.mul hcF'')).div (hcF'.pow 2)
      (fun x hx => pow_ne_zero 2 (hn x hx))
  have hH : ∀ x ∈ Icc a b, |H x| ≤ M := by
    intro x hx
    calc
      |H x| = |G x| / |F' x| := abs_div _ _
      _ ≤ |G x| := div_le_self (abs_nonneg _) (hgap x hx)
      _ ≤ M := hamp x hx
  have hH' : ∀ x ∈ Icc a b, |H' x| ≤ (N + M) / a := by
    intro x hx
    exact quotient_derivative_bound ha hM hN (hgap x hx) (hamp x hx) (hamp' x hx) (hcurv x hx)
  have hi : (∫ x in a..b, |H' x|) ≤ ((N + M) / a) * (b - a) := by
    calc
      _ ≤ ∫ x in a..b, (N + M) / a := by
        apply intervalIntegral.integral_mono_on hab
        · have hcHu : ContinuousOn H' (uIcc a b) := by simpa [uIcc_of_le hab] using hcH'
          exact hcHu.abs.intervalIntegrable
        · exact intervalIntegrable_const
        · exact hH'
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlast : ((N + M) / a) * (b - a) ≤ 20 * (N + M) := by
    calc
      _ ≤ ((N + M) / a) * (20 * a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp <;> ring
  have hh := norm_integral_le_boundary_variation hab F F' H H' hF hd hcF' hcH'
  have he : (∫ x in a..b, ((H x * F' x : ℝ) : ℂ) * wave F x) =
      ∫ x in a..b, (G x : ℂ) * wave F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
    simp [H, hn x hx']
  rw [he] at hh
  linarith [hH a ⟨le_rfl, hab⟩, hH b ⟨hab, le_rfl⟩]

end HardySupport.OscillatoryIntegral
end
end

/-! ## HardySupport.PositiveNonstationaryPhase -/
section


/-! The positive-phase companion of the existing first-derivative test.
Conjugation transfers the estimate without changing its constant. -/
noncomputable section
open scoped ComplexConjugate
namespace HardySupport.OscillatoryIntegral
open MeasureTheory Set intervalIntegral

theorem wave_neg_conj (F : ℝ → ℝ) (u : ℝ) :
    wave (fun x => -F x) u = conj (wave F u) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, mul_neg, neg_mul]

theorem integral_neg_phase_conj {a b : ℝ} (hab : a ≤ b) (F G : ℝ → ℝ) :
    (∫ u in a..b, (G u : ℂ) * wave (fun x => -F x) u) =
      conj (∫ u in a..b, (G u : ℂ) * wave F u) := by
  calc
    _ = ∫ u in Ioc a b, (G u : ℂ) * wave (fun x => -F x) u := integral_of_le hab
    _ = ∫ u in Ioc a b, conj ((G u : ℂ) * wave F u) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        dsimp only
        rw [map_mul, Complex.conj_ofReal, wave_neg_conj])
    _ = conj (∫ u in Ioc a b, (G u : ℂ) * wave F u) := integral_conj
    _ = _ := by rw [integral_of_le hab]

theorem positive_phase_decreasing_amplitude
    {a b : ℝ} (hab : a ≤ b) (F F' F'' G G' : ℝ → ℝ)
    (hF : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u)
    (hF' : ∀ u ∈ Icc a b, HasDerivAt F' (F'' u) u)
    (hG : ∀ u ∈ Icc a b, HasDerivAt G (G' u) u)
    (hcF'' : ContinuousOn F'' (Icc a b)) (hcG' : ContinuousOn G' (Icc a b))
    (hphase : ∀ u ∈ Icc a b, 0 < F' u)
    (hcurvature : ∀ u ∈ Icc a b, 0 ≤ F'' u)
    (hamp : ∀ u ∈ Icc a b, 0 ≤ G u)
    (hdecreasing : ∀ u ∈ Icc a b, G' u ≤ 0) :
    ‖∫ u in a..b, (G u : ℂ) * wave F u‖ ≤ 2 * G a / F' a := by
  have hh := negative_phase_decreasing_amplitude hab
    (fun u => -F u) (fun u => -F' u) (fun u => -F'' u) G G'
    (fun u hu => (hF u hu).neg) (fun u hu => (hF' u hu).neg) hG
    hcF''.neg hcG' (fun u hu => neg_neg_of_pos (hphase u hu))
    (fun u hu => neg_nonpos.mpr (hcurvature u hu)) hamp hdecreasing
  rw [integral_neg_phase_conj hab, Complex.norm_conj, neg_neg] at hh
  exact hh

theorem norm_integral_le_neg_two_right
    {a b : ℝ} (hab : a ≤ b) (F F' H H' : ℝ → ℝ)
    (hF : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u)
    (hH : ∀ u ∈ Icc a b, HasDerivAt H (H' u) u)
    (hcF' : ContinuousOn F' (Icc a b)) (hcH' : ContinuousOn H' (Icc a b))
    (hneg : ∀ u ∈ Icc a b, H u ≤ 0) (hdec : ∀ u ∈ Icc a b, H' u ≤ 0) :
    ‖∫ u in a..b, ((H u * F' u : ℝ) : ℂ) * wave F u‖ ≤ -2 * H b := by
  have hc : ContinuousOn H' (uIcc a b) := by simpa only [uIcc_of_le hab] using hcH'
  have hFTC : (∫ u in a..b, H' u) = H b - H a :=
    integral_eq_sub_of_hasDerivAt
      (fun u hu => hH u (by simpa only [uIcc_of_le hab] using hu))
      hc.intervalIntegrable
  have hv : (∫ u in a..b, |H' u|) = H a - H b := by
    calc
      _ = ∫ u in a..b, -H' u := by
        apply intervalIntegral.integral_congr
        intro u hu
        exact abs_of_nonpos (hdec u (by simpa only [uIcc_of_le hab] using hu))
      _ = _ := by rw [intervalIntegral.integral_neg, hFTC]; ring
  have hh := norm_integral_le_boundary_variation hab F F' H H' hF hH hcF' hcH'
  rw [hv, abs_of_nonpos (hneg a ⟨le_rfl, hab⟩), abs_of_nonpos (hneg b ⟨hab, le_rfl⟩)] at hh
  linarith

end HardySupport.OscillatoryIntegral
end
end
