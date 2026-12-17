import HardySupport.PositiveNonstationaryPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.AFEOscillatoryPhases -/
section



/-! The actual linear-minus-logarithmic phase in the Fourier proof of C08. -/
noncomputable section
namespace HardySupport.AFEOscillatoryPhases
open OscillatoryIntegral Set

def phase (t ω u : ℝ) : ℝ := ω * u - t * Real.log u
def phaseD1 (t ω u : ℝ) : ℝ := ω - t / u
def phaseD2 (t u : ℝ) : ℝ := t / u ^ 2
def amplitude (p u : ℝ) : ℝ := u ^ (-p)
def amplitudeD1 (p u : ℝ) : ℝ := -p * u ^ (-p - 1)

theorem phase_derivative (t ω : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (phase t ω) (phaseD1 t ω u) u := by
  have hh := ((hasDerivAt_id u).const_mul ω).sub
    ((Real.hasDerivAt_log hu.ne').const_mul t)
  simpa only [phase, phaseD1, mul_one, mul_one_div] using hh

theorem phaseD1_derivative (t ω : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (phaseD1 t ω) (phaseD2 t u) u := by
  have hh := (hasDerivAt_const u ω).sub ((hasDerivAt_const u t).div (hasDerivAt_id u) hu.ne')
  simpa only [phaseD1, phaseD2, zero_mul, mul_one, zero_sub, neg_div, zero_sub, neg_neg] using hh

theorem amplitude_derivative (p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (amplitude p) (amplitudeD1 p u) u := by
  simpa only [amplitude, amplitudeD1, one_mul, id_eq] using
    (hasDerivAt_id u).rpow_const (p := -p) (Or.inl hu.ne')

theorem cpow_wave (σ t ω : ℝ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) =
      (amplitude σ u : ℂ) * wave (phase t ω) u := by
  have hn : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero hn]
  unfold amplitude wave phase
  rw [Real.rpow_def_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_log hu.le,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_log hu.le]
  ring

theorem positive_frequency {a b t ω p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hgap : t / a < ω) :
    ‖∫ u in a..b, (amplitude p u : ℂ) * wave (phase t ω) u‖ ≤
      2 * a ^ (-p) / (ω - t / a) := by
  have hu : ∀ u ∈ Icc a b, 0 < u := fun u hu => ha.trans_le hu.1
  have hd1 := fun u hu' => phase_derivative t ω (hu u hu')
  have hd2 := fun u hu' => phaseD1_derivative t ω (hu u hu')
  have hdG := fun u hu' => amplitude_derivative p (hu u hu')
  have hc2 : ContinuousOn (phaseD2 t) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun u hu' => pow_ne_zero 2 (hu u hu').ne')
  have hcG : ContinuousOn (amplitudeD1 p) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun u hu' => Or.inl (hu u hu').ne'))
  have hpos : ∀ u ∈ Icc a b, 0 < phaseD1 t ω u := by
    intro u hu'
    have hh := div_le_div_of_nonneg_left ht ha hu'.1
    unfold phaseD1
    linarith
  exact positive_phase_decreasing_amplitude hab (phase t ω) (phaseD1 t ω)
    (phaseD2 t) (amplitude p) (amplitudeD1 p) hd1 hd2 hdG hc2 hcG hpos
    (fun u hu' => div_nonneg ht (sq_nonneg u))
    (fun u hu' => Real.rpow_nonneg (hu u hu').le _)
    (fun u hu' => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp)
      (Real.rpow_nonneg (hu u hu').le _))

end HardySupport.AFEOscillatoryPhases
end
end

/-! ## HardySupport.AFELowerNonstationary -/
section


/-! The nonstationary lower side of the AFE saddle. The negative quotient
is decreasing, so the bound uses only its right endpoint. -/
noncomputable section
namespace HardySupport.AFEOscillatoryPhases
open Set OscillatoryIntegral

theorem lower_frequency {a b t ω p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hω : 0 ≤ ω) (hp : p ≤ 1) (hgap : ω * b < t) :
    ‖∫ u in a..b, (amplitude p u : ℂ) * wave (phase t ω) u‖ ≤
      2 * b ^ (1 - p) / (t - ω * b) := by
  let U : ℝ → ℝ := fun u => u ^ (1 - p)
  let U' : ℝ → ℝ := fun u => (1 - p) * u ^ (-p)
  let V : ℝ → ℝ := fun u => t - ω * u
  let H : ℝ → ℝ := fun u => -U u / V u
  let H' : ℝ → ℝ := fun u => -(U' u * V u + U u * ω) / V u ^ 2
  have hu : ∀ u ∈ Icc a b, 0 < u := fun u hu => ha.trans_le hu.1
  have hv : ∀ u ∈ Icc a b, 0 < V u := by
    intro u hu'
    have hh := mul_le_mul_of_nonneg_left hu'.2 hω
    dsimp only [V]
    linarith
  have hU : ∀ u ∈ Icc a b, HasDerivAt U (U' u) u := by
    intro u hu'
    have he : (1 - p) - 1 = -p := by ring
    simpa only [U, U', he, one_mul, id_eq] using
      (hasDerivAt_id u).rpow_const (p := 1 - p) (Or.inl (hu u hu').ne')
  have hV (u : ℝ) : HasDerivAt V (-ω) u := by
    simpa only [V, mul_one, zero_sub] using
      (hasDerivAt_const u t).sub ((hasDerivAt_id u).const_mul ω)
  have hH : ∀ u ∈ Icc a b, HasDerivAt H (H' u) u := by
    intro u hu'
    simpa only [H, H', neg_div, mul_neg, sub_neg_eq_add] using
      ((hU u hu').div (hV u) (hv u hu').ne').neg
  have hcPow (q : ℝ) : ContinuousOn (fun u : ℝ => u ^ q) (Icc a b) :=
    continuousOn_id.rpow_const (fun u hu' => Or.inl (hu u hu').ne')
  have hcU : ContinuousOn U (Icc a b) := hcPow (1 - p)
  have hcU' : ContinuousOn U' (Icc a b) := continuousOn_const.mul (hcPow (-p))
  have hcV : ContinuousOn V (Icc a b) := by unfold V; fun_prop
  have hcH' : ContinuousOn H' (Icc a b) :=
    ((hcU'.mul hcV).add (hcU.mul continuousOn_const)).neg.div (hcV.pow 2)
      (fun u hu' => pow_ne_zero 2 (hv u hu').ne')
  have hcF' : ContinuousOn (phaseD1 t ω) (Icc a b) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun u hu' => (hu u hu').ne'))
  have hneg : ∀ u ∈ Icc a b, H u ≤ 0 := by
    intro u hu'
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.rpow_nonneg (hu u hu').le _)) (hv u hu').le
  have hdec : ∀ u ∈ Icc a b, H' u ≤ 0 := by
    intro u hu'
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply neg_nonpos.mpr
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (hu u hu').le _)) (hv u hu').le)
      (mul_nonneg (Real.rpow_nonneg (hu u hu').le _) hω)
  have he : ∀ u ∈ Icc a b, H u * phaseD1 t ω u = amplitude p u := by
    intro u hu'
    have hpow : u ^ (1 - p) = u ^ (-p) * u := by
      rw [show 1 - p = -p + 1 by ring, Real.rpow_add (hu u hu'), Real.rpow_one]
    have hd : phaseD1 t ω u = -(t - ω * u) / u := by
      unfold phaseD1
      field_simp [(hu u hu').ne'] <;> ring
    rw [hd]
    dsimp only [H, U, V, amplitude]
    calc
      _ = u ^ (1 - p) * ((t - ω * u)⁻¹ * (t - ω * u)) * u⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [inv_mul_cancel₀ (hv u hu').ne', mul_one, hpow, mul_assoc,
          mul_inv_cancel₀ (hu u hu').ne', mul_one]
  have hh := norm_integral_le_neg_two_right hab (phase t ω) (phaseD1 t ω) H H'
    (fun u hu' => phase_derivative t ω (hu u hu')) hH hcF' hcH' hneg hdec
  have hi : (∫ u in a..b, ((H u * phaseD1 t ω u : ℝ) : ℂ) * wave (phase t ω) u) =
      ∫ u in a..b, (amplitude p u : ℂ) * wave (phase t ω) u := by
    apply intervalIntegral.integral_congr
    intro u hu'
    dsimp only
    rw [he u (by simpa only [uIcc_of_le hab] using hu')]
  rw [hi] at hh
  simpa only [H, U, V, neg_div, mul_neg, neg_mul, neg_neg, mul_div_assoc] using hh

end HardySupport.AFEOscillatoryPhases
end
end
