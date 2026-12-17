import HardyNearZeros.GammaSectorConsequences
import HardySupport.StirlingModelBounds

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ChiStirlingModel -/
section



/-! Exact chi main-term normalisation and its uniform elementary remainder. -/
noncomputable section
namespace HardyNearZeros.ChiStirlingModel
open Complex HardySupport.StirlingLog HardySupport.StirlingModel ClassicalInputs

def numRe (σ : ℝ) : ℝ := (1 - σ) / 2
def denRe (σ : ℝ) : ℝ := σ / 2
def height (t : ℝ) : ℝ := t / 2
def modelExponent (σ t : ℝ) : ℂ :=
  (point σ t - 1 / 2) * Complex.log (Real.pi : ℂ) +
    starRingEnd ℂ (leading (numRe σ) (height t)) - leading (denRe σ) (height t)
def correction (σ t : ℝ) : ℂ :=
  (exponent (starRingEnd ℂ (point (numRe σ) (height t))) -
    starRingEnd ℂ (leading (numRe σ) (height t))) -
      (exponent (point (denRe σ) (height t)) - leading (denRe σ) (height t))

theorem numRe_bound {σ : ℝ} (hσ : |σ| ≤ 2) : |numRe σ| ≤ 2 := by
  rcases abs_le.mp hσ with ⟨hlo, hhi⟩
  exact abs_le.mpr ⟨by dsimp [numRe]; linarith, by dsimp [numRe]; linarith⟩

theorem denRe_bound {σ : ℝ} (hσ : |σ| ≤ 2) : |denRe σ| ≤ 2 := by
  rcases abs_le.mp hσ with ⟨hlo, hhi⟩
  exact abs_le.mpr ⟨by dsimp [denRe]; linarith, by dsimp [denRe]; linarith⟩

theorem numerator_argument (σ t : ℝ) :
    (1 - point σ t) / 2 = starRingEnd ℂ (point (numRe σ) (height t)) := by
  simp only [point, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  dsimp [numRe, height]
  push_cast
  ring

theorem denominator_argument (σ t : ℝ) :
    point σ t / 2 = point (denRe σ) (height t) := by
  dsimp [point, denRe, height]
  push_cast
  ring

theorem main_ne_zero (σ : ℝ) {t : ℝ} (ht : 0 < t) : chiMain σ t ≠ 0 := by
  have hx : 0 < t / (2 * Real.pi) := by positivity
  unfold chiMain
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by
    exact_mod_cast (Real.rpow_pos_of_pos hx (1 / 2 - σ)).ne')) (Complex.exp_ne_zero _)

theorem stirlingMain_ne_zero (z : ℂ) : stirlingMain z ≠ 0 := by
  unfold stirlingMain
  exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne')
    (Complex.exp_ne_zero _)

theorem log_scale_ratio {t : ℝ} (ht : 0 < t) :
    Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
  rw [Real.log_div ht.ne' (by positivity : 2 * Real.pi ≠ 0),
    Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_div ht.ne' two_ne_zero]
  ring

theorem log_phase_scale {t : ℝ} (ht : 0 < t) :
    Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1 := by
  rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring,
    Real.log_div (by positivity : t / (2 * Real.pi) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]

theorem leading_exponent_identity (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    modelExponent σ t = (((1 / 2 - σ) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) +
      (Real.pi / 4 : ℂ) * I - I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) := by
  rw [log_phase_scale ht, log_scale_ratio ht]
  unfold modelExponent leading base point height numRe denRe
  simp only [map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.ofReal_log Real.pi_pos.le]
  push_cast
  ring

theorem main_eq_exp (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    chiMain σ t = Complex.exp (modelExponent σ t) := by
  have hx : 0 < t / (2 * Real.pi) := by positivity
  unfold chiMain
  rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [leading_exponent_identity σ ht]
  push_cast
  ring

theorem normalized_main_ratio (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.pi : ℂ) ^ (point σ t - 1 / 2) *
        stirlingMain (starRingEnd ℂ (point (numRe σ) (height t))) /
          stirlingMain (point (denRe σ) (height t)) / chiMain σ t =
      Complex.exp (correction σ t) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'
  have he : correction σ t = (point σ t - 1 / 2) * Complex.log (Real.pi : ℂ) +
      exponent (starRingEnd ℂ (point (numRe σ) (height t))) -
        exponent (point (denRe σ) (height t)) - modelExponent σ t := by
    unfold correction modelExponent
    ring
  rw [main_eq_exp σ ht, he, Complex.exp_sub, Complex.exp_sub, Complex.exp_add]
  unfold stirlingMain exponent
  rw [Complex.cpow_def_of_ne_zero hπ]
  field_simp [hc, Complex.exp_ne_zero] <;> ring

theorem denominator_gamma_ne_zero (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.Gamma (point (denRe σ) (height t)) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n he
  have hh := congrArg Complex.im he
  simp [point, height] at hh
  linarith

theorem normalization_identity (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    chiStandard (point σ t) / chiMain σ t =
      ((Complex.Gamma (starRingEnd ℂ (point (numRe σ) (height t))) /
          stirlingMain (starRingEnd ℂ (point (numRe σ) (height t)))) /
        (Complex.Gamma (point (denRe σ) (height t)) / stirlingMain (point (denRe σ) (height t)))) *
          Complex.exp (correction σ t) := by
  rw [← normalized_main_ratio σ ht]
  unfold chiStandard
  rw [numerator_argument, denominator_argument]
  field_simp [denominator_gamma_ne_zero σ ht, stirlingMain_ne_zero, main_ne_zero σ ht] <;> ring

theorem norm_correction {σ t : ℝ} (hσ : |σ| ≤ 2) (ht : 8 ≤ t) :
    ‖correction σ t‖ ≤ 64 / t := by
  have hu : 4 ≤ height t := by dsimp [height]; linarith
  have hn := norm_lower_error (numRe_bound hσ) hu
  have hd := norm_upper_error (denRe_bound hσ) hu
  have hh := norm_sub_le
    (exponent (starRingEnd ℂ (point (numRe σ) (height t))) -
      starRingEnd ℂ (leading (numRe σ) (height t)))
    (exponent (point (denRe σ) (height t)) - leading (denRe σ) (height t))
  change ‖correction σ t‖ ≤ _ at hh
  have he : 16 / height t + 16 / height t = 64 / t := by unfold height; ring
  linarith

end HardyNearZeros.ChiStirlingModel
end
end

/-! ## HardyNearZeros.ChiStirlingLargeHeight -/
section


/-! Uniform large-height chi Stirling estimate conditional on the exact C01 input. -/
noncomputable section
namespace HardyNearZeros.ChiStirlingLargeHeight
open Complex ClassicalInputs ChiStirlingModel HardySupport.StirlingLog HardySupport.StirlingModel

theorem exists_gamma_point_bounds (hΓ : ComplexStirlingEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ a u : ℝ, |a| ≤ 2 → 4 ≤ u →
      ‖Complex.Gamma (point a u) / stirlingMain (point a u) - 1‖ ≤ C / u ∧
      ‖Complex.Gamma (starRingEnd ℂ (point a u)) /
          stirlingMain (starRingEnd ℂ (point a u)) - 1‖ ≤ C / u := by
  obtain ⟨C, hC, hb⟩ := hΓ (Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨C, hC, ?_⟩
  intro a u ha hu
  have hu0 : 0 < u := by linarith
  have hn : u ≤ ‖point a u‖ := by
    simpa [point, abs_of_pos hu0] using Complex.abs_im_le_norm (point a u)
  have hre : -2 ≤ (point a u).re := by simpa [point] using (abs_le.mp ha).1
  have hn4 : 4 ≤ ‖point a u‖ := hu.trans hn
  have hnc : u ≤ ‖starRingEnd ℂ (point a u)‖ := by simpa only [Complex.norm_conj] using hn
  have hrc : -2 ≤ (starRingEnd ℂ (point a u)).re := by simpa using hre
  have hnc4 : 4 ≤ ‖starRingEnd ℂ (point a u)‖ := hu.trans hnc
  constructor
  · exact (hb _ (by linarith) (sector_of_norm_re hn4 hre)).trans
      (div_le_div_of_nonneg_left hC.le hu0 hn)
  · exact (hb _ (by linarith) (sector_of_norm_re hnc4 hrc)).trans
      (div_le_div_of_nonneg_left hC.le hu0 hnc)

theorem exists_bound (hΓ : ComplexStirlingEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∃ T0 : ℝ, 64 ≤ T0 ∧ ∀ σ t : ℝ,
      |σ| ≤ 2 → T0 ≤ t → ‖chiStandard (point σ t) / chiMain σ t - 1‖ ≤ K / t := by
  obtain ⟨C, hC, hgamma⟩ := exists_gamma_point_bounds hΓ
  refine ⟨24 * C + 128, by positivity, 64 + 8 * C, by linarith, ?_⟩
  intro σ t hσ ht
  have ht0 : 0 < t := by linarith
  have ht64 : 64 ≤ t := by linarith
  have hu : 4 ≤ height t := by dsimp [height]; linarith
  have hu0 : 0 < height t := by linarith
  have hn := (hgamma (numRe σ) (height t) (numRe_bound hσ) hu).2
  have hd := (hgamma (denRe σ) (height t) (denRe_bound hσ) hu).1
  have he0 : 0 ≤ C / height t := by positivity
  have hehalf : C / height t ≤ 1 / 2 := by
    apply (div_le_iff₀ hu0).mpr
    dsimp [height]
    linarith
  have hcorr := norm_correction hσ (by linarith : 8 ≤ t)
  have hc1 : ‖correction σ t‖ ≤ 1 := hcorr.trans ((div_le_one ht0).mpr ht64)
  rw [normalization_identity σ ht0]
  apply (relative_error_bound he0 hehalf hn hd hc1).trans
  calc
    _ ≤ 12 * (C / height t) + 2 * (64 / t) := by gcongr
    _ = (24 * C + 128) / t := by unfold height; ring

end HardyNearZeros.ChiStirlingLargeHeight
end
end
