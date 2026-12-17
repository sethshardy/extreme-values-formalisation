import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.StirlingLogExpansion -/
section


/-! Uniform elementary logarithm expansion for the bounded-strip Stirling formula. -/
noncomputable section
namespace HardySupport.StirlingLog
open Complex

def point (a u : ℝ) : ℂ := (a : ℂ) + (u : ℂ) * I
def shift (a u : ℝ) : ℂ := -((a : ℂ) * I) / (u : ℂ)
def base (u : ℝ) : ℂ := (Real.log u : ℂ) + (Real.pi / 2 : ℂ) * I
def exponent (z : ℂ) : ℂ := (z - 1 / 2) * Complex.log z - z
def leading (a u : ℝ) : ℂ := ((a : ℂ) - 1 / 2) * base u + (u : ℂ) * I * (base u - 1)

theorem shift_norm (a : ℝ) {u : ℝ} (hu : 0 < u) : ‖shift a u‖ = |a| / u := by
  simp only [shift, norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs, abs_of_pos hu]

theorem shift_re (a u : ℝ) : (shift a u).re = 0 := by
  simp [shift, Complex.div_re, Complex.mul_re]

theorem point_factor (a : ℝ) {u : ℝ} (hu : 0 < u) :
    point a u = (u : ℂ) * I * (1 + shift a u) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  unfold point shift
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem log_point (a : ℝ) {u : ℝ} (hu : 0 < u) :
    Complex.log (point a u) = base u + Complex.log (1 + shift a u) := by
  have hre : (1 + shift a u).re = 1 := by simp [shift_re]
  have hne : (1 : ℂ) + shift a u ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    rw [hre] at hh
    norm_num at hh
  have ha : |((1 : ℂ) + shift a u).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; norm_num))
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have harg : ((u : ℂ) * I).arg + ((1 : ℂ) + shift a u).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_real_mul _ hu, Complex.arg_I]
    rcases abs_lt.mp ha with ⟨hlo, hhi⟩
    constructor <;> linarith [Real.pi_pos]
  rw [point_factor a hu, Complex.log_mul (mul_ne_zero hu0 I_ne_zero) hne harg,
    Complex.log_ofReal_mul hu I_ne_zero, Complex.log_I]
  rfl

theorem log_remainder_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hh := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz (by norm_num : (1 / 2 : ℝ) < 1))
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hm := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)
  linarith

theorem error_formula (a : ℝ) {u : ℝ} (hu : 0 < u) :
    exponent (point a u) - leading a u =
      (point a u - 1 / 2) * (Complex.log (1 + shift a u) - shift a u) +
        ((a : ℂ) - 1 / 2) * shift a u := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hc : (u : ℂ) * I * shift a u = (a : ℂ) := by
    unfold shift
    field_simp
    ring_nf
    simp [Complex.I_sq]
  unfold exponent leading
  rw [log_point a hu]
  dsimp [point] at *
  linear_combination hc

theorem norm_upper_error {a u : ℝ} (ha : |a| ≤ 2) (hu : 4 ≤ u) :
    ‖exponent (point a u) - leading a u‖ ≤ 16 / u := by
  have hu0 : 0 < u := by linarith
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have ha3 : |a - 1 / 2| ≤ 3 := by
    rcases abs_le.mp ha with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have han : ‖(a : ℂ) - 1 / 2‖ ≤ 3 := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ha3
  have hp : ‖point a u - 1 / 2‖ ≤ 2 * u := by
    have he : point a u - 1 / 2 = ((a : ℂ) - 1 / 2) + (u : ℂ) * I := by unfold point; ring
    rw [he]
    have hh := norm_add_le ((a : ℂ) - 1 / 2) ((u : ℂ) * I)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, Complex.norm_I, mul_one] at hh
    linarith
  have hd : ‖shift a u‖ ≤ 2 / u := by
    rw [shift_norm a hu0]
    exact div_le_div_of_nonneg_right ha hu0.le
  have hdhalf : ‖shift a u‖ ≤ 1 / 2 := by
    apply hd.trans
    exact (div_le_iff₀ hu0).mpr (by linarith)
  have hr : ‖Complex.log (1 + shift a u) - shift a u‖ ≤ (2 / u) ^ 2 :=
    (log_remainder_le hdhalf).trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  rw [error_formula a hu0]
  calc
    _ ≤ ‖point a u - 1 / 2‖ * ‖Complex.log (1 + shift a u) - shift a u‖ +
        ‖(a : ℂ) - 1 / 2‖ * ‖shift a u‖ := by
      simpa only [norm_mul] using norm_add_le
        ((point a u - 1 / 2) * (Complex.log (1 + shift a u) - shift a u))
        (((a : ℂ) - 1 / 2) * shift a u)
    _ ≤ (2 * u) * (2 / u) ^ 2 + 3 * (2 / u) := by gcongr
    _ = 14 / u := by field_simp <;> ring
    _ ≤ 16 / u := div_le_div_of_nonneg_right (by norm_num) hu0.le

end HardySupport.StirlingLog
end
end

/-! ## HardySupport.StirlingModelBounds -/
section


/-! Elementary sector geometry, conjugation and relative-error calculus for chi Stirling. -/
noncomputable section
namespace HardySupport.StirlingModel
open Complex StirlingLog

theorem exponent_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    exponent (starRingEnd ℂ z) = starRingEnd ℂ (exponent z) := by
  unfold exponent
  rw [Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz)]
  simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat]

theorem norm_lower_error {a u : ℝ} (ha : |a| ≤ 2) (hu : 4 ≤ u) :
    ‖exponent (starRingEnd ℂ (point a u)) - starRingEnd ℂ (leading a u)‖ ≤ 16 / u := by
  have hs : point a u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simp only [point, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; linarith))
  rw [exponent_conj hs, ← map_sub, Complex.norm_conj]
  exact norm_upper_error ha hu

theorem sector_of_norm_re {z : ℂ} (hn : 4 ≤ ‖z‖) (hr : -2 ≤ z.re) :
    |z.arg| ≤ Real.pi - Real.pi / 3 := by
  have hn0 : 0 < ‖z‖ := by linarith
  have hz : z ≠ 0 := norm_pos_iff.mp hn0
  have hc : Real.cos (Real.pi - Real.pi / 3) ≤ Real.cos |z.arg| := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_abs, Complex.cos_arg hz]
    apply (le_div_iff₀ hn0).mpr
    nlinarith
  exact (Real.strictAntiOn_cos.le_iff_ge
    (show Real.pi - Real.pi / 3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show |z.arg| ∈ Set.Icc 0 Real.pi from ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩)).mp hc

theorem norm_exp_le_three {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z‖ ≤ 3 := by
  have h := norm_add_le (Complex.exp z - 1) (1 : ℂ)
  simp only [sub_add_cancel, norm_one] at h
  have he := Complex.norm_exp_sub_one_le hz
  linarith

theorem relative_error_bound {A B z : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hA : ‖A - 1‖ ≤ ε) (hB : ‖B - 1‖ ≤ ε) (hz : ‖z‖ ≤ 1) :
    ‖A / B * Complex.exp z - 1‖ ≤ 12 * ε + 2 * ‖z‖ := by
  have htri : (1 : ℝ) ≤ ‖B - 1‖ + ‖B‖ := by
    simpa only [sub_add_cancel, norm_one, norm_sub_rev] using norm_add_le ((1 : ℂ) - B) B
  have hBn : (1 / 2 : ℝ) ≤ ‖B‖ := by linarith
  have hB0 : B ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖B‖ ≠ 0)
  have hAB : ‖A - B‖ ≤ 2 * ε := by
    have hh := norm_sub_le (A - 1) (B - 1)
    rw [show A - 1 - (B - 1) = A - B by ring] at hh
    linarith
  have hratio : ‖A / B - 1‖ ≤ 4 * ε := by
    rw [show A / B - 1 = (A - B) / B by field_simp, norm_div]
    calc
      _ ≤ (2 * ε) / ‖B‖ := div_le_div_of_nonneg_right hAB (norm_nonneg _)
      _ ≤ (2 * ε) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hBn
      _ = 4 * ε := by ring
  rw [show A / B * Complex.exp z - 1 = (A / B - 1) * Complex.exp z + (Complex.exp z - 1) by ring]
  calc
    _ ≤ ‖A / B - 1‖ * ‖Complex.exp z‖ + ‖Complex.exp z - 1‖ := by
      simpa only [norm_mul] using norm_add_le ((A / B - 1) * Complex.exp z) (Complex.exp z - 1)
    _ ≤ (4 * ε) * 3 + 2 * ‖z‖ := by
      exact add_le_add (mul_le_mul hratio (norm_exp_le_three hz) (norm_nonneg _) (by positivity))
        (Complex.norm_exp_sub_one_le hz)
    _ = _ := by ring

end HardySupport.StirlingModel
end
end
