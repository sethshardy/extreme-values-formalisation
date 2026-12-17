import HardyNearZeros.PaperStatements
import HardyNearZeros.ZetaRegularParts
import HardyNearZeros.MovingCutoffs
import HardyNearZeros.AFEPoissonCoefficients
import HardySupport.AFELowerNonstationary
import HardySupport.SecondDerivativeTest
import HardySupport.WeightedPrimitiveBound

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.AFEBoundedHeight -/
section



/-! Bounded-height part of C08. No approximate functional equation is used. -/
noncomputable section
namespace HardyNearZeros.AFEBoundedHeight

theorem piece_bound (s : ℂ) (hs : 0 ≤ s.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ positiveIntegersUpTo x, 1 / (n : ℂ) ^ s‖ ≤ x := by
  calc
    _ ≤ ∑ n ∈ positiveIntegersUpTo x, ‖1 / (n : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ positiveIntegersUpTo x, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by
        exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < n := by linarith
      have hncast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
      rw [norm_div, norm_one, hncast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (Real.one_le_rpow hn1 hs)).trans (by norm_num)
    _ = (⌊x⌋₊ : ℝ) := by simp [positiveIntegersUpTo, Nat.card_Icc]
    _ ≤ x := Nat.floor_le hx

theorem chi_norm (t : ℝ) : ‖chiStandard (criticalPoint t)‖ = 1 := by
  have hn : Complex.Gamma (criticalPoint t / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num [criticalPoint, Complex.mul_re])
  have he : (1 - criticalPoint t) / 2 = starRingEnd ℂ (criticalPoint t / 2) := by
    rw [map_div₀, Complex.conj_ofNat]
    congr 1
    apply Complex.ext <;> norm_num [criticalPoint, Complex.mul_re, Complex.mul_im]
  have hp : ‖(Real.pi : ℂ) ^ (criticalPoint t - 1 / 2)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    norm_num [criticalPoint, Complex.mul_re]
  unfold chiStandard
  rw [norm_div, norm_mul, hp, he, Complex.Gamma_conj, Complex.norm_conj, one_mul,
    div_self (norm_ne_zero_iff.2 hn)]

theorem cutoffs_le {t x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : 2 * Real.pi * x * y = t) : x ≤ t ∧ y ≤ t := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have h1 : x ≤ x * y := by nlinarith
  have h2 : y ≤ x * y := by nlinarith
  have h3 : 0 ≤ (2 * Real.pi - 1) * (x * y) :=
    mul_nonneg (by linarith [Real.pi_gt_three]) (mul_nonneg hx0 hy0)
  constructor <;> nlinarith [Real.pi_gt_three]

theorem zeta_bound {t : ℝ} (ht : 2 ≤ t) :
    ‖riemannZeta (criticalPoint t)‖ ≤ 7 / 2 + 4 * t := by
  have hh := ZetaPositiveGrowth.norm_zeta_le_strip (s := criticalPoint t)
    (by norm_num [criticalPoint, Complex.mul_re])
    (by simpa [criticalPoint, Complex.mul_im, abs_of_pos (by linarith : 0 < t)] using
      (show (1 : ℝ) ≤ t by linarith))
  have hn : ‖criticalPoint t‖ ≤ 1 / 2 + t := by
    have h := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * Complex.I)
    simpa [criticalPoint, norm_mul, abs_of_pos (by linarith : 0 < t)] using h
  linarith

theorem residual_bound {t x y : ℝ} (ht : 2 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : 2 * Real.pi * x * y = t) :
    ‖riemannZeta (criticalPoint t) - firstDirichletPiece x t -
      chiStandard (criticalPoint t) * secondDirichletPiece y t‖ ≤ 7 / 2 + 6 * t := by
  have hfirst : ‖firstDirichletPiece x t‖ ≤ x :=
    piece_bound _ (by norm_num [criticalPoint, Complex.mul_re]) (by linarith)
  have hsecond : ‖secondDirichletPiece y t‖ ≤ y :=
    piece_bound _ (by norm_num [Complex.sub_re, Complex.mul_re]) (by linarith)
  have hχ : ‖chiStandard (criticalPoint t) * secondDirichletPiece y t‖ ≤ y := by
    rw [norm_mul, chi_norm, one_mul]
    exact hsecond
  have h1 := norm_sub_le (riemannZeta (criticalPoint t)) (firstDirichletPiece x t)
  have h2 := norm_sub_le (riemannZeta (criticalPoint t) - firstDirichletPiece x t)
    (chiStandard (criticalPoint t) * secondDirichletPiece y t)
  obtain ⟨hxt, hyt⟩ := cutoffs_le hx hy hxy
  linarith [zeta_bound ht]

theorem exists_bounded_estimate (H : ℝ) (hH : 2 ≤ H) : ∃ C : ℝ, 0 < C ∧
    ∀ t x y : ℝ, 2 ≤ t → t ≤ H → 1 ≤ x → 1 ≤ y → 2 * Real.pi * x * y = t →
      ‖riemannZeta (criticalPoint t) - firstDirichletPiece x t -
        chiStandard (criticalPoint t) * secondDirichletPiece y t‖ ≤
          C * (x ^ (-1 / 2 : ℝ) * Real.log |t| + y ^ (-1 / 2 : ℝ)) := by
  have hH0 : 0 < H := by linarith
  have hp : 0 < H ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hH0 _
  let C := (4 + 6 * H) / H ^ (-1 / 2 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t x y ht htH hx hy hxy
  have hyH := (cutoffs_le hx hy hxy).2.trans htH
  have hlog : 0 ≤ Real.log |t| := Real.log_nonneg (by rw [abs_of_pos (by linarith : 0 < t)]; linarith)
  have hpow : H ^ (-1 / 2 : ℝ) ≤ y ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith : 0 < y) hyH (by norm_num)
  have he : C * H ^ (-1 / 2 : ℝ) = 4 + 6 * H := by
    dsimp [C]
    exact div_mul_cancel₀ _ hp.ne'
  have hbudget := mul_le_mul_of_nonneg_left
    (hpow.trans (le_add_of_nonneg_left (mul_nonneg
      (Real.rpow_nonneg (by linarith : 0 ≤ x) (-1 / 2 : ℝ)) hlog))) hC.le
  rw [he] at hbudget
  exact (residual_bound ht hx hy hxy).trans (by linarith)

end HardyNearZeros.AFEBoundedHeight
end
end

/-! ## HardyNearZeros.AFEFunctionalIdentities -/
section


/-! Exact functional-equation identities for the actual C08 residual.
No approximate functional equation is used. -/
noncomputable section
open scoped ComplexConjugate
namespace HardyNearZeros.AFEFunctionalIdentities
open Complex Set MeasureTheory

def residual (t x y : ℝ) : ℂ :=
  riemannZeta (criticalPoint t) - firstDirichletPiece x t -
    chiStandard (criticalPoint t) * secondDirichletPiece y t

def budget (t x y : ℝ) : ℝ :=
  x ^ (-1 / 2 : ℝ) * Real.log |t| + y ^ (-1 / 2 : ℝ)

theorem cpow_conj_real (u : ℝ) (hu : 0 < u) (s : ℂ) :
    conj ((u : ℂ) ^ s) = (u : ℂ) ^ conj s := by
  have ha : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu.le]
    exact Real.pi_ne_zero.symm
  simpa only [Complex.conj_ofReal] using (Complex.cpow_conj (u : ℂ) s ha).symm

theorem remainder_conj (s : ℂ) :
    ZetaPositiveGrowth.remainder (conj s) = conj (ZetaPositiveGrowth.remainder s) := by
  unfold ZetaPositiveGrowth.remainder
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  dsimp only
  rw [map_mul, cpow_conj_real u hu0]
  simp [Complex.conj_ofNat]

theorem zeta_conj {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hcs : 0 < (conj s).re := by simpa using hs
  have hcs1 : conj s ≠ 1 := by
    intro he
    have hh := congrArg conj he
    simp only [Complex.conj_conj, map_one] at hh
    exact hs1 hh
  rw [ZetaPositiveGrowth.formula_at_one hcs hcs1,
    ZetaPositiveGrowth.formula_at_one hs hs1, remainder_conj]
  simp [Complex.conj_ofNat]

theorem chi_eq_gammaR_ratio (s : ℂ) :
    chiStandard s = Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm,
    ← Complex.cpow_sub _ _ hp]
  have he : -(1 - s) / 2 - (-s / 2) = s - 1 / 2 := by ring
  rw [he]
  unfold chiStandard
  ring

theorem functional_equation {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta s = chiStandard s * riemannZeta (1 - s) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have h1s : 0 < (1 - s).re := by simpa using sub_pos.mpr hs1
  have h1s0 : 1 - s ≠ 0 := by intro he; simp [he] at h1s
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero h1s0,
    chi_eq_gammaR_ratio, completedRiemannZeta_one_sub]
  field_simp [Complex.Gammaℝ_ne_zero_of_re_pos hs,
    Complex.Gammaℝ_ne_zero_of_re_pos h1s]

theorem critical_functional_equation (t : ℝ) :
    riemannZeta (criticalPoint t) =
      chiStandard (criticalPoint t) * conj (riemannZeta (criticalPoint t)) := by
  have hre : (criticalPoint t).re = 1 / 2 := by simp [criticalPoint]
  have hs1 : criticalPoint t ≠ 1 := by intro he; rw [he] at hre; norm_num at hre
  have he : 1 - criticalPoint t = conj (criticalPoint t) := by
    apply Complex.ext <;> simp [criticalPoint] <;> ring
  calc
    _ = chiStandard (criticalPoint t) * riemannZeta (1 - criticalPoint t) :=
      functional_equation (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    _ = _ := by rw [he, zeta_conj (by rw [hre]; norm_num) hs1]

theorem pieces_conj (x t : ℝ) :
    secondDirichletPiece x t = conj (firstDirichletPiece x t) := by
  unfold firstDirichletPiece secondDirichletPiece
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hn).1)
  have hncast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  rw [map_div₀, map_one, hncast, cpow_conj_real _ hn0]
  congr 2
  simp [criticalPoint, Complex.conj_ofNat, sub_eq_add_neg]

theorem residual_swap (t x y : ℝ) :
    residual t x y = chiStandard (criticalPoint t) * conj (residual t y x) := by
  have hchi : chiStandard (criticalPoint t) * conj (chiStandard (criticalPoint t)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AFEBoundedHeight.chi_norm]
    norm_num
  unfold residual
  simp only [map_sub, map_mul, pieces_conj, Complex.conj_conj]
  have hz := critical_functional_equation t
  linear_combination hz + hchi * firstDirichletPiece x t

theorem residual_norm_swap (t x y : ℝ) : ‖residual t x y‖ = ‖residual t y x‖ := by
  rw [residual_swap t x y, norm_mul, AFEBoundedHeight.chi_norm, one_mul, Complex.norm_conj]

theorem budget_swap_le {t x y : ℝ} (ht : 4 ≤ t) (hx : 1 ≤ x) (hxy : x ≤ y) :
    budget t y x ≤ budget t x y := by
  have hl : 1 ≤ Real.log |t| := by
    rw [abs_of_pos (by linarith : 0 < t)]
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hh := Real.log_le_log (Real.exp_pos 1) (le_trans he.le ht)
    simpa only [Real.log_exp] using hh
  have hp : y ^ (-1 / 2 : ℝ) ≤ x ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
  unfold budget
  nlinarith

end HardyNearZeros.AFEFunctionalIdentities
end
end

/-! ## HardyNearZeros.AFECutoffReduction -/
section



/-! Restore arbitrary real cutoffs from the integer-cutoff analytic estimate.
The estimate supplied to the final reduction is an explicit hypothesis;
this file does not claim to prove that analytic estimate. -/
noncomputable section
namespace HardyNearZeros.AFECutoffReduction
open AFEFunctionalIdentities

theorem cutoff_card {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (K : ℕ)
    (hgap : b - a ≤ K) : (positiveIntegersUpTo b \ positiveIntegersUpTo a).card ≤ K := by
  classical
  have hfloor : Nat.floor b ≤ Nat.floor a + K := by
    have hb := Nat.floor_le (by linarith : 0 ≤ b)
    have ha' := Nat.lt_floor_add_one a
    have hh : (Nat.floor b : ℝ) < ((Nat.floor a + K + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hh' : Nat.floor b < Nat.floor a + K + 1 := by exact_mod_cast hh
    omega
  have he : positiveIntegersUpTo b \ positiveIntegersUpTo a =
      Finset.Ioc (Nat.floor a) (Nat.floor b) := by
    ext n
    simp only [positiveIntegersUpTo, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he, Nat.card_Ioc]
  omega

theorem piece_difference {s : ℂ} (hs : s.re = 1 / 2) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (K : ℕ) (hgap : b - a ≤ K) :
    ‖(∑ n ∈ positiveIntegersUpTo b, 1 / (n : ℂ) ^ s) -
      (∑ n ∈ positiveIntegersUpTo a, 1 / (n : ℂ) ^ s)‖ ≤ K * a ^ (-1 / 2 : ℝ) := by
  classical
  have hsub : positiveIntegersUpTo a ⊆ positiveIntegersUpTo b := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hab)⟩
  rw [← Finset.sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ n ∈ positiveIntegersUpTo b \ positiveIntegersUpTo a, ‖1 / (n : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ positiveIntegersUpTo b \ positiveIntegersUpTo a, a ^ (-1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
      have hna : Nat.floor a < n := by
        have hh := (Finset.mem_sdiff.mp hn).2
        simp only [positiveIntegersUpTo, Finset.mem_Icc, hn1, true_and, not_le] at hh
        exact hh
      have hn0 : 0 < n := by omega
      have he : ‖1 / (n : ℂ) ^ s‖ = (n : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn0, hs,
          show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
        rw [one_div]
      rw [he]
      exact Real.rpow_le_rpow_of_nonpos (z := (-1 / 2 : ℝ)) (by linarith : 0 < a)
        (Nat.lt_of_floor_lt hna).le (by norm_num)
    _ = ((positiveIntegersUpTo b \ positiveIntegersUpTo a).card : ℝ) * a ^ (-1 / 2 : ℝ) := by simp
    _ ≤ K * a ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast cutoff_card ha hab K hgap) (Real.rpow_nonneg (by linarith) _)

theorem floor_geometry {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Nat.floor x ∧ (Nat.floor x : ℝ) ≤ x ∧ x ≤ 2 * (Nat.floor x : ℝ) := by
  have hn : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
  have hf := Nat.floor_le (by linarith : 0 ≤ x)
  have hh := Nat.lt_floor_add_one x
  have hn' : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast hn
  exact ⟨hn, hf, by linarith⟩

def roundedDual (x y : ℝ) : ℝ := x * y / Nat.floor x

theorem rounded_geometry {t x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x)
    (hprod : 2 * Real.pi * x * y = t) :
    1 ≤ roundedDual x y ∧ y ≤ roundedDual x y ∧ roundedDual x y - y ≤ 2 ∧
      roundedDual x y ≤ 4 * (Nat.floor x : ℝ) ∧
      2 * Real.pi * (Nat.floor x : ℝ) * roundedDual x y = t := by
  obtain ⟨hn, hnx, hxn⟩ := floor_geometry hx
  have hn0 : (0 : ℝ) < Nat.floor x := by exact_mod_cast (show 0 < Nat.floor x by omega)
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hrem : x - Nat.floor x ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  have hlow : y ≤ roundedDual x y := by
    apply (le_div_iff₀ hn0).mpr
    nlinarith
  have hhigh : roundedDual x y ≤ y + 2 := by
    apply (div_le_iff₀ hn0).mpr
    have hh := mul_le_mul_of_nonneg_left hrem hy0
    nlinarith
  refine ⟨hy.trans hlow, hlow, by linarith, ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast hn
    linarith
  · unfold roundedDual
    field_simp
    nlinarith

theorem inverse_sqrt_floor {x : ℝ} (hx : 1 ≤ x) :
    (Nat.floor x : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * x ^ (-1 / 2 : ℝ) := by
  obtain ⟨hn, hnx, hxn⟩ := floor_geometry hx
  have hx0 : 0 < x := by linarith
  have h1 : (Nat.floor x : ℝ) ^ (-1 / 2 : ℝ) ≤ (x / 2) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (1 / 2 : ℝ) ≤ 2 ^ (-1 / 2 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 : ℝ) ≤ -1 / 2)
    simpa only [Real.rpow_neg_one, one_div] using hh
  have hp : 0 < (2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.div_rpow hx0.le (by norm_num)] at h1
  apply h1.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Real.rpow_nonneg hx0.le (-1 / 2 : ℝ)]

theorem budget_nonneg {t x y : ℝ} (ht : 2 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 ≤ budget t x y := by
  have hl : 0 ≤ Real.log |t| := Real.log_nonneg (by
    rw [abs_of_pos (by linarith : 0 < t)]
    linarith)
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hl)
    (Real.rpow_nonneg (by linarith) _)

theorem rounded_budget {t x y : ℝ} (ht : 2 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hyx : y ≤ x) (hprod : 2 * Real.pi * x * y = t) :
    budget t (Nat.floor x) (roundedDual x y) ≤ 2 * budget t x y := by
  have hg := rounded_geometry hx hy hyx hprod
  have hp := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < y) hg.2.1
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hl : 0 ≤ Real.log |t| := Real.log_nonneg (by
    rw [abs_of_pos (by linarith : 0 < t)]
    linarith)
  have hm := mul_le_mul_of_nonneg_right (inverse_sqrt_floor hx) hl
  unfold budget
  nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ y) (-1 / 2 : ℝ)]

theorem residual_rounding {t x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x)
    (hprod : 2 * Real.pi * x * y = t) :
    ‖residual t x y‖ ≤ ‖residual t (Nat.floor x) (roundedDual x y)‖ +
      2 * y ^ (-1 / 2 : ℝ) := by
  have hg := rounded_geometry hx hy hyx hprod
  have hp : firstDirichletPiece (Nat.floor x) t = firstDirichletPiece x t := by
    simp [firstDirichletPiece, positiveIntegersUpTo]
  have hdiff : ‖secondDirichletPiece (roundedDual x y) t - secondDirichletPiece y t‖ ≤
      2 * y ^ (-1 / 2 : ℝ) := by
    exact piece_difference (by simp [Complex.mul_re]) hy hg.2.1 2 hg.2.2.1
  have he : residual t x y = residual t (Nat.floor x) (roundedDual x y) +
      chiStandard (criticalPoint t) *
        (secondDirichletPiece (roundedDual x y) t - secondDirichletPiece y t) := by
    unfold AFEFunctionalIdentities.residual
    rw [hp]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul, AFEBoundedHeight.chi_norm, one_mul]
    exact add_le_add_left hdiff _)

theorem from_integer_bound {C t x y : ℝ} (hC : 0 ≤ C) (ht : 4 ≤ t)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x) (hprod : 2 * Real.pi * x * y = t)
    (h : ∀ (N : ℕ) (Y : ℝ), 1 ≤ N → 1 ≤ Y → Y ≤ 4 * N →
      2 * Real.pi * N * Y = t → ‖residual t N Y‖ ≤ C * budget t N Y) :
    ‖residual t x y‖ ≤ (2 * C + 2) * budget t x y := by
  have hg := rounded_geometry hx hy hyx hprod
  have hn := (floor_geometry hx).1
  have hh := h (Nat.floor x) (roundedDual x y) hn hg.1 hg.2.2.2.1 hg.2.2.2.2
  have hm := mul_le_mul_of_nonneg_left (rounded_budget (by linarith) hx hy hyx hprod) hC
  have hr := residual_rounding hx hy hyx hprod
  have hb : y ^ (-1 / 2 : ℝ) ≤ budget t x y := by
    apply le_add_of_nonneg_left
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by
      rw [abs_of_pos (by linarith : 0 < t)]
      linarith))
  nlinarith

theorem from_ordered_bound {C t x y : ℝ} (hC : 0 ≤ C) (ht : 4 ≤ t)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hprod : 2 * Real.pi * x * y = t)
    (h : ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Y ≤ X → 2 * Real.pi * X * Y = t →
      ‖residual t X Y‖ ≤ C * budget t X Y) :
    ‖residual t x y‖ ≤ C * budget t x y := by
  rcases le_total y x with hyx | hxy
  · exact h x y hx hy hyx hprod
  · rw [residual_norm_swap t x y]
    exact (h y x hy hx hxy (by nlinarith)).trans
      (mul_le_mul_of_nonneg_left (budget_swap_le ht hx hxy) hC)

theorem of_eventual_integer_bound
    (h : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ (t : ℝ) (N : ℕ) (Y : ℝ), T0 ≤ t → 1 ≤ N → 1 ≤ Y → Y ≤ 4 * N →
        2 * Real.pi * N * Y = t → ‖residual t N Y‖ ≤ C * budget t N Y) :
    ApproximateFunctionalEquationObligation chiStandard := by
  obtain ⟨C, hC, T0, hT0, hlarge⟩ := h
  obtain ⟨B, hB, hsmall⟩ := AFEBoundedHeight.exists_bounded_estimate T0 (by linarith)
  refine ⟨2 * C + 2 + B, by positivity, ?_⟩
  intro t x y ht hx hy hprod
  change ‖residual t x y‖ ≤ (2 * C + 2 + B) * budget t x y
  have hb := budget_nonneg ht hx hy
  by_cases hT : T0 ≤ t
  · have hh : ‖residual t x y‖ ≤ (2 * C + 2) * budget t x y := by
      apply from_ordered_bound (by positivity) (hT0.trans hT) hx hy hprod
      intro X Y hX hY hYX hXY
      exact from_integer_bound hC.le (hT0.trans hT) hX hY hYX hXY
        (fun N V hN hV hVN hNV => hlarge t N V hT hN hV hVN hNV)
    nlinarith
  · have hh := hsmall t x y ht (le_of_not_ge hT) hx hy hprod
    change ‖residual t x y‖ ≤ B * budget t x y at hh
    nlinarith

end HardyNearZeros.AFECutoffReduction
end
end

/-! ## HardyNearZeros.AFEGammaCoefficient -/
section



/-! Identify the completed oscillatory coefficient with the standard chi
factor, retaining the exponentially small complementary contribution. -/
noncomputable section
namespace HardyNearZeros.AFEGammaCoefficient
open Complex

def coefficient (s : ℂ) : ℂ :=
  (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) ^ (s - 1) * Gamma (1 - s)

theorem chi_trigonometric {s : ℂ} (hs : s.re < 1) :
    chiStandard s = 2 * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * Gamma (1 - s) *
      Complex.sin ((Real.pi : ℂ) * s / 2) := by
  rw [AFEFunctionalIdentities.chi_eq_gammaR_ratio]
  have hn : ∀ n : ℕ, 1 - s ≠ -(2 * (n : ℂ) + 1) := by
    intro n he
    have hh := congrArg Complex.re he
    norm_num at hh
    have hnp : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hh := Complex.Gammaℝ_div_Gammaℝ_one_sub hn
  rw [show (1 : ℂ) - (1 - s) = s by ring, Complex.Gammaℂ_def,
    show -(1 - s) = s - 1 by ring,
    show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
    Complex.cos_pi_div_two_sub] at hh
  convert hh using 1 <;> push_cast <;> ring

theorem negative_imaginary_power {ω : ℝ} (hω : 0 < ω) (z : ℂ) :
    (-Complex.I * (ω : ℂ)) ^ z = (ω : ℂ) ^ z *
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 2 * z) := by
  have hω0 : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  rw [show -Complex.I * (ω : ℂ) = (ω : ℂ) * (-Complex.I) by ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hω0 (neg_ne_zero.mpr Complex.I_ne_zero)),
    Complex.log_ofReal_mul hω (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
    add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero hω0, Complex.ofReal_log hω.le]
  congr 2
  ring

theorem exponential_phase (s : ℂ) :
    Complex.exp (-Complex.I * (Real.pi : ℂ) / 2 * (s - 1)) *
      (1 - Complex.exp (Complex.I * (Real.pi : ℂ) * s)) =
        2 * Complex.sin ((Real.pi : ℂ) * s / 2) := by
  have he : -Complex.I * (Real.pi : ℂ) / 2 * (s - 1) =
      (Real.pi : ℂ) / 2 * Complex.I + (-(Real.pi * s / 2)) * Complex.I := by ring
  rw [he, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.two_sin]
  have hh : Complex.exp (-(Real.pi * s / 2) * Complex.I) *
      Complex.exp (Complex.I * Real.pi * s) = Complex.exp (Real.pi * s / 2 * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp (-(Real.pi * s / 2) * Complex.I) -
      Complex.exp (Real.pi * s / 2 * Complex.I)) * Complex.I := by
        rw [mul_sub, mul_one, mul_assoc, hh]
        ring
    _ = _ := rfl

theorem chi_eq {s : ℂ} (hs : s.re < 1) :
    chiStandard s = coefficient s * (1 - Complex.exp (Complex.I * (Real.pi : ℂ) * s)) := by
  rw [chi_trigonometric hs, coefficient, negative_imaginary_power (by positivity)]
  calc
    _ = ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * Gamma (1 - s) *
        (2 * Complex.sin (Real.pi * s / 2)) := by ring
    _ = _ := by rw [← exponential_phase]; ring

theorem critical_exponential (t : ℝ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * criticalPoint t) =
      Complex.I * (Real.exp (-Real.pi * t) : ℂ) := by
  have he : Complex.I * (Real.pi : ℂ) * criticalPoint t =
      (Real.pi : ℂ) / 2 * Complex.I + ((-Real.pi * t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [criticalPoint] <;> ring
  rw [he, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]

theorem coefficient_norm (t : ℝ) : ‖coefficient (criticalPoint t)‖ ≤ 1 := by
  have hf : 1 ≤ ‖1 - Complex.exp (Complex.I * (Real.pi : ℂ) * criticalPoint t)‖ := by
    rw [critical_exponential]
    have hh := Complex.abs_re_le_norm (1 - Complex.I * (Real.exp (-Real.pi * t) : ℂ))
    simpa only [sub_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, abs_one] using hh
  have hh : ‖coefficient (criticalPoint t)‖ *
      ‖1 - Complex.exp (Complex.I * (Real.pi : ℂ) * criticalPoint t)‖ = 1 := by
    rw [← norm_mul, ← chi_eq (by norm_num [criticalPoint]), AFEBoundedHeight.chi_norm]
  nlinarith [norm_nonneg (coefficient (criticalPoint t))]

theorem coefficient_error (t : ℝ) :
    ‖coefficient (criticalPoint t) - chiStandard (criticalPoint t)‖ ≤ Real.exp (-Real.pi * t) := by
  have he : coefficient (criticalPoint t) - chiStandard (criticalPoint t) =
      coefficient (criticalPoint t) * Complex.exp (Complex.I * (Real.pi : ℂ) * criticalPoint t) := by
    rw [chi_eq (by norm_num [criticalPoint])]
    ring
  rw [he, norm_mul, critical_exponential, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) (coefficient_norm t)

theorem scaled_coefficient (s : ℂ) {v : ℝ} (hv : 0 < v) :
    (-Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)) ^ (s - 1) * Gamma (1 - s) =
      coefficient s * (v : ℂ) ^ (s - 1) := by
  rw [negative_imaginary_power (by positivity), coefficient,
    negative_imaginary_power (by positivity)]
  have hp := Complex.mul_cpow_ofReal_nonneg (a := 2 * Real.pi) (b := v) (by positivity) hv.le (s - 1)
  rw [Complex.ofReal_mul, hp]
  ring

end HardyNearZeros.AFEGammaCoefficient
end
end

/-! ## HardyNearZeros.AFECompletedBlock -/
section



/-! Exact completion of the finite positive-frequency block. The remaining
lower-integral sum is explicit; no bound for it is assumed. -/
noncomputable section
namespace HardyNearZeros.AFECompletedBlock
open Complex Set MeasureTheory AFEOscillatoryTails AFEGammaCoefficient

def lowerBlock (t : ℝ) (N : ℕ) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, ∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u

theorem critical_power (n : ℕ) (t : ℝ) :
    (n : ℂ) ^ (criticalPoint t - 1) = 1 / (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
  rw [show criticalPoint t - 1 = -((1 / 2 : ℂ) - (t : ℂ) * Complex.I) by unfold criticalPoint; ring]
  simp only [Complex.cpow_neg, one_div]

theorem dual_sum (K : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (criticalPoint t - 1)) = secondDirichletPiece K t := by
  simp only [critical_power, secondDirichletPiece, positiveIntegersUpTo, Nat.floor_natCast]

theorem single_completion (t : ℝ) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    tail (criticalPoint t) (2 * Real.pi * n) N =
      coefficient (criticalPoint t) * (n : ℂ) ^ (criticalPoint t - 1) -
        ∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := AFEGammaCompletion.completion (s := criticalPoint t)
    (by norm_num [criticalPoint]) (by norm_num [criticalPoint]) hN0
    (show 2 * Real.pi * (n : ℝ) ≠ 0 by positivity)
  rw [scaled_coefficient (criticalPoint t) hn0] at hh
  linear_combination hh

theorem block_identity (t Y : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    AFEFrequencyExtraction.positiveBlock t N Y =
      coefficient (criticalPoint t) * secondDirichletPiece (⌈Y⌉₊ : ℝ) t - lowerBlock t N Y := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, (coefficient (criticalPoint t) * (n : ℂ) ^ (criticalPoint t - 1) -
        ∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact single_completion t hN (Finset.mem_Icc.mp hn).1
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, dual_sum]; rfl

theorem norm_dual_piece (K : ℕ) (t : ℝ) : ‖secondDirichletPiece K t‖ ≤ (K : ℝ) := by
  exact AFEBoundedHeight.piece_bound ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
    (by norm_num) (Nat.cast_nonneg K)

theorem coefficient_block_error (K : ℕ) (t : ℝ) :
    ‖(coefficient (criticalPoint t) - chiStandard (criticalPoint t)) * secondDirichletPiece K t‖ ≤
      (K : ℝ) * Real.exp (-Real.pi * t) := by
  rw [norm_mul]
  have hh := mul_le_mul (coefficient_error t) (norm_dual_piece K t)
    (norm_nonneg _) (Real.exp_nonneg _)
  exact hh.trans_eq (mul_comm _ _)

end HardyNearZeros.AFECompletedBlock
end
end

/-! ## HardyNearZeros.AFELowerIntegral -/
section



/-! Restore the singular lower endpoint in the nonstationary estimate.
The kernel is absolutely integrable at zero in the open critical strip. -/
noncomputable section
namespace HardyNearZeros.AFELowerIntegral
open Complex Set Filter MeasureTheory Topology AFEOscillatoryTails
open HardySupport.AFEOscillatoryPhases HardySupport.OscillatoryIntegral

theorem kernel_interval_integrable {s : ℂ} (hs : s.re < 1) (ω a b : ℝ) :
    IntervalIntegrable (kernel s ω) volume a b := by
  have hp := intervalIntegral.intervalIntegrable_cpow' (a := a) (b := b)
    (r := -s) (by simpa using neg_lt_neg hs)
  have hm : Continuous (modulation ω) := by unfold modulation wave; fun_prop
  exact hp.mul_continuousOn hm.continuousOn

theorem lower_bound {a t ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω) (hgap : ω * a < t) :
    ‖∫ u in Ioc (0 : ℝ) a, kernel (criticalPoint t) ω u‖ ≤
      2 * a ^ (1 / 2 : ℝ) / (t - ω * a) := by
  let x : ℕ → ℝ := fun n => a / ((n : ℝ) + 1)
  have hx0 (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hxa (n : ℕ) : x n ≤ a := by
    dsimp [x]
    exact div_le_self ha.le (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hxl : Tendsto x atTop (𝓝 (0 : ℝ)) := by
    simpa only [x, mul_zero, div_eq_mul_inv, one_div, one_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a
  have hc : Continuous (fun y : ℝ => ∫ u in y..a, kernel (criticalPoint t) ω u) := by
    have hh := (intervalIntegral.continuous_primitive
      (kernel_interval_integrable (s := criticalPoint t) (by norm_num [criticalPoint]) ω) a).neg
    have he : (fun y : ℝ => ∫ u in y..a, kernel (criticalPoint t) ω u) =
        (fun y => -(∫ u in a..y, kernel (criticalPoint t) ω u)) :=
      funext (fun y => intervalIntegral.integral_symm a y)
    rw [he]
    exact hh
  have ht := (hc.continuousAt.tendsto.comp hxl).norm
  rw [intervalIntegral.integral_of_le ha.le] at ht
  apply le_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro n
  have he : (∫ u in x n..a, kernel (criticalPoint t) ω u) =
      ∫ u in x n..a, (amplitude (1 / 2) u : ℂ) * wave (phase t ω) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 : 0 < u := (hx0 n).trans_le
      (by simpa only [min_eq_left (hxa n)] using hu.1)
    have hh := kernel_phase (1 / 2) t ω hu0
    simpa only [criticalPoint, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hh
  dsimp only [Function.comp_apply]
  rw [he]
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    lower_frequency (hx0 n) (hxa n) hω (by norm_num : (1 / 2 : ℝ) ≤ 1) hgap

theorem integer_bound {t Y : ℝ} {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hprod : 2 * Real.pi * N * Y = t) (hnY : (n : ℝ) < Y) :
    ‖∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u‖ ≤
      (N : ℝ) ^ (-1 / 2 : ℝ) / (Y - n) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < Y - n := sub_pos.mpr hnY
  have he : t - (2 * Real.pi * n) * N = 2 * Real.pi * N * (Y - n) := by rw [← hprod]; ring
  have hgap : (2 * Real.pi * n) * N < t := by
    have hh : 0 < 2 * Real.pi * (N : ℝ) * (Y - n) := by positivity
    linarith
  apply (lower_bound hN0 (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ)) hgap).trans
  rw [he]
  have hp : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    calc
      _ = (N : ℝ) ^ ((1 : ℝ) + (-1 / 2)) := by norm_num
      _ = _ := by rw [Real.rpow_add hN0, Real.rpow_one]
  rw [hp]
  have heq : 2 * (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) /
      (2 * Real.pi * N * (Y - n)) = (1 / Real.pi) * ((N : ℝ) ^ (-1 / 2 : ℝ) / (Y - n)) := by
    field_simp [hN0.ne', Real.pi_ne_zero, hd.ne']
  rw [show 2 * ((N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ)) =
    2 * (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) by ring, heq]
  exact mul_le_of_le_one_left (div_nonneg (Real.rpow_nonneg hN0.le _) hd.le)
    ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))

end HardyNearZeros.AFELowerIntegral
end
end

/-! ## HardyNearZeros.AFESaddleTail -/
section




/-! A uniform square-root bound across the AFE saddle, including endpoints. -/
noncomputable section
namespace HardyNearZeros.AFESaddleTail
open Complex Set Filter MeasureTheory Topology AFEOscillatoryTails
open HardySupport.AFEOscillatoryPhases HardySupport.OscillatoryIntegral

theorem prefix_bound {a t ω x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : x ∈ Icc a (4 * a)) :
    ‖∫ u in a..x, wave (phase t ω) u‖ ≤ 40 * a / Real.sqrt t := by
  have hu : ∀ u ∈ Icc a x, 0 < u := fun u hu => ha.trans_le hu.1
  have hr : 0 < t / (4 * a) ^ 2 := by positivity
  have hh := second_derivative_test_unweighted hx.1 hr (phase t ω) (phaseD1 t ω) (phaseD2 t)
    (fun u hu' => phase_derivative t ω (hu u hu'))
    (fun u hu' => phaseD1_derivative t ω (hu u hu'))
    (continuousOn_const.div (continuousOn_id.pow 2) (fun u hu' => pow_ne_zero 2 (hu u hu').ne'))
    (Or.inl (fun u hu' => by
      exact div_le_div_of_nonneg_left ht.le (sq_pos_of_pos (hu u hu'))
        (pow_le_pow_left₀ (hu u hu').le (hu'.2.trans hx.2) 2)))
  have he : 10 / Real.sqrt (t / (4 * a) ^ 2) = 40 * a / Real.sqrt t := by
    rw [Real.sqrt_div ht.le, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity : 0 < 4 * a)]
    field_simp [ha.ne', (Real.sqrt_pos.2 ht).ne'] <;> ring
  exact hh.2.trans_eq he

theorem middle_bound {a t ω : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ‖∫ u in a..(4 * a), kernel (criticalPoint t) ω u‖ ≤
      840 * a ^ (1 / 2 : ℝ) / Real.sqrt t := by
  let M : ℝ := a ^ (-1 / 2 : ℝ)
  let H : ℝ := 40 * a / Real.sqrt t
  have hu : ∀ u ∈ Icc a (4 * a), 0 < u := fun u hu => ha.trans_le hu.1
  have hM : 0 ≤ M := Real.rpow_nonneg ha.le _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hamp : ∀ u ∈ Icc a (4 * a), |amplitude (1 / 2) u| ≤ M := by
    intro u hu'
    rw [amplitude, abs_of_nonneg (Real.rpow_nonneg (hu u hu').le _)]
    simpa only [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring] using
      (Real.rpow_le_rpow_of_nonpos ha hu'.1 (by norm_num : (-1 / 2 : ℝ) ≤ 0))
  have hamp' : ∀ u ∈ Icc a (4 * a), |amplitudeD1 (1 / 2) u| ≤ M / a := by
    intro u hu'
    have he : |amplitudeD1 (1 / 2) u| = (1 / 2 : ℝ) * (u ^ (-1 / 2 : ℝ) / u) := by
      unfold amplitudeD1
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (Real.rpow_nonneg (hu u hu').le _),
        Real.rpow_sub (hu u hu'), Real.rpow_one]
      norm_num
    rw [he]
    have hp : u ^ (-1 / 2 : ℝ) ≤ M := Real.rpow_le_rpow_of_nonpos ha hu'.1 (by norm_num)
    have hh : u ^ (-1 / 2 : ℝ) / u ≤ M / a :=
      div_le_div₀ hM hp ha hu'.1
    have hn : 0 ≤ u ^ (-1 / 2 : ℝ) / u :=
      div_nonneg (Real.rpow_nonneg (hu u hu').le _) (hu u hu').le
    linarith
  have hf : ContinuousOn (wave (phase t ω)) (Icc a (4 * a)) := by
    apply continuousOn_wave
    intro u hu'
    exact (phase_derivative t ω (hu u hu')).continuousAt.continuousWithinAt
  have hc : ContinuousOn (amplitudeD1 (1 / 2)) (Icc a (4 * a)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun u hu' => Or.inl (hu u hu').ne'))
  have hh := HardySupport.WeightedPrimitiveBound.weighted_integral_bound ha (by linarith)
    (by linarith : 4 * a ≤ 20 * a) hM hM hH (wave (phase t ω))
    (amplitude (1 / 2)) (amplitudeD1 (1 / 2)) hf
    (fun u hu' => amplitude_derivative (1 / 2) (hu u hu')) hc hamp hamp'
    (fun x hx => prefix_bound ha ht hx)
  have he : (∫ u in a..(4 * a), kernel (criticalPoint t) ω u) =
      ∫ u in a..(4 * a), (amplitude (1 / 2) u : ℂ) * wave (phase t ω) u := by
    apply intervalIntegral.integral_congr
    intro u hu'
    have hu0 : 0 < u := ha.trans_le (by simpa only [min_eq_left (by linarith : a ≤ 4 * a)] using hu'.1)
    have hp := kernel_phase (1 / 2) t ω hu0
    simpa only [criticalPoint, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hp
  rw [he]
  have hp : a * M = a ^ (1 / 2 : ℝ) := by
    dsimp only [M]
    calc
      _ = a ^ (1 : ℝ) * a ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ha]; norm_num
  apply hh.trans_eq
  dsimp only [H]
  calc
    _ = 840 * (a * M) / Real.sqrt t := by ring
    _ = _ := by rw [hp]

theorem tail_bound {a t ω : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hω : t / (2 * a) ≤ ω) :
    ‖tail (criticalPoint t) ω a‖ ≤ 848 * a ^ (1 / 2 : ℝ) / Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hω0 : 0 < ω := (by positivity : 0 < t / (2 * a)).trans_le hω
  have ha4 : 0 < 4 * a := by positivity
  have hgap : t / (4 * a) < ω := by
    have hh : t / (4 * a) < t / (2 * a) := div_lt_div_of_pos_left ht0 (by positivity) (by linarith)
    exact hh.trans_le hω
  have hgap' : t / (4 * a) ≤ ω - t / (4 * a) := by
    have he : t / (2 * a) = 2 * (t / (4 * a)) := by ring
    linarith
  have hA := Real.rpow_nonneg ha.le (-1 / 2 : ℝ)
  have hp : a * a ^ (-1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) := by
    calc
      _ = a ^ (1 : ℝ) * a ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ha]; norm_num
  have hsqrt : Real.sqrt t ≤ t := by nlinarith [Real.sq_sqrt ht0.le, Real.sqrt_nonneg t]
  have htail := (tail_limit (s := criticalPoint t) (by norm_num [criticalPoint]) ha hω0.ne').norm
  apply le_of_tendsto htail
  filter_upwards [eventually_ge_atTop (4 * a)] with B hB
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (AFELowerIntegral.kernel_interval_integrable (s := criticalPoint t) (by norm_num [criticalPoint]) ω a (4 * a))
    (AFELowerIntegral.kernel_interval_integrable (s := criticalPoint t) (by norm_num [criticalPoint]) ω (4 * a) B)
  rw [← hi]
  have hfar : ‖∫ u in (4 * a)..B, kernel (criticalPoint t) ω u‖ ≤
      8 * a ^ (1 / 2 : ℝ) / Real.sqrt t := by
    have he : (∫ u in (4 * a)..B, kernel (criticalPoint t) ω u) =
        ∫ u in (4 * a)..B, (amplitude (1 / 2) u : ℂ) * wave (phase t ω) u := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu0 := ha4.trans_le (show 4 * a ≤ u by simpa only [min_eq_left hB] using hu.1)
      have hh := kernel_phase (1 / 2) t ω hu0
      simpa only [criticalPoint, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hh
    rw [he]
    have hh := positive_frequency ha4 hB ht0.le (by norm_num : (0 : ℝ) ≤ 1 / 2) hgap
    have hpow : (4 * a) ^ (-1 / 2 : ℝ) ≤ a ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    calc
      _ ≤ 2 * (4 * a) ^ (-1 / 2 : ℝ) / (ω - t / (4 * a)) := by
        simpa only [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring] using hh
      _ ≤ 2 * a ^ (-1 / 2 : ℝ) / (t / (4 * a)) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hgap'
      _ = 8 * a ^ (1 / 2 : ℝ) / t := by
        rw [← hp]
        field_simp [ha.ne', ht0.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 ht0) hsqrt
  have hh := (norm_add_le _ _).trans (add_le_add (middle_bound (ω := ω) ha ht0) hfar)
  exact hh.trans_eq (by ring)

end HardyNearZeros.AFESaddleTail
end
end

/-! ## HardyNearZeros.AFETransition -/
section


/-! Uniform control of the frequencies next to the dual cutoff. -/
noncomputable section
namespace HardyNearZeros.AFETransition
open Complex Set MeasureTheory AFEOscillatoryTails AFEGammaCoefficient

theorem root_budget {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    Real.sqrt (N : ℝ) / Real.sqrt t ≤ Y ^ (-1 / 2 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hY0 : 0 < Y := by linarith
  have ht0 : 0 < t := by rw [← hprod]; positivity
  have hNY : (N : ℝ) * Y ≤ t := by
    rw [← hprod]
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
      (mul_nonneg hN0.le hY0.le)
    nlinarith
  have hs : Real.sqrt (N : ℝ) * Real.sqrt Y ≤ Real.sqrt t := by
    rw [← Real.sqrt_mul hN0.le]
    exact Real.sqrt_le_sqrt hNY
  have he : Y ^ (-1 / 2 : ℝ) = 1 / Real.sqrt Y := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hY0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [he]
  exact (div_le_div_iff₀ (Real.sqrt_pos.2 ht0) (Real.sqrt_pos.2 hY0)).mpr (by simpa using hs)

theorem tail_bound {t Y : ℝ} {N n : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) (hnY : Y / 2 ≤ (n : ℝ)) :
    ‖tail (criticalPoint t) (2 * Real.pi * n) N‖ ≤ 848 * Y ^ (-1 / 2 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have ht1 : 1 ≤ t := hN1.trans (AFEBoundedHeight.cutoffs_le hN1 hY hprod).1
  have hω : t / (2 * (N : ℝ)) ≤ 2 * Real.pi * n := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
    calc
      t = (2 * Real.pi * N) * Y := hprod.symm
      _ ≤ (2 * Real.pi * N) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hh := AFESaddleTail.tail_bound hN0 ht1 hω
  have hb := mul_le_mul_of_nonneg_left (root_budget hN hY hprod) (by norm_num : (0 : ℝ) ≤ 848)
  rw [Real.sqrt_eq_rpow (N : ℝ)] at hb
  apply hh.trans
  convert hb using 1 <;> ring

theorem lower_bound {t Y : ℝ} {N n : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y) (hn : 1 ≤ n)
    (hprod : 2 * Real.pi * N * Y = t) (hnY : Y / 2 ≤ (n : ℝ)) :
    ‖∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u‖ ≤
      850 * Y ^ (-1 / 2 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hY0 : 0 < Y := by linarith
  have hsqrt : Real.sqrt Y ≤ 2 * Real.sqrt (n : ℝ) := by
    nlinarith [Real.sq_sqrt hY0.le, Real.sq_sqrt hn0.le,
      Real.sqrt_nonneg Y, Real.sqrt_nonneg (n : ℝ)]
  have hp : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * Y ^ (-1 / 2 : ℝ) := by
    have he (v : ℝ) (hv : 0 ≤ v) : v ^ (-1 / 2 : ℝ) = 1 / Real.sqrt v := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hv, ← Real.sqrt_eq_rpow, one_div]
    rw [he _ hn0.le, he _ hY0.le, ← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (Real.sqrt_pos.2 hn0) (Real.sqrt_pos.2 hY0)).mpr (by simpa using hsqrt)
  have hterm : ‖coefficient (criticalPoint t) * (n : ℂ) ^ (criticalPoint t - 1)‖ ≤
      2 * Y ^ (-1 / 2 : ℝ) := by
    rw [norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (criticalPoint t - 1).re = (-1 / 2 : ℝ) := by norm_num [criticalPoint]
    rw [hre]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _) (coefficient_norm t)).trans hp
  have he : (∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u) =
      coefficient (criticalPoint t) * (n : ℂ) ^ (criticalPoint t - 1) -
        tail (criticalPoint t) (2 * Real.pi * n) N := by
    linear_combination AFECompletedBlock.single_completion t hN hn
  rw [he]
  have hh := (norm_sub_le _ _).trans (add_le_add hterm (tail_bound hN hY hprod hnY))
  exact hh.trans_eq (by ring)

end HardyNearZeros.AFETransition
end
end

/-! ## HardyNearZeros.AFELowerSum -/
section


/-! Sum the lower-integral errors: a harmonic bulk and at most two saddle
frequencies. All constants are absolute and all cutoffs are retained. -/
noncomputable section
namespace HardyNearZeros.AFELowerSum
open Complex Set MeasureTheory AFEOscillatoryTails AFECompletedBlock

theorem reflected_reciprocals {K : ℕ} (hK : 1 ≤ K) :
    (∑ n ∈ Finset.Icc 1 (K - 1), 1 / ((K : ℝ) - n)) = (harmonic (K - 1) : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_bij (fun n _ => K - n)
  · intro n hn
    have hh := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj he
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    omega
  · intro m hm
    have hh := Finset.mem_Icc.mp hm
    refine ⟨K - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro n hn
    have hnK : n ≤ K := by have hh := Finset.mem_Icc.mp hn; omega
    rw [Nat.cast_sub hnK, one_div]

theorem bulk_weight_bound {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ n ∈ Finset.Icc 1 (⌊Y⌋₊ - 1), 1 / (Y - n)) ≤ (harmonic ⌈Y⌉₊ : ℝ) := by
  have hK : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
  have hceil := Nat.floor_le_ceil Y
  have hfloor : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (⌊Y⌋₊ - 1), 1 / ((⌊Y⌋₊ : ℝ) - n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnK : n < ⌊Y⌋₊ := by have hh := Finset.mem_Icc.mp hn; omega
      have hnKr : (n : ℝ) < ⌊Y⌋₊ := by exact_mod_cast hnK
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = (harmonic (⌊Y⌋₊ - 1) : ℝ) := reflected_reciprocals hK
    _ ≤ _ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        have hh := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨hh.1, hh.2.trans (by omega)⟩
      · intro n _ _
        exact inv_nonneg.mpr (Nat.cast_nonneg n)

theorem bulk_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    (∑ n ∈ Finset.Icc 1 (⌊Y⌋₊ - 1),
      ‖∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u‖) ≤
        2 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t := by
  have hA : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (⌊Y⌋₊ - 1), (N : ℝ) ^ (-1 / 2 : ℝ) / (Y - n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := Finset.mem_Icc.mp hn
      have hnK : (n : ℝ) < ⌊Y⌋₊ := by exact_mod_cast (show n < ⌊Y⌋₊ by omega)
      exact AFELowerIntegral.integer_bound hN hh.1 hprod
        (hnK.trans_le (Nat.floor_le (by linarith : 0 ≤ Y)))
    _ = (N : ℝ) ^ (-1 / 2 : ℝ) *
        ∑ n ∈ Finset.Icc 1 (⌊Y⌋₊ - 1), 1 / (Y - n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * (harmonic ⌈Y⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left (bulk_weight_bound hY) hA
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (AFERemoteSeries.harmonic_ceil_bound hN hY hprod) hA
      convert hh using 1 <;> ring

theorem near_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    (∑ n ∈ Finset.Icc ⌊Y⌋₊ ⌈Y⌉₊,
      ‖∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u‖) ≤
        1700 * Y ^ (-1 / 2 : ℝ) := by
  have hK : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
  have hKr : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hK
  have hhalf : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Y]
  have hcard : (Finset.Icc ⌊Y⌋₊ ⌈Y⌉₊).card ≤ 2 := by
    rw [Nat.card_Icc]
    have hh := Nat.ceil_le_floor_add_one Y
    omega
  calc
    _ ≤ ∑ _n ∈ Finset.Icc ⌊Y⌋₊ ⌈Y⌉₊, 850 * Y ^ (-1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := Finset.mem_Icc.mp hn
      have hnr : (⌊Y⌋₊ : ℝ) ≤ n := by exact_mod_cast hh.1
      exact AFETransition.lower_bound hN hY (hK.trans hh.1) hprod (hhalf.trans hnr)
    _ = ((Finset.Icc ⌊Y⌋₊ ⌈Y⌉₊).card : ℝ) * (850 * Y ^ (-1 / 2 : ℝ)) := by simp
    _ ≤ 2 * (850 * Y ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

theorem norm_sum_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊,
      ‖∫ u in Ioc (0 : ℝ) N, kernel (criticalPoint t) (2 * Real.pi * n) u‖) ≤
        2 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t + 1700 * Y ^ (-1 / 2 : ℝ) := by
  have hK : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
  have hKM := Nat.floor_le_ceil Y
  have he : Finset.Icc 1 ⌈Y⌉₊ = Finset.Icc 1 (⌊Y⌋₊ - 1) ∪ Finset.Icc ⌊Y⌋₊ ⌈Y⌉₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Icc 1 (⌊Y⌋₊ - 1)) (Finset.Icc ⌊Y⌋₊ ⌈Y⌉₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have hn' := Finset.mem_Icc.mp hn
    have hm' := Finset.mem_Icc.mp hm
    omega
  rw [he, Finset.sum_union hd]
  exact add_le_add (bulk_bound hN hY hprod) (near_bound hN hY hprod)

theorem sum_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖lowerBlock t N Y‖ ≤ 2 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t + 1700 * Y ^ (-1 / 2 : ℝ) :=
  (norm_sum_le _ _).trans (norm_sum_bound hN hY hprod)

end HardyNearZeros.AFELowerSum
end
end

/-! ## HardyNearZeros.AFECompletionErrors -/
section


/-! Restore the original dual cutoff and the standard chi coefficient. -/
noncomputable section
namespace HardyNearZeros.AFECompletionErrors
open Complex AFEGammaCoefficient AFECompletedBlock

theorem ceil_le_height {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) : (⌈Y⌉₊ : ℝ) ≤ t := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)]
  have hf : 2 ≤ 2 * Real.pi * (N : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [Real.pi_gt_three]
  exact hk.trans (by nlinarith [mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ Y)])

theorem gamma_error_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖(coefficient (criticalPoint t) - chiStandard (criticalPoint t)) *
      secondDirichletPiece (⌈Y⌉₊ : ℝ) t‖ ≤ Y ^ (-1 / 2 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hY0 : 0 < Y := by linarith
  have hYt : Y ≤ t := (AFEBoundedHeight.cutoffs_le hN1 hY hprod).2
  have ht0 : 0 < t := hY0.trans_le hYt
  have hk := ceil_le_height hN hY hprod
  have hexp : 2 * t ^ 2 ≤ Real.exp (Real.pi * t) := by
    have hlo : (3 / 2 : ℝ) * t ≤ Real.exp (Real.pi * t / 2) := by
      have hh := Real.add_one_le_exp (Real.pi * t / 2)
      have hp := mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) ht0.le
      linarith
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (3 / 2 : ℝ) * t)
      (Real.exp_nonneg _)).mpr hlo
    have he : Real.exp (Real.pi * t / 2) ^ 2 = Real.exp (Real.pi * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he] at hsq
    nlinarith
  have hsqrt : Real.sqrt Y ≤ t := by
    have hh : Real.sqrt Y ≤ Y := by nlinarith [Real.sq_sqrt hY0.le, Real.sqrt_nonneg Y]
    exact hh.trans hYt
  calc
    _ ≤ (⌈Y⌉₊ : ℝ) * Real.exp (-Real.pi * t) := coefficient_block_error _ t
    _ = (⌈Y⌉₊ : ℝ) / Real.exp (Real.pi * t) := by rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    _ ≤ t / (2 * t ^ 2) := div_le_div₀ ht0.le hk (by positivity) hexp
    _ ≤ 1 / t := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * t ^ 2) ht0).mpr
      nlinarith [sq_nonneg t]
    _ ≤ 1 / Real.sqrt Y := one_div_le_one_div_of_le (Real.sqrt_pos.2 hY0) hsqrt
    _ = _ := by rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hY0.le, ← Real.sqrt_eq_rpow, one_div]

theorem dual_cutoff_error {Y : ℝ} (hY : 1 ≤ Y) (t : ℝ) :
    ‖secondDirichletPiece (⌈Y⌉₊ : ℝ) t - secondDirichletPiece Y t‖ ≤ Y ^ (-1 / 2 : ℝ) := by
  have hfloor : secondDirichletPiece Y t = secondDirichletPiece (⌊Y⌋₊ : ℝ) t := by
    simp only [secondDirichletPiece, positiveIntegersUpTo, Nat.floor_natCast]
  rw [hfloor]
  by_cases he : ⌈Y⌉₊ = ⌊Y⌋₊
  · rw [he, sub_self, norm_zero]
    exact Real.rpow_nonneg (by linarith) _
  · have hsucc : ⌈Y⌉₊ = ⌊Y⌋₊ + 1 := by
      have h1 := Nat.floor_le_ceil Y
      have h2 := Nat.ceil_le_floor_add_one Y
      omega
    rw [hsucc]
    unfold secondDirichletPiece positiveIntegersUpTo
    simp only [Nat.floor_natCast]
    rw [Finset.sum_Icc_succ_top (by omega), add_sub_cancel_left,
      ← critical_power (⌊Y⌋₊ + 1) t]
    have hn0 : (0 : ℝ) < ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by positivity
    rw [show ((⌊Y⌋₊ + 1 : ℕ) : ℂ) = ((((⌊Y⌋₊ + 1 : ℕ) : ℝ)) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (criticalPoint t - 1).re = (-1 / 2 : ℝ) := by norm_num [criticalPoint]
    rw [hre]
    apply Real.rpow_le_rpow_of_nonpos (by linarith : 0 < Y) _ (by norm_num)
    rw [← hsucc]
    exact Nat.le_ceil Y

theorem positive_error {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖AFEFrequencyExtraction.positiveBlock t N Y - chiStandard (criticalPoint t) * secondDirichletPiece Y t‖ ≤
      2 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t + 1702 * Y ^ (-1 / 2 : ℝ) := by
  have he : AFEFrequencyExtraction.positiveBlock t N Y -
      chiStandard (criticalPoint t) * secondDirichletPiece Y t =
      (coefficient (criticalPoint t) - chiStandard (criticalPoint t)) * secondDirichletPiece (⌈Y⌉₊ : ℝ) t +
        chiStandard (criticalPoint t) * (secondDirichletPiece (⌈Y⌉₊ : ℝ) t - secondDirichletPiece Y t) -
          lowerBlock t N Y := by
    rw [block_identity t Y hN]
    ring
  rw [he]
  have hchi : ‖chiStandard (criticalPoint t) *
      (secondDirichletPiece (⌈Y⌉₊ : ℝ) t - secondDirichletPiece Y t)‖ ≤ Y ^ (-1 / 2 : ℝ) := by
    rw [norm_mul, AFEBoundedHeight.chi_norm, one_mul]
    exact dual_cutoff_error hY t
  have hh := (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (gamma_error_bound hN hY hprod) hchi))
    (AFELowerSum.sum_bound hN hY hprod))
  exact hh.trans_eq (by ring)

end HardyNearZeros.AFECompletionErrors
end
end
