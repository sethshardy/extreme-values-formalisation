import HardyNearZeros.ClassicalInputs
import HardyNearZeros.Taylor
import HardyNearZeros.LandauSampleRectangle
import HardyNearZeros.MovingCutoffs

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.WeightedAFE -/
section




/-! Applying C08 to the actual weighted numerator, before adjusting moving
cutoffs. All error terms retain their explicit pointwise weights. -/
noncomputable section
namespace HardyNearZeros.WeightedAFE
open ComplexConjugate

theorem chi_norm_critical (t : ℝ) : ‖chiStandard (criticalPoint t)‖ = 1 := by
  have hn : Complex.Gamma (criticalPoint t / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num [criticalPoint, Complex.mul_re])
  have he : (1 - criticalPoint t) / 2 = conj (criticalPoint t / 2) := by
    rw [map_div₀, Complex.conj_ofNat]
    congr 1
    apply Complex.ext <;> norm_num [criticalPoint, Complex.mul_re, Complex.mul_im]
  have hp : ‖(Real.pi : ℂ) ^ (criticalPoint t - 1 / 2)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    norm_num [criticalPoint, Complex.mul_re]
  unfold chiStandard
  rw [norm_div, norm_mul, hp, he, Complex.Gamma_conj, Complex.norm_conj, one_mul,
    div_self (norm_ne_zero_iff.2 hn)]

theorem split_cutoffs {t c : ℝ} (ht : 2 * Real.pi ≤ t) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    1 ≤ (t / (2 * Real.pi)) ^ c ∧ 1 ≤ (t / (2 * Real.pi)) ^ (1 - c) ∧
      2 * Real.pi * (t / (2 * Real.pi)) ^ c * (t / (2 * Real.pi)) ^ (1 - c) = t := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hb : 1 ≤ t / (2 * Real.pi) := (le_div_iff₀ hp).2 (by simpa using ht)
  refine ⟨Real.one_le_rpow hb hc, Real.one_le_rpow hb (by linarith), ?_⟩
  have he : (t / (2 * Real.pi)) ^ c * (t / (2 * Real.pi)) ^ (1 - c) = t / (2 * Real.pi) := by
    rw [← Real.rpow_add (by linarith : 0 < t / (2 * Real.pi)),
      show c + (1 - c) = (1 : ℝ) by ring, Real.rpow_one]
  calc
    _ = (2 * Real.pi) * ((t / (2 * Real.pi)) ^ c * (t / (2 * Real.pi)) ^ (1 - c)) := by ring
    _ = t := by rw [he, mul_div_cancel₀ _ hp.ne']

def firstShifted {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) : ℂ :=
  ∑ j, (Z.weight N δ j : ℂ) *
    firstDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ c) (Z.ordinate j + δ)

def secondShifted {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) : ℂ :=
  ∑ j, (Z.weight N δ j : ℂ) * (chiStandard (criticalPoint (Z.ordinate j + δ)) *
    secondDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c)) (Z.ordinate j + δ))

def errorBudget {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) : ℝ :=
  ∑ j, Z.weight N δ j *
    (((((Z.ordinate j + δ) / (2 * Real.pi)) ^ c) ^ (-1 / 2 : ℝ)) * Real.log |Z.ordinate j + δ| +
      ((((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c)) ^ (-1 / 2 : ℝ)))

theorem weighted_decomposition : ∃ C : ℝ, 0 < C ∧ ∀ T N c δ : ℝ,
    0 ≤ c → c ≤ 1 → ∀ Z : ZeroSample T,
      (∀ j, 2 * Real.pi ≤ Z.ordinate j + δ) →
        ‖Z.numerator N δ - firstShifted Z N c δ - secondShifted Z N c δ‖ ≤
          C * errorBudget Z N c δ := by
  obtain ⟨C, hC, hAFE⟩ := ClassicalInputs.approximate_functional_equation
  refine ⟨C, hC, ?_⟩
  intro T N c δ hc hc1 Z ht
  have he : Z.numerator N δ - firstShifted Z N c δ - secondShifted Z N c δ =
      ∑ j, (Z.weight N δ j : ℂ) *
        (shiftedZeta (Z.ordinate j) δ -
          firstDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ c) (Z.ordinate j + δ) -
          chiStandard (criticalPoint (Z.ordinate j + δ)) *
            secondDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c)) (Z.ordinate j + δ)) := by
    simp only [ZeroSample.numerator, firstShifted, secondShifted, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j, ‖(Z.weight N δ j : ℂ) *
        (shiftedZeta (Z.ordinate j) δ -
          firstDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ c) (Z.ordinate j + δ) -
          chiStandard (criticalPoint (Z.ordinate j + δ)) *
            secondDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c)) (Z.ordinate j + δ))‖ := norm_sum_le _ _
    _ ≤ C * errorBudget Z N c δ := by
      rw [errorBudget, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hx, hy, hxy⟩ := split_cutoffs (ht j) hc hc1
      have hpoint := hAFE (Z.ordinate j + δ)
        (((Z.ordinate j + δ) / (2 * Real.pi)) ^ c)
        (((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c))
        (by have hp := Real.pi_gt_three; linarith [ht j]) hx hy hxy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Z.weight_nonneg N δ j)]
      have hh := mul_le_mul_of_nonneg_left hpoint (Z.weight_nonneg N δ j)
      change Z.weight N δ j * ‖_‖ ≤ _
      convert hh using 1 <;> ring

theorem shifted_height_bounds {T δ : ℝ} (hT : 10 ≤ T)
    (hδ : |δ| ≤ 1 / Real.log T) (Z : ZeroSample T) (j : Fin Z.size) :
    T - 1 ≤ Z.ordinate j + δ ∧ Z.ordinate j + δ ≤ 3 * T ∧
      2 * Real.pi ≤ Z.ordinate j + δ := by
  have hl := LandauEndpointCorrection.log_height_ge_one (by linarith : 4 ≤ T)
  have hs : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith : 0 < Real.log T)).2 hl)
  obtain ⟨hlo, hhi⟩ := abs_le.1 hs
  have hpi := Real.pi_lt_four
  exact ⟨by linarith [Z.lower j], by linarith [Z.upper j], by linarith [Z.lower j]⟩

/-- The AFE error is controlled by the actual denominator, uniformly in the
real resonator cutoff N and the shift. Moving-cutoff adjustment is separate. -/
theorem error_budget_le_denominator {T c δ : ℝ} (hT : 10 ≤ T)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hδ : |δ| ≤ 1 / Real.log T)
    (Z : ZeroSample T) (N : ℝ) :
    errorBudget Z N c δ ≤
      (((T - 1) / (2 * Real.pi)) ^ (-c / 2) * Real.log (3 * T) +
        ((T - 1) / (2 * Real.pi)) ^ (-(1 - c) / 2)) * Z.denominator N δ := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hR : 0 < (T - 1) / (2 * Real.pi) := div_pos (by linarith) hp
  rw [errorBudget, ZeroSample.denominator, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hlo, hhi, ht⟩ := shifted_height_bounds hT hδ Z j
  have htpos : 0 < Z.ordinate j + δ := by have hh := Real.pi_pos; linarith
  have hb : (T - 1) / (2 * Real.pi) ≤ (Z.ordinate j + δ) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hlo hp.le
  have hq : 0 ≤ (Z.ordinate j + δ) / (2 * Real.pi) := div_nonneg htpos.le hp.le
  have hx : ((((Z.ordinate j + δ) / (2 * Real.pi)) ^ c) ^ (-1 / 2 : ℝ)) ≤
      ((T - 1) / (2 * Real.pi)) ^ (-c / 2) := by
    rw [← Real.rpow_mul hq, show c * (-1 / 2) = -c / 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hR hb (by linarith)
  have hy : ((((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c)) ^ (-1 / 2 : ℝ)) ≤
      ((T - 1) / (2 * Real.pi)) ^ (-(1 - c) / 2) := by
    rw [← Real.rpow_mul hq, show (1 - c) * (-1 / 2) = -(1 - c) / 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hR hb (by linarith)
  have hlog : Real.log |Z.ordinate j + δ| ≤ Real.log (3 * T) := by
    rw [abs_of_pos htpos]
    exact Real.log_le_log htpos hhi
  have hlog0 : 0 ≤ Real.log |Z.ordinate j + δ| := by
    rw [abs_of_pos htpos]
    apply Real.log_nonneg
    have hh := Real.pi_gt_three
    linarith
  have hfirst := mul_le_mul hx hlog hlog0 (Real.rpow_nonneg hR.le _)
  have hpoint := add_le_add hfirst hy
  have hh := mul_le_mul_of_nonneg_left hpoint (Z.weight_nonneg N δ j)
  convert hh using 1 <;> ring

theorem uniform_weighted_decomposition : ∃ C : ℝ, 0 < C ∧ ∀ T N c δ : ℝ,
    10 ≤ T → 0 ≤ c → c ≤ 1 → |δ| ≤ 1 / Real.log T → ∀ Z : ZeroSample T,
      ‖Z.numerator N δ - firstShifted Z N c δ - secondShifted Z N c δ‖ ≤
        C * (((T - 1) / (2 * Real.pi)) ^ (-c / 2) * Real.log (3 * T) +
          ((T - 1) / (2 * Real.pi)) ^ (-(1 - c) / 2)) * Z.denominator N δ := by
  obtain ⟨C, hC, hAFE⟩ := weighted_decomposition
  refine ⟨C, hC, ?_⟩
  intro T N c δ hT hc hc1 hδ Z
  have he := hAFE T N c δ hc hc1 Z (fun j => (shifted_height_bounds hT hδ Z j).2.2)
  have hh := mul_le_mul_of_nonneg_left (error_budget_le_denominator hT hc hc1 hδ Z N) hC.le
  exact he.trans (by convert hh using 1 <;> ring)

end HardyNearZeros.WeightedAFE
end
end

/-! ## HardyNearZeros.NumeratorAFE -/
section



/-! The actual numerator is split into the paper's two unshifted-cutoff
pieces. The cutoff correction is bounded explicitly by twice the actual
denominator; no paper proposition or approximation is admitted. -/
noncomputable section
namespace HardyNearZeros.NumeratorAFE

theorem norm_weighted_difference_le_mass {T : ℝ} (Z : ZeroSample T) (N δ : ℝ)
    (f g : Fin Z.size → ℂ) (h : ∀ j, ‖f j - g j‖ ≤ 1) :
    ‖(∑ j, (Z.weight N δ j : ℂ) * f j) - ∑ j, (Z.weight N δ j : ℂ) * g j‖ ≤
      Z.denominator N δ := by
  have he : (∑ j, (Z.weight N δ j : ℂ) * f j) - ∑ j, (Z.weight N δ j : ℂ) * g j =
      weightedSum Finset.univ (Z.weight N δ) (fun j => f j - g j) := by
    simp only [weightedSum, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  have hh := norm_weightedSum_le_bound Finset.univ (Z.weight N δ) (fun j => f j - g j)
    (fun j _ => Z.weight_nonneg N δ j) (fun j _ => h j)
  simpa only [one_mul, weightMass, ZeroSample.denominator] using hh

theorem norm_cutoff_piece_change {u v c : ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hu : 2 * Real.pi ≤ u) (hv : 2 * Real.pi ≤ v) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hgap : |u - v| ≤ 1) :
    ‖(∑ n ∈ positiveIntegersUpTo ((u / (2 * Real.pi)) ^ c), 1 / (n : ℂ) ^ s) -
      (∑ n ∈ positiveIntegersUpTo ((v / (2 * Real.pi)) ^ c), 1 / (n : ℂ) ^ s)‖ ≤ 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  apply MovingCutoffs.norm_piece_difference hs
  · exact Real.one_le_rpow ((le_div_iff₀ hp).2 (by simpa using hu)) hc
  · exact Real.one_le_rpow ((le_div_iff₀ hp).2 (by simpa using hv)) hc
  · exact (MovingCutoffs.cutoff_lipschitz hu hv hc hc1).trans hgap

theorem abs_allowed_shift_le_one {T δ : ℝ} (hT : 10 ≤ T) (hδ : |δ| ≤ 1 / Real.log T) :
    |δ| ≤ 1 := by
  have hl := LandauEndpointCorrection.log_height_ge_one (by linarith : 4 ≤ T)
  exact hδ.trans ((div_le_one (by linarith : 0 < Real.log T)).2 hl)

theorem first_cutoff_change {T c δ : ℝ} (hT : 10 ≤ T) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hδ : |δ| ≤ 1 / Real.log T) (Z : ZeroSample T) (N : ℝ) :
    ‖WeightedAFE.firstShifted Z N c δ - firstNumerator Z N c δ‖ ≤ Z.denominator N δ := by
  apply norm_weighted_difference_le_mass Z N δ
    (fun j => firstDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ c) (Z.ordinate j + δ))
    (fun j => firstDirichletPiece ((Z.ordinate j / (2 * Real.pi)) ^ c) (Z.ordinate j + δ))
  intro j
  have hγ : 2 * Real.pi ≤ Z.ordinate j := by have hp := Real.pi_lt_four; linarith [Z.lower j]
  have ht := (WeightedAFE.shifted_height_bounds hT hδ Z j).2.2
  have hgap : |(Z.ordinate j + δ) - Z.ordinate j| ≤ 1 := by
    simpa only [add_sub_cancel_left] using abs_allowed_shift_le_one hT hδ
  exact norm_cutoff_piece_change (by norm_num [criticalPoint, Complex.mul_re]) ht hγ hc hc1 hgap

theorem second_cutoff_change {T c δ : ℝ} (hT : 10 ≤ T) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hδ : |δ| ≤ 1 / Real.log T) (Z : ZeroSample T) (N : ℝ) :
    ‖WeightedAFE.secondShifted Z N c δ - secondNumerator chiStandard Z N c δ‖ ≤
      Z.denominator N δ := by
  have hh := norm_weighted_difference_le_mass Z N δ
    (fun j => chiStandard (criticalPoint (Z.ordinate j + δ)) *
      secondDirichletPiece (((Z.ordinate j + δ) / (2 * Real.pi)) ^ (1 - c)) (Z.ordinate j + δ))
    (fun j => chiStandard (criticalPoint (Z.ordinate j + δ)) *
      secondDirichletPiece ((Z.ordinate j / (2 * Real.pi)) ^ (1 - c)) (Z.ordinate j + δ)) (by
      intro j
      rw [← mul_sub, norm_mul, WeightedAFE.chi_norm_critical, one_mul]
      have hγ : 2 * Real.pi ≤ Z.ordinate j := by have hp := Real.pi_lt_four; linarith [Z.lower j]
      have ht := (WeightedAFE.shifted_height_bounds hT hδ Z j).2.2
      have hgap : |(Z.ordinate j + δ) - Z.ordinate j| ≤ 1 := by
        simpa only [add_sub_cancel_left] using abs_allowed_shift_le_one hT hδ
      exact norm_cutoff_piece_change (by norm_num [Complex.mul_re]) ht hγ
        (by linarith : 0 ≤ 1 - c) (by linarith : 1 - c ≤ 1) hgap)
  simpa only [WeightedAFE.secondShifted, secondNumerator, mul_assoc] using hh

def afeScale (T c : ℝ) : ℝ :=
  ((T - 1) / (2 * Real.pi)) ^ (-c / 2) * Real.log (3 * T) +
    ((T - 1) / (2 * Real.pi)) ^ (-(1 - c) / 2)

/-- Weighted AFE at exactly the cutoffs appearing in the two paper
propositions. The explicit +2 is a coarse, proved cutoff correction. -/
theorem numerator_decomposition : ∃ C : ℝ, 0 < C ∧ ∀ T N c δ : ℝ,
    10 ≤ T → 0 ≤ c → c ≤ 1 → |δ| ≤ 1 / Real.log T → ∀ Z : ZeroSample T,
      ‖Z.numerator N δ - firstNumerator Z N c δ - secondNumerator chiStandard Z N c δ‖ ≤
        (C * afeScale T c + 2) * Z.denominator N δ := by
  obtain ⟨C, hC, hAFE⟩ := WeightedAFE.uniform_weighted_decomposition
  refine ⟨C, hC, ?_⟩
  intro T N c δ hT hc hc1 hδ Z
  have h0 := hAFE T N c δ hT hc hc1 hδ Z
  have h1 := first_cutoff_change hT hc hc1 hδ Z N
  have h2 := second_cutoff_change hT hc hc1 hδ Z N
  have he : Z.numerator N δ - firstNumerator Z N c δ - secondNumerator chiStandard Z N c δ =
      (Z.numerator N δ - WeightedAFE.firstShifted Z N c δ - WeightedAFE.secondShifted Z N c δ) +
      (WeightedAFE.firstShifted Z N c δ - firstNumerator Z N c δ) +
      (WeightedAFE.secondShifted Z N c δ - secondNumerator chiStandard Z N c δ) := by abel
  rw [he]
  have hh : ‖(Z.numerator N δ - WeightedAFE.firstShifted Z N c δ - WeightedAFE.secondShifted Z N c δ) +
      (WeightedAFE.firstShifted Z N c δ - firstNumerator Z N c δ) +
      (WeightedAFE.secondShifted Z N c δ - secondNumerator chiStandard Z N c δ)‖ ≤
      (‖Z.numerator N δ - WeightedAFE.firstShifted Z N c δ - WeightedAFE.secondShifted Z N c δ‖ +
        ‖WeightedAFE.firstShifted Z N c δ - firstNumerator Z N c δ‖) +
        ‖WeightedAFE.secondShifted Z N c δ - secondNumerator chiStandard Z N c δ‖ :=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  exact hh.trans (by
    have hb := add_le_add (add_le_add h0 h1) h2
    convert hb using 1 <;> dsimp [afeScale] <;> ring)

end HardyNearZeros.NumeratorAFE
end
end

/-! ## HardyNearZeros.AFEErrorBound -/
section


/-! The AFE/cutoff bridge at the paper's balanced c=4/5. Its uniform error
is bounded by an absolute multiple of the actual denominator. This is the
coarser error sufficient for the existing final resonance reduction. -/
noncomputable section
namespace HardyNearZeros.AFEErrorBound

theorem balanced_scale_le {T : ℝ} (hT : 10 ≤ T) : NumeratorAFE.afeScale T (4 / 5) ≤ 40 := by
  let r : ℝ := (T - 1) / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hr1 : 1 ≤ r := (le_div_iff₀ hp).2 (by have hh := Real.pi_lt_four; linarith)
  have hr : 0 < r := by linarith
  have heT : 2 * Real.pi * r = T - 1 := by dsimp [r]; field_simp
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hr.le
  have hlog : Real.log (3 * T) ≤ Real.log 30 + Real.log r := by
    rw [← Real.log_mul (by norm_num : (30 : ℝ) ≠ 0) hr.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hpow : r ^ (-2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have hpow' : r ^ (-1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have hlogr : (2 / 5 : ℝ) * Real.log r ≤ r ^ (2 / 5 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (2 / 5))
    rw [Real.log_rpow hr] at hh
    linarith
  have he : r ^ (-2 / 5 : ℝ) * r ^ (2 / 5 : ℝ) = 1 := by
    rw [← Real.rpow_add hr, show (-2 / 5 : ℝ) + 2 / 5 = 0 by norm_num, Real.rpow_zero]
  have hm := mul_le_mul_of_nonneg_left hlogr (Real.rpow_nonneg hr.le (-2 / 5))
  rw [he] at hm
  have hlogmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hr.le (-2 / 5))
  have hc := mul_le_mul_of_nonneg_right hpow (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 30))
  have h30 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30)
  have hscale : NumeratorAFE.afeScale T (4 / 5) =
      r ^ (-2 / 5 : ℝ) * Real.log (3 * T) + r ^ (-1 / 10 : ℝ) := by
    dsimp [NumeratorAFE.afeScale, r]
    norm_num
  rw [hscale]
  nlinarith

/-- C08 now applies to the actual two numerator pieces in the paper, with
their gamma cutoffs, under the paper's shift range and without RH. -/
theorem balanced_numerator_decomposition : ∃ K : ℝ, 0 < K ∧ ∀ T N δ : ℝ,
    10 ≤ T → |δ| ≤ 1 / Real.log T → ∀ Z : ZeroSample T,
      ‖Z.numerator N δ - firstNumerator Z N (4 / 5) δ -
        secondNumerator chiStandard Z N (4 / 5) δ‖ ≤ K * Z.denominator N δ := by
  obtain ⟨C, hC, hbound⟩ := NumeratorAFE.numerator_decomposition
  refine ⟨40 * C + 2, by positivity, ?_⟩
  intro T N δ hT hδ Z
  have hh := hbound T N (4 / 5) δ hT (by norm_num) (by norm_num) hδ Z
  have hc : C * NumeratorAFE.afeScale T (4 / 5) + 2 ≤ 40 * C + 2 := by
    have hm := mul_le_mul_of_nonneg_left (balanced_scale_le hT) hC.le
    nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right hc (Z.denominator_nonneg N δ))

end HardyNearZeros.AFEErrorBound
end
end
