import HardyNearZeros.LandauRegularMass

/-! An explicit Mangoldt Dirichlet-mass bound for every real exponent greater than one. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.MangoldtMassExplicit

theorem integral_rpow_tail_le {s R : ℝ} (hs : 1 < s) (hR : 1 ≤ R) :
    (∫ t in (1 : ℝ)..R, t ^ (-s)) ≤ 1 / (s - 1) := by
  have hh := integral_rpow (a := 1) (b := R) (r := -s)
    (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le hR]; intro h; linarith [h.1]⟩)
  have hd : s - 1 ≠ 0 := ne_of_gt (by linarith)
  have hd' : -s + 1 ≠ 0 := by linarith
  rw [hh, Real.one_rpow]
  have he : (R ^ (-s + 1) - 1) / (-s + 1) = (1 - R ^ (-s + 1)) / (s - 1) := by
    field_simp
    <;> ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ R) (-s + 1)])
    (by linarith)

theorem positive_weight_prefix_le {s : ℝ} (hs : 1 < s) (n : ℕ) :
    (Finset.range n).sum (positiveDirichletWeight s) ≤ 1 + 1 / (s - 1) := by
  have ha : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Icc 1 (1 + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_exponent_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hsum := ha.sum_le_integral
  have he : ∀ i : ℕ, positiveDirichletWeight s (i + 1) = (1 + ((i + 1 : ℕ) : ℝ)) ^ (-s) := by
    intro i
    unfold positiveDirichletWeight
    rw [Real.rpow_neg (by positivity)]
    rw [one_div]
    congr 2
    push_cast
    ring
  have ht : (Finset.range n).sum (fun i => positiveDirichletWeight s (i + 1)) ≤ 1 / (s - 1) := by
    simp_rw [he]
    exact hsum.trans (integral_rpow_tail_le (R := 1 + (n : ℝ)) hs
      (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  have hn : (Finset.range n).sum (positiveDirichletWeight s) ≤
      (Finset.range (n + 1)).sum (positiveDirichletWeight s) := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (positiveDirichletWeight_nonneg s n)
  rw [Finset.sum_range_succ'] at hn
  have h0 : positiveDirichletWeight s 0 = 1 := by simp [positiveDirichletWeight]
  rw [h0] at hn
  linarith

theorem positive_weight_tsum_le {s : ℝ} (hs : 1 < s) :
    (∑' n, positiveDirichletWeight s n) ≤ 1 + 1 / (s - 1) :=
  Real.tsum_le_of_sum_range_le (positiveDirichletWeight_nonneg s) (positive_weight_prefix_le hs)

theorem mangoldt_mass_le {s : ℝ} (hs : 1 < s) :
    mangoldtDirichletMass s ≤ mangoldtChebyshevConstant * (1 + 1 / (s - 1)) :=
  (mangoldt_mass_comparison hs).2.trans
    (mul_le_mul_of_nonneg_left (positive_weight_tsum_le hs) mangoldtChebyshevConstant_pos.le)

theorem mass_at_abscissa_le {x : ℝ} (hx : 1 < x) :
    mangoldtDirichletMass (LandauCoefficientMass.abscissa x) ≤
      mangoldtChebyshevConstant * (1 + Real.log x) := by
  have hh := mangoldt_mass_le (LandauCoefficientMass.abscissa_gt_one hx)
  simpa only [LandauCoefficientMass.abscissa, add_sub_cancel_left, one_div_one_div] using hh

end HardyNearZeros.MangoldtMassExplicit
