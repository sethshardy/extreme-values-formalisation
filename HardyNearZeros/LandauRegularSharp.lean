import HardyNearZeros.LandauRegularMass

/-! The regular near sum has the Landau--Gonek double-logarithmic bound. -/
noncomputable section

namespace HardyNearZeros.LandauRegularSharp
open LandauCentralTerm LandauRegularMass

theorem log_log_three_pos : 0 < Real.log (Real.log 3) := by
  apply Real.log_pos
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he

theorem log_log_lower {x : ℝ} (hx : 1 < x) :
    Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact Real.log_le_log hlog3 (Real.log_le_log (by norm_num) (by linarith))

theorem logarithmic_weight_comparison {x : ℝ} (hx : 1 < x) :
    1 + Real.log (1 + Real.log (2 * x)) ≤
      (1 + (1 + Real.log 2) / Real.log (Real.log 3)) * Real.log (Real.log (3 * x)) := by
  have hell := log_log_three_pos
  have hq := log_log_lower hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlog3 : 1 < Real.log 3 := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hlog3x : 1 ≤ Real.log (3 * x) :=
    hlog3.le.trans (Real.log_le_log (by norm_num) (by linarith))
  have hle : Real.log (2 * x) ≤ Real.log (3 * x) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog : Real.log (1 + Real.log (2 * x)) ≤
      Real.log 2 + Real.log (Real.log (3 * x)) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : Real.log (3 * x) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hratio : 1 + Real.log 2 ≤
      ((1 + Real.log 2) / Real.log (Real.log 3)) * Real.log (Real.log (3 * x)) := by
    calc
      _ = ((1 + Real.log 2) / Real.log (Real.log 3)) * Real.log (Real.log 3) :=
        (div_mul_cancel₀ _ hell.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  nlinarith

theorem regularMass_le_psi {x L : ℝ} (hx : 0 < x) :
    regularMass x L ≤ 8 * x * Chebyshev.psi (2 * x) := by
  have hweight : ∀ n ∈ regularIndices x, nearWeight x L n ≤
      ArithmeticFunction.vonMangoldt n * (8 * x) := by
    intro n hn
    have hd := regular_data hx hn
    have hd0 : 0 < |x - (n : ℝ)| := by linarith [hd.2.2.1]
    have hnx : (n : ℝ) ≠ x := by intro he; simp [he] at hd0
    unfold nearWeight
    rw [if_neg hnx]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    refine (min_le_right _ _).trans ((div_le_iff₀ hd0).2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left hd.2.2.1 hx.le]
  have hmass : ∑ n ∈ regularIndices x, ArithmeticFunction.vonMangoldt n ≤ Chebyshev.psi (2 * x) := by
    rw [Chebyshev.psi_eq_sum_Icc]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact Finset.mem_Icc.2 ⟨Nat.zero_le n, Nat.le_floor (regular_data hx hn).2.1⟩
    · intro n hn hnot
      exact ArithmeticFunction.vonMangoldt_nonneg
  unfold regularMass
  calc
    _ ≤ ∑ n ∈ regularIndices x, ArithmeticFunction.vonMangoldt n * (8 * x) := Finset.sum_le_sum hweight
    _ = 8 * x * ∑ n ∈ regularIndices x, ArithmeticFunction.vonMangoldt n := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

theorem regularMass_small {x L : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    regularMass x L ≤ (32 * (Real.log 4 + 4)) * x := by
  have hc : 0 < Real.log 4 + 4 := by have hh := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have hh := (regularMass_le_psi (L := L) hx).trans
    (mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ 2 * x))
      (by positivity : 0 ≤ 8 * x))
  have hxx : x * x ≤ 2 * x := mul_le_mul_of_nonneg_right hx2 hx.le
  nlinarith [mul_le_mul_of_nonneg_left hxx (by positivity : 0 ≤ 16 * (Real.log 4 + 4))]

/-- The exact sharp logarithmic shape, uniformly for every real base x>1. -/
theorem exists_regularMass_bound : ∃ C : ℝ, 0 < C ∧ ∀ x L : ℝ, 1 < x →
    regularMass x L ≤ C * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  obtain ⟨D, hD, hbound⟩ := exists_regular_bound
  let ell := Real.log (Real.log 3)
  let K := 1 + (1 + Real.log 2) / ell
  let A := D * K
  let B := (32 * (Real.log 4 + 4)) / (Real.log 2 * ell)
  have hell : 0 < ell := log_log_three_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 4 + 4 := by have hh := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 < A := mul_pos hD hK
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A + B, by positivity, ?_⟩
  intro x L hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hq := log_log_lower hx
  have hq0 : 0 < Real.log (Real.log (3 * x)) := hell.trans_le hq
  by_cases hx2 : 2 ≤ x
  · have hh := (hbound x L hx2).trans
      (mul_le_mul_of_nonneg_left (logarithmic_weight_comparison hx)
        (by positivity : 0 ≤ D * x * Real.log (2 * x)))
    have hlarge : regularMass x L ≤ A * (x * Real.log (2 * x) * Real.log (Real.log (3 * x))) := by
      convert hh using 1 <;> dsimp [A, K, ell] <;> ring
    have hAB : A ≤ A + B := by linarith
    have hb := mul_le_mul_of_nonneg_right hAB
      (by positivity : 0 ≤ x * Real.log (2 * x) * Real.log (Real.log (3 * x)))
    exact hlarge.trans (by convert hb using 1 <;> ring)
  · have hbase : Real.log 2 ≤ Real.log (2 * x) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hprod : Real.log 2 * ell ≤ Real.log (2 * x) * Real.log (Real.log (3 * x)) :=
      mul_le_mul hbase hq hell.le hlx.le
    have hsmall := regularMass_small (L := L) hx0 (le_of_not_ge hx2)
    have he : (32 * (Real.log 4 + 4)) * x = B * x * (Real.log 2 * ell) := by
      dsimp [B]
      field_simp [hl2.ne', hell.ne']
    rw [he] at hsmall
    have hs := hsmall.trans (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ B * x))
    have hAB : B ≤ A + B := by linarith
    have hb := mul_le_mul_of_nonneg_right hAB
      (by positivity : 0 ≤ x * Real.log (2 * x) * Real.log (Real.log (3 * x)))
    exact hs.trans (by convert hb using 1 <;> ring)

end HardyNearZeros.LandauRegularSharp
