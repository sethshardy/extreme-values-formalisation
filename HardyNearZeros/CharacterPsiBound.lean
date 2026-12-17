import HardyNearZeros.CharacterPerronBound

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.CharacterPsiMidpoint -/
section


/-! Combine the shifted contour and truncated Perron estimates. The
threshold and error constant precede the modulus and character. -/
noncomputable section
namespace HardyNearZeros.CharacterPsiMidpoint
open Filter DirichletGRHAnalytic CharacterPerronApproximation CharacterPerronBound CharacterGoodHeights
open scoped Topology

theorem quadratic_log_height (q : ℕ) [NeZero q] {x : ℝ} (hx : 4 ≤ x) :
    logHeight q (x ^ 2) ≤ 3 * Real.log ((q : ℝ) * x) := by
  have hx0 : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hx2 : (16 : ℝ) ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 + 8 ≤ x ^ 3 := by
    have hh := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
    nlinarith
  unfold logHeight
  calc
    Real.log ((q : ℝ) * (x ^ 2 + 8)) ≤ Real.log ((q : ℝ) * x ^ 3) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hx3 hq0.le)
    _ = Real.log (q : ℝ) + 3 * Real.log x := by
      rw [Real.log_mul (ne_of_gt hq0) (ne_of_gt (pow_pos hx0 3)), Real.log_pow]
      norm_num
    _ ≤ 3 * Real.log ((q : ℝ) * x) := by
      rw [Real.log_mul (ne_of_gt hq0) (ne_of_gt hx0)]
      linarith [Real.log_nonneg hq]

def midpointConstant : ℝ := CharacterPerronApproximation.constant + 9 * contourConstant

theorem midpointConstant_pos : 0 < midpointConstant := by
  unfold midpointConstant
  have he := CharacterPerronApproximation.constant_pos
  have hc := contourConstant_pos
  positivity

theorem eventually_bound (hGRH : GRH) : ∀ᶠ x : ℝ in atTop,
    ∀ N : ℕ, x = (N : ℝ) + 1 / 2 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖characterSum χ N - principalIndicator χ * (x : ℂ)‖ ≤
        midpointConstant * Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2 := by
  filter_upwards [eventually_error, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (Real.exp 1)] with x he hx hex
  intro N hxN q _ χ
  have hx0 : 0 < x := by linarith
  have hT : 2 ≤ x ^ 2 := by nlinarith
  have hlog : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos 1) hex
    rwa [Real.log_exp] at hh
  have hb : 1 < 1 + 1 / Real.log x := by
    have hh : 0 < 1 / Real.log x := by positivity
    linarith
  have hb2 : 1 + 1 / Real.log x ≤ 2 := by
    have hh := (div_le_one (by linarith : 0 < Real.log x)).mpr hlog
    linarith
  obtain ⟨t, ht, hc⟩ := exists_perron_bound hGRH χ hT
  have ht0 : 0 < t := by linarith [ht.1]
  have hcontour := hc x (by linarith) le_rfl (1 + 1 / Real.log x) hb hb2
  have herr := he N hxN q χ t ht0
  have herr' : ‖perron χ x (1 + 1 / Real.log x) t - characterSum χ N‖ ≤
      CharacterPerronApproximation.constant * Real.log x := by
    apply herr.trans
    apply (div_le_iff₀ ht0).mpr
    have hh := mul_le_mul_of_nonneg_left ht.1.le
      (show 0 ≤ CharacterPerronApproximation.constant * Real.log x by
        have hC := CharacterPerronApproximation.constant_pos
        positivity)
    nlinarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlogqx : Real.log x ≤ Real.log ((q : ℝ) * x) :=
    Real.log_le_log hx0 (by nlinarith)
  have hL0 : 0 ≤ logHeight q (x ^ 2) := by linarith [logHeight_ge_half q hT]
  have hL := quadratic_log_height q hx
  have hLsq : (logHeight q (x ^ 2)) ^ 2 ≤ 9 * (Real.log ((q : ℝ) * x)) ^ 2 := by
    nlinarith
  have hcontour' := hcontour.trans (mul_le_mul_of_nonneg_left hLsq
    (show 0 ≤ contourConstant * Real.sqrt x from mul_nonneg contourConstant_pos.le (Real.sqrt_nonneg x)))
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt (show 1 ≤ x by linarith)
  have hlogsmall : Real.log x ≤ Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log ((q : ℝ) * x)))
    nlinarith
  have herr'' := herr'.trans (mul_le_mul_of_nonneg_left hlogsmall CharacterPerronApproximation.constant_pos.le)
  have herrRev : ‖characterSum χ N - perron χ x (1 + 1 / Real.log x) t‖ ≤
      CharacterPerronApproximation.constant * (Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2) := by
    rw [norm_sub_rev]
    exact herr''
  have hn := norm_sub_le_norm_sub_add_norm_sub (characterSum χ N) (perron χ x (1 + 1 / Real.log x) t)
    (principalIndicator χ * (x : ℂ))
  unfold midpointConstant
  nlinarith

end HardyNearZeros.CharacterPsiMidpoint
end
end

/-! ## HardyNearZeros.CharacterPsiBound -/
section


/-! Restore arbitrary real cutoffs and the bounded range. Constants are
chosen before the modulus and character, with the original GRH as the
only mathematical assumption. -/
noncomputable section
namespace HardyNearZeros.CharacterPsiBound
open Filter DirichletGRHAnalytic CharacterPerronApproximation CharacterPsiMidpoint
open scoped Topology

def errorScale (q : ℕ) (x : ℝ) : ℝ := Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2

theorem errorScale_nonneg (q : ℕ) (x : ℝ) : 0 ≤ errorScale q x := by
  exact mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg _)

theorem errorScale_lower (q : ℕ) [NeZero q] {x : ℝ} (hx : 2 ≤ x) :
    (1 / 4 : ℝ) ≤ errorScale q x := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have harg : 2 ≤ (q : ℝ) * x := by nlinarith
  have hl : (1 / 2 : ℝ) ≤ Real.log ((q : ℝ) * x) := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh.trans (Real.log_le_log (by norm_num) harg)
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt (show 1 ≤ x by linarith)
  have hsq : (1 / 4 : ℝ) ≤ (Real.log ((q : ℝ) * x)) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg x)
  unfold errorScale
  nlinarith

theorem errorScale_comparison (q : ℕ) [NeZero q] {x y : ℝ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ 2 * x) :
    errorScale q y ≤ 8 * errorScale q x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have harg : 2 ≤ (q : ℝ) * x := by nlinarith
  have hargy : 1 ≤ (q : ℝ) * y := by nlinarith
  have hlarge : (q : ℝ) * y ≤ ((q : ℝ) * x) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hyx hq0.le
    nlinarith
  have hl : Real.log ((q : ℝ) * y) ≤ 2 * Real.log ((q : ℝ) * x) := by
    have hh := Real.log_le_log (mul_pos hq0 hy0) hlarge
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hl0 := Real.log_nonneg hargy
  have hs : Real.sqrt y ≤ 2 * Real.sqrt x := by
    have hh := Real.sqrt_le_sqrt (show y ≤ 4 * x by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    norm_num at hh
    exact hh
  have hsq : (Real.log ((q : ℝ) * y)) ^ 2 ≤ 4 * (Real.log ((q : ℝ) * x)) ^ 2 := by
    nlinarith
  exact (mul_le_mul hs hsq (sq_nonneg _) (by positivity)).trans_eq (by unfold errorScale; ring)

theorem midpoint_distance {x : ℝ} (hx : 0 ≤ x) :
    |((⌊x⌋₊ : ℝ) + 1 / 2) - x| ≤ 1 / 2 := by
  have hf := Nat.floor_le hx
  have hh := Nat.lt_floor_add_one x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem main_difference {q : ℕ} (χ : DirichletCharacter ℂ q) (x y : ℝ) :
    ‖principalIndicator χ * (y : ℂ) - principalIndicator χ * (x : ℂ)‖ ≤ |y - x| := by
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (CharacterGRHLogDerivative.indicator_norm_le_one χ)
    (abs_nonneg (y - x))).trans_eq (one_mul _)

theorem eventually_bound (hGRH : GRH) : ∀ᶠ x : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖characterSum χ ⌊x⌋₊ - principalIndicator χ * (x : ℂ)‖ ≤
        (8 * midpointConstant + 2) * errorScale q x := by
  obtain ⟨X, hX⟩ := (eventually_atTop.mp (CharacterPsiMidpoint.eventually_bound hGRH))
  filter_upwards [eventually_ge_atTop (max 4 (X + 1))] with x hx
  intro q _ χ
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxX : X + 1 ≤ x := (le_max_right _ _).trans hx
  let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  have hd : |y - x| ≤ 1 / 2 := midpoint_distance (by linarith)
  have hdy := abs_le.mp hd
  have hy : 1 ≤ y := by linarith [hdy.1]
  have hbound := hX y (by linarith [hdy.1]) ⌊x⌋₊ rfl q χ
  have hscale := errorScale_comparison q (by linarith : 2 ≤ x) hy (by linarith [hdy.2])
  have hmid : ‖characterSum χ ⌊x⌋₊ - principalIndicator χ * (y : ℂ)‖ ≤
      8 * midpointConstant * errorScale q x := by
    calc
      _ ≤ midpointConstant * errorScale q y := by
        simpa only [errorScale, mul_assoc] using hbound
      _ ≤ midpointConstant * (8 * errorScale q x) :=
        mul_le_mul_of_nonneg_left hscale midpointConstant_pos.le
      _ = _ := by ring
  have hmain := (main_difference χ x y).trans hd
  have hn := norm_sub_le_norm_sub_add_norm_sub (characterSum χ ⌊x⌋₊) (principalIndicator χ * (y : ℂ))
    (principalIndicator χ * (x : ℂ))
  have hlower := errorScale_lower q (by linarith : 2 ≤ x)
  nlinarith

theorem bounded_prefix {q : ℕ} (χ : DirichletCharacter ℂ q) {x M : ℝ} (hxM : x ≤ M) :
    ‖characterSum χ ⌊x⌋₊‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, ArithmeticFunction.vonMangoldt n := by
  unfold characterSum
  apply (norm_sum_le _ _).trans
  calc
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxM)
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg

theorem uniform_bound (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 2 ≤ x →
      ‖characterSum χ ⌊x⌋₊ - principalIndicator χ * (x : ℂ)‖ ≤
        C * Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (eventually_bound hGRH)
  let M := max 2 X
  let B := (∑ n ∈ Finset.Icc 1 ⌊M⌋₊, ArithmeticFunction.vonMangoldt n) + M
  let C := max (8 * midpointConstant + 2) (4 * B) + 1
  have hC : 0 < C := by
    have hp := midpointConstant_pos
    have hh := le_max_left (8 * midpointConstant + 2) (4 * B)
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro q _ χ x hx
  suffices h : ‖characterSum χ ⌊x⌋₊ - principalIndicator χ * (x : ℂ)‖ ≤ C * errorScale q x by
    simpa only [errorScale, mul_assoc] using h
  by_cases hlarge : X ≤ x
  · exact (hX x hlarge q χ).trans (mul_le_mul_of_nonneg_right
      (show 8 * midpointConstant + 2 ≤ C by
        have hh := le_max_left (8 * midpointConstant + 2) (4 * B)
        dsimp only [C]
        linarith) (errorScale_nonneg q x))
  · have hxM : x ≤ M := (le_of_not_ge hlarge).trans (le_max_right _ _)
    have hmain : ‖principalIndicator χ * (x : ℂ)‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x)]
      exact ((mul_le_mul_of_nonneg_right (CharacterGRHLogDerivative.indicator_norm_le_one χ)
        (by linarith : 0 ≤ x)).trans_eq (one_mul x)).trans hxM
    have hb : ‖characterSum χ ⌊x⌋₊ - principalIndicator χ * (x : ℂ)‖ ≤ B := by
      exact (norm_sub_le _ _).trans (add_le_add (bounded_prefix χ hxM) hmain)
    have hB : 0 ≤ B := by
      dsimp [B, M]
      exact add_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
        ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
    have hl := mul_le_mul_of_nonneg_left (errorScale_lower q hx) (show 0 ≤ 4 * B by positivity)
    have hBC : 4 * B ≤ C := by
      have hh := le_max_right (8 * midpointConstant + 2) (4 * B)
      dsimp only [C]
      linarith
    exact hb.trans ((by nlinarith : B ≤ 4 * B * errorScale q x).trans
      (mul_le_mul_of_nonneg_right hBC (errorScale_nonneg q x)))

end HardyNearZeros.CharacterPsiBound
end
end
