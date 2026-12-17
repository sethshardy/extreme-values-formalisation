import HardyNearZeros.EulerGainAsymptotic

/-! The Euler gain in the original T-aspect, retaining the manuscript's
leading constant 1/sqrt(5). The only admitted dependency is C11. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.EulerGainProposition
open EulerGainAsymptotic

theorem coefficient {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    1 / Real.sqrt 5 - ε ≤ (1 - ε / 4) * Real.sqrt (1 / 5 - ε / 100) := by
  have hα : 0 < (1 / 5 : ℝ) - ε / 100 := by linarith
  have hs := Real.sq_sqrt hα.le
  have hs0 := Real.sqrt_nonneg ((1 / 5 : ℝ) - ε / 100)
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hq : (1 / Real.sqrt 5) ^ 2 = (1 / 5 : ℝ) := by rw [div_pow, h5]; norm_num
  have hq0 : 0 < 1 / Real.sqrt 5 := by positivity
  have hqsmall : 1 / Real.sqrt 5 ≤ (1 / 2 : ℝ) := by nlinarith
  have hssmall : Real.sqrt (1 / 5 - ε / 100) ≤ (1 / 2 : ℝ) := by nlinarith
  have hslarge : (2 / 5 : ℝ) ≤ Real.sqrt (1 / 5 - ε / 100) := by nlinarith
  have hqlarge : (2 / 5 : ℝ) ≤ 1 / Real.sqrt 5 := by nlinarith
  have hdiff : 0 ≤ 1 / Real.sqrt 5 - Real.sqrt (1 / 5 - ε / 100) := by nlinarith
  have hmul := mul_nonneg hdiff (show 0 ≤ 1 / Real.sqrt 5 + Real.sqrt (1 / 5 - ε / 100) - 4 / 5 by linarith)
  have heps := mul_le_mul_of_nonneg_left hssmall hε.le
  nlinarith

theorem rate_power {T α : ℝ} (hT : Real.exp (Real.exp 1) ≤ T)
    (hα : 0 < α) (hα1 : α ≤ 1) (hN : Real.exp (Real.exp 1) ≤ T ^ α) :
    Real.sqrt α * rate T ≤ rate (T ^ α) := by
  obtain ⟨ht, hw, hL, hs, he⟩ := Numerator2PrimeParameters.relations hT
  obtain ⟨hnt, hnw, hnL, hns, hne⟩ := Numerator2PrimeParameters.relations hN
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hlog : Real.log (T ^ α) = α * Real.log T := Real.log_rpow hT0 α
  have hl : Real.log (T ^ α) ≤ Real.log T := by rw [hlog]; nlinarith
  have hwle := Real.log_le_log hnt hl
  have hh := div_le_div_of_nonneg_left (show 0 ≤ α * Real.log T by positivity)
    (by linarith : 0 < Real.log (Real.log (T ^ α))) hwle
  calc
    _ = Real.sqrt (α * Real.log T / Real.log (Real.log T)) := by
      rw [mul_div_assoc, Real.sqrt_mul hα.le]
      rfl
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      simpa only [hlog] using hh

theorem euler_gain : EulerGainObligation := by
  refine ⟨1, by norm_num, ?_⟩
  intro ε hε hε1
  let η : ℝ := ε / 100
  let α : ℝ := 1 / 5 - η
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 / 10 := by dsimp [η]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  have hδ : 0 < ε / 4 := by positivity
  have hδ1 : ε / 4 < 1 := by linarith
  have hp : Tendsto (fun T : ℝ => T ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hev := hp.eventually (eventually_gain hδ hδ1)
  have hlarge := hp.eventually (eventually_ge_atTop (Real.exp (Real.exp 1)))
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hev.and hlarge)
  refine ⟨η, hη, hη1, max 2 (max T0 (Real.exp (Real.exp 1))), le_max_left _ _, ?_⟩
  intro T hT
  have hinner := (le_max_right _ _).trans hT
  obtain ⟨hg, hN⟩ := hT0 T ((le_max_left _ _).trans hinner)
  have hTb : Real.exp (Real.exp 1) ≤ T := (le_max_right _ _).trans hinner
  have hr := rate_power hTb hα hα1 hN
  have hc := mul_le_mul_of_nonneg_right (coefficient hε hε1)
    (show 0 ≤ rate T by exact Real.sqrt_nonneg _)
  have hrate : growthRate ε T ≤ (1 - ε / 4) * rate (T ^ α) := by
    have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 - ε / 4 by linarith)
    change (1 / Real.sqrt 5 - ε) * rate T ≤ _
    dsimp only [α, η] at hh
    nlinarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (eulerMass_pos _).le).trans hg

end HardyNearZeros.EulerGainProposition
