import HardyNearZeros.Numerator1ZeroSum

/-! Restrict a complete critical-line sample to genuine zero subwindows.
Lower-endpoint atoms are retained explicitly when a cutoff is inclusive. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.ZeroSubwindows

def intervalSum {T : ℝ} (Z : ZeroSample T) (A B : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => A < Z.ordinate j ∧ Z.ordinate j ≤ B), F (Z.ordinate j)

def closedSum {T : ℝ} (Z : ZeroSample T) (A B : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => A ≤ Z.ordinate j ∧ Z.ordinate j ≤ B), F (Z.ordinate j)

def pointSum {T : ℝ} (Z : ZeroSample T) (A : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => Z.ordinate j = A), F (Z.ordinate j)

theorem complex_window_filter {T A B : ℝ} (hTA : T ≤ A) (hBT : B ≤ 2 * T) :
    (ZeroSampleSums.complexZeros T (2 * T)).filter
      (fun z => A < z.im ∧ z.im ≤ B) = ZeroSampleSums.complexZeros A B := by
  classical
  ext z
  simp only [Finset.mem_filter, ZeroSampleSums.mem_complexZeros]
  constructor
  · rintro ⟨⟨h0, h1, hT, h2T, hz⟩, hA, hB⟩
    exact ⟨h0, h1, hA, hB, hz⟩
  · rintro ⟨h0, h1, hA, hB, hz⟩
    exact ⟨⟨h0, h1, hTA.trans_lt hA, hB.trans hBT, hz⟩, hA, hB⟩

theorem interval_sum_eq (hRH : RiemannHypothesis) {T A B : ℝ}
    (Z : ZeroSample T) (hZ : Z.IsComplete) (hTA : T ≤ A) (hBT : B ≤ 2 * T)
    (F : ℝ → ℂ) : intervalSum Z A B F =
      ∑ z ∈ ZeroSampleSums.complexZeros A B,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) * F z.im := by
  classical
  have he := ZeroSampleSums.complex_sum (Numerator1ZeroSum.toComplex Z)
    (Numerator1ZeroSum.toComplex_complete hRH Z hZ)
    (fun z => if A < z.im ∧ z.im ≤ B then F z.im else 0)
  have hf := complex_window_filter hTA hBT
  rw [← hf, Finset.sum_filter]
  simpa only [intervalSum, Finset.sum_filter, Numerator1ZeroSum.toComplex,
    criticalPoint_im, smul_ite, smul_zero, nsmul_eq_mul] using he

theorem closed_sum_split {T : ℝ} (Z : ZeroSample T) {A B : ℝ}
    (hAB : A ≤ B) (F : ℝ → ℂ) :
    closedSum Z A B F = intervalSum Z A B F + pointSum Z A F := by
  classical
  unfold closedSum intervalSum pointSum
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : Z.ordinate j = A
  · simp [h, hAB]
  · by_cases hA : A < Z.ordinate j <;> by_cases hB : Z.ordinate j ≤ B <;>
      first
      | simp [h, hA, hA.le, hB]
      | have hn : ¬A ≤ Z.ordinate j := fun hh => h (le_antisymm (le_of_not_gt hA) hh)
        simp [h, hA, hB, hn]

theorem point_sum_eq {T A : ℝ} (Z : ZeroSample T) (hZ : Z.IsComplete)
    (hTA : T < A) (hAT : A ≤ 2 * T) (F : ℝ → ℂ) :
    pointSum Z A F = ((analyticOrderAt riemannZeta (criticalPoint A)).toNat : ℂ) * F A := by
  classical
  unfold pointSum
  calc
    _ = ∑ _j ∈ Finset.univ.filter (fun j => Z.ordinate j = A), F A := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := by simp [hZ.2 A hTA hAT, nsmul_eq_mul]

theorem point_sum_zero {T A : ℝ} (Z : ZeroSample T)
    (h : A ≤ T ∨ 2 * T < A) (F : ℝ → ℂ) : pointSum Z A F = 0 := by
  classical
  have he : Finset.univ.filter (fun j => Z.ordinate j = A) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hjA := (Finset.mem_filter.mp hj).2
    rcases h with h | h
    · linarith [Z.lower j]
    · linarith [Z.upper j]
  simp [pointSum, he]

end HardyNearZeros.ZeroSubwindows
