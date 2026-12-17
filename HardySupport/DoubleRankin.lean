import HardySupport.Rankin

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.SignedRankin -/
section


/-!
# Rankin completion for complex, possibly oscillating coefficients

This controls the norm of a complex tail, without assigning it a sign. It is needed for the
Mobius-twisted completion in manuscript lines 631-638.
-/

noncomputable section
namespace HardySupport

theorem complex_cutoff_split (s : Finset Nat) (z : Nat -> Complex) (X : Real) :
    (s.filter (fun n : Nat => (n : Real) <= X)).sum z +
      (s.filter (fun n : Nat => X < (n : Real))).sum z = s.sum z := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (n : Real) <= X
  · simp [hn, not_lt.mpr hn]
  · simp [hn, lt_of_not_ge hn]

/-- A norm-tail estimate valid without any sign condition on z. -/
theorem complex_rankin_truncation (s : Finset Nat) (z : Nat -> Complex)
    {X sigma : Real} (hX : 0 < X) (hsigma : 0 <= sigma) :
    norm (s.sum z - (s.filter (fun n : Nat => (n : Real) <= X)).sum z) <=
      X ^ (-sigma) * s.sum (fun n => norm (z n) * (n : Real) ^ sigma) := by
  classical
  have hsplit := complex_cutoff_split s z X
  have hid : s.sum z - (s.filter (fun n : Nat => (n : Real) <= X)).sum z =
      (s.filter (fun n : Nat => X < (n : Real))).sum z := by
    rw [<- hsplit]
    ring
  rw [hid]
  exact (norm_sum_le _ _).trans
    (finite_rankin_tail s (fun n => norm (z n)) (fun n _ => norm_nonneg _) hX hsigma)

/-- A positive majorant may replace the absolute coefficients. -/
theorem complex_rankin_majorant (s : Finset Nat) (z : Nat -> Complex)
    (w : Nat -> Real) (hw : ∀ n, n ∈ s -> norm (z n) <= w n)
    {X sigma : Real} (hX : 0 < X) (hsigma : 0 <= sigma) :
    norm (s.sum z - (s.filter (fun n : Nat => (n : Real) <= X)).sum z) <=
      X ^ (-sigma) * s.sum (fun n => w n * (n : Real) ^ sigma) := by
  apply (complex_rankin_truncation s z hX hsigma).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX.le _)
  apply Finset.sum_le_sum
  intro n hn
  exact mul_le_mul_of_nonneg_right (hw n hn)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- A complex zero extension identifies the finite complete divisor sum's
cutoff with the original integer cutoff, also with coprimality retained. -/
theorem complex_cutoff_eq_filtered_divisors (z : Nat -> Complex) {P : Nat}
    (hP : P ≠ 0) (hsupport : ∀ n, z n ≠ 0 -> n ∣ P)
    {X : Real} (hX : 0 <= X) (Q : Nat -> Prop) [DecidablePred Q] :
    ((Finset.Icc 1 (Nat.floor X)).filter Q).sum z =
      ((P.divisors.filter Q).filter (fun n : Nat => (n : Real) <= X)).sum z := by
  classical
  symm
  apply Finset.sum_subset
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnQ, hnX⟩
    rcases Finset.mem_filter.mp hnQ with ⟨hnd, hQ⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hnd, Nat.le_floor hnX⟩, hQ⟩
  · intro n hn hnot
    by_contra hnz
    rcases Finset.mem_filter.mp hn with ⟨hI, hQ⟩
    apply hnot
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsupport n hnz, hP⟩, hQ⟩,
        (Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hI).2⟩

/-- A useful support-aware statement with the real cutoff and a retained
coprimality predicate, exactly the shape of the paper's signed completion. -/
theorem complex_supported_rankin (z : Nat -> Complex) (w : Nat -> Real)
    {P : Nat} (hP : P ≠ 0)
    (hsupport : ∀ n, z n ≠ 0 -> n ∣ P)
    (Q : Nat -> Prop) [DecidablePred Q]
    (hw : ∀ n, n ∈ P.divisors -> Q n -> norm (z n) <= w n)
    {X sigma : Real} (hX : 0 < X) (hsigma : 0 <= sigma) :
    norm ((P.divisors.filter Q).sum z -
      ((Finset.Icc 1 (Nat.floor X)).filter Q).sum z) <=
      X ^ (-sigma) * (P.divisors.filter Q).sum
        (fun n => w n * (n : Real) ^ sigma) := by
  rw [complex_cutoff_eq_filtered_divisors z hP hsupport hX.le Q]
  apply complex_rankin_majorant
  · intro n hn
    exact hw n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  · exact hX
  · exact hsigma

end HardySupport
end
end

/-! ## HardySupport.DoubleRankin -/
section


/-! A two-variable finite Rankin completion bound for complex coefficients. -/
noncomputable section
open scoped BigOperators
namespace HardySupport

theorem complex_rectangle_rankin (s t : Finset ℕ) (z : ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ a ∈ s, ∀ b ∈ t, ‖z a b‖ ≤ w a b)
    {X Y σ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hσ : 0 ≤ σ) :
    ‖(∑ a ∈ s, ∑ b ∈ t, z a b) -
      ∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X),
        ∑ b ∈ t.filter (fun b : ℕ => (b : ℝ) ≤ Y), z a b‖ ≤
      X ^ (-σ) * (∑ a ∈ s, ∑ b ∈ t, w a b * (a : ℝ) ^ σ) +
        Y ^ (-σ) * (∑ a ∈ s, ∑ b ∈ t, w a b * (b : ℝ) ^ σ) := by
  classical
  have hw0 (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ t) : 0 ≤ w a b :=
    (norm_nonneg _).trans (hw a ha b hb)
  have hleft := complex_rankin_majorant s (fun a => ∑ b ∈ t, z a b)
    (fun a => ∑ b ∈ t, w a b) (by
      intro a ha
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => hw a ha b hb))) hX hσ
  have hleft' : ‖(∑ a ∈ s, ∑ b ∈ t, z a b) -
      ∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X), ∑ b ∈ t, z a b‖ ≤
      X ^ (-σ) * ∑ a ∈ s, ∑ b ∈ t, w a b * (a : ℝ) ^ σ := by
    simpa only [Finset.sum_mul] using hleft
  have hright : ‖(∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X), ∑ b ∈ t, z a b) -
      ∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X),
        ∑ b ∈ t.filter (fun b : ℕ => (b : ℝ) ≤ Y), z a b‖ ≤
      Y ^ (-σ) * ∑ a ∈ s, ∑ b ∈ t, w a b * (b : ℝ) ^ σ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X),
          ‖(∑ b ∈ t, z a b) - ∑ b ∈ t.filter (fun b : ℕ => (b : ℝ) ≤ Y), z a b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X),
          Y ^ (-σ) * ∑ b ∈ t, w a b * (b : ℝ) ^ σ := by
        apply Finset.sum_le_sum
        intro a ha
        exact complex_rankin_majorant t (z a) (w a)
          (fun b hb => hw a (Finset.mem_filter.mp ha).1 b hb) hY hσ
      _ = Y ^ (-σ) * ∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X),
          ∑ b ∈ t, w a b * (b : ℝ) ^ σ := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hY.le _)
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro a ha hnot
        exact Finset.sum_nonneg (fun b hb => mul_nonneg (hw0 a ha b hb) (Real.rpow_nonneg (Nat.cast_nonneg b) σ))
  exact (norm_sub_le_norm_sub_add_norm_sub
    (∑ a ∈ s, ∑ b ∈ t, z a b)
    (∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X), ∑ b ∈ t, z a b)
    (∑ a ∈ s.filter (fun a : ℕ => (a : ℝ) ≤ X),
      ∑ b ∈ t.filter (fun b : ℕ => (b : ℝ) ≤ Y), z a b)).trans (add_le_add hleft' hright)

end HardySupport
end
end
