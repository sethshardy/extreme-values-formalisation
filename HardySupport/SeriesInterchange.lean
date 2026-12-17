import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.ReciprocalSums -/
section


/-! Elementary reciprocal comparisons, using Mathlib harmonic bounds and
finite telescoping. Repaired on the pinned Lean/Mathlib 4.24.0. -/

noncomputable section
namespace HardySupport

/-- Finite subsets of a reciprocal telescoping tail, with no primality premise. -/
theorem reciprocal_quadratic_tail (s : Finset Nat) {m : Nat} (hm : 2 <= m)
    (hs : forall n, n ∈ s -> m <= n) :
    s.sum (fun n => 1 / ((n : Real) * ((n : Real) - 1))) <=
      1 / ((m : Real) - 1) := by
  let K := max m (s.sup id)
  have hmK : m <= K := le_max_left _ _
  have hsub : s ⊆ Finset.Icc m K := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, (Finset.le_sup (f := id) hn).trans (le_max_right _ _)⟩
  have htel : (Finset.Icc m K).sum (fun n => 1 / ((n : Real) * ((n : Real) - 1))) =
      1 / ((m : Real) - 1) - 1 / (K : Real) := by
    calc
      _ = (Finset.Icc m K).sum (fun n =>
          (-1 / (((n + 1 : Nat) : Real) - 1)) - (-1 / ((n : Real) - 1))) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn2 : (2 : Real) <= n := by exact_mod_cast (hm.trans (Finset.mem_Icc.mp hn).1)
        have hn0 : (n : Real) ≠ 0 := by linarith
        have hnd : (n : Real) - 1 ≠ 0 := by linarith
        push_cast
        have hid : (n : Real) + 1 - 1 = n := by ring
        rw [hid]
        field_simp [hn0, hnd]
        <;> ring
      _ = _ := by
        rw [← Finset.Ico_succ_right_eq_Icc,
          Nat.succ_eq_succ, Nat.succ_eq_add_one,
          Finset.sum_Ico_sub (fun n => -1 / ((n : Real) - 1)) (by omega : m ≤ K + 1)]
        push_cast
        ring
  calc
    _ <= (Finset.Icc m K).sum (fun n => 1 / ((n : Real) * ((n : Real) - 1))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      have hn2 : (2 : Real) <= n := by exact_mod_cast (hm.trans (Finset.mem_Icc.mp hn).1)
      have hnd : 0 < (n : Real) - 1 := by linarith
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) hnd.le)
    _ = _ := htel
    _ <= _ := sub_le_self _ (by positivity)

/-- A harmonic bound for arbitrary finite subsets of the positive integers. -/
theorem reciprocal_sum_le_log (s : Finset Nat) {U : Real} (hU : 1 <= U)
    (hs : s ⊆ Finset.Icc 1 (Nat.floor U)) :
    s.sum (fun n => 1 / (n : Real)) <= 1 + Real.log U := by
  have hcast : ((Finset.Icc 1 (Nat.floor U)).sum (fun n => 1 / (n : Real))) =
      (harmonic (Nat.floor U) : Real) := by
    rw [harmonic_eq_sum_Icc]
    push_cast <;> simp [one_div]
  calc
    _ <= (Finset.Icc 1 (Nat.floor U)).sum (fun n => 1 / (n : Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity)
    _ = _ := hcast
    _ <= _ := harmonic_floor_le_one_add_log U hU

end HardySupport
end
end

/-! ## HardySupport.SeriesInterchange -/
section


/-!
# Summable series under an interval integral

Revision 9 draft, repaired for Lean/Mathlib 4.24.0 in the contour continuation.
The dominating series, pointwise convergence, measurability, and integrability
are all conclusions of the supplied elementary hypotheses, not new axioms.

This file imports only Mathlib and is independent of the older project drafts.
See scripts/verify_contour_progress.py for compilation and axiom inspection.
- Show the sum is continuous on the compact interval by the Weierstrass test.
- Multiply by any interval-integrable complex function.
- Apply dominated convergence with bound ||G(t)|| * u(n).
The endpoints need not be ordered.
-/

noncomputable section
open MeasureTheory
namespace HardySupport.SeriesInterchange

variable {A B : Real} {G : Real -> Complex}
variable {f : Nat -> Real -> Complex} {u : Nat -> Real}

/-- Integrability of the actual limit, not merely of every summand. -/
theorem intervalIntegrable_mul_tsum
    (hG : IntervalIntegrable G volume A B)
    (hf : forall n, ContinuousOn (f n) (Set.uIcc A B))
    (hu : Summable u)
    (hbound : forall n t, Set.uIcc A B t -> norm (f n t) <= u n) :
    IntervalIntegrable (fun t => G t * tsum (fun n => f n t)) volume A B := by
  exact hG.mul_continuousOn (continuousOn_tsum hf hu hbound)

/-- A HasSum statement includes convergence of the integrated series. -/
theorem hasSum_intervalIntegral_mul
    (hG : IntervalIntegrable G volume A B)
    (hf : forall n, ContinuousOn (f n) (Set.uIcc A B))
    (hu : Summable u)
    (hbound : forall n t, Set.uIcc A B t -> norm (f n t) <= u n) :
    HasSum
      (fun n => intervalIntegral (fun t => G t * f n t) A B volume)
      (intervalIntegral (fun t => G t * tsum (fun n => f n t)) A B volume) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => norm (G t) * u n)
  · intro n
    exact (hG.mul_continuousOn (hf n)).def'.aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hbound n t (show Set.uIcc A B t from And.intro ht.1.le ht.2))
        (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun t _ => hu.mul_left (norm (G t))
  · simpa only [tsum_mul_left] using hG.norm.mul_const (tsum u)
  · exact Filter.Eventually.of_forall fun t ht =>
      ((hu.of_norm_bounded fun n =>
        hbound n t (show Set.uIcc A B t from And.intro ht.1.le ht.2)).hasSum.mul_left
          (G t))

/-- The usual equality, with both convergence and limit integrability proved above. -/
theorem integral_mul_tsum
    (hG : IntervalIntegrable G volume A B)
    (hf : forall n, ContinuousOn (f n) (Set.uIcc A B))
    (hu : Summable u)
    (hbound : forall n t, Set.uIcc A B t -> norm (f n t) <= u n) :
    intervalIntegral (fun t => G t * tsum (fun n => f n t)) A B volume =
      tsum (fun n => intervalIntegral (fun t => G t * f n t) A B volume) := by
  exact (hasSum_intervalIntegral_mul hG hf hu hbound).tsum_eq.symm

/-- Absolute convergence of the complex-valued integrated series. -/
theorem summable_norm_intervalIntegral_mul
    (hG : IntervalIntegrable G volume A B)
    (hf : forall n, ContinuousOn (f n) (Set.uIcc A B))
    (hu : Summable u)
    (hbound : forall n t, Set.uIcc A B t -> norm (f n t) <= u n) :
    Summable (fun n => norm (intervalIntegral (fun t => G t * f n t) A B volume)) := by
  exact (hasSum_intervalIntegral_mul hG hf hu hbound).summable.norm

end HardySupport.SeriesInterchange
end
end
