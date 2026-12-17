import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.AbelUpper -/
section



/-!
# Nonnegative Dirichlet series from prefix-sum bounds

Revision 8 source, repaired for Lean 4.24.0 in the local continuation.
See AuditLocalSupport.lean and scripts/verify_local_support.ps1 for checking.
The finite Abel identity is proved here by induction; a prefix bound is
converted into a weighted bound, and convergence is proved rather than
using the default value of a divergent `tsum`.
-/

noncomputable section
open scoped BigOperators
namespace HardySupport
namespace AbelUpper

def «prefix» (f : Nat -> Real) (n : Nat) : Real :=
  ∑ k ∈ Finset.range n, f k

@[simp] theorem prefix_zero (f : Nat -> Real) : «prefix» f 0 = 0 := by
  simp [«prefix»]

theorem prefix_succ (f : Nat -> Real) (n : Nat) :
    «prefix» f (n + 1) = «prefix» f n + f n := by
  exact Finset.sum_range_succ f n

/-- Finite summation by parts, including n = 0. -/
theorem summation_by_parts (f w : Nat -> Real) (n : Nat) :
    (∑ k ∈ Finset.range n, f k * w k) =
      «prefix» f n * w n +
        ∑ k ∈ Finset.range n,
          «prefix» f (k + 1) * (w k - w (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ k ∈ Finset.range n, f k * w k) + f n * w n :=
        Finset.sum_range_succ _ _
      _ = («prefix» f n * w n +
          ∑ k ∈ Finset.range n,
            «prefix» f (k + 1) * (w k - w (k + 1))) + f n * w n := by rw [ih]
      _ = _ := by
        rw [Finset.sum_range_succ, prefix_succ]
        ring

/-- Prefix comparison against a nonnegative decreasing weight. -/
theorem weighted_prefix_le (f g w : Nat -> Real)
    (hprefix : ∀ n, «prefix» f n <= «prefix» g n)
    (hw : ∀ n, 0 <= w n) (hmono : Antitone w) (n : Nat) :
    (∑ k ∈ Finset.range n, f k * w k) <=
      ∑ k ∈ Finset.range n, g k * w k := by
  rw [summation_by_parts f w n, summation_by_parts g w n]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hprefix n) (hw n)
  · apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hprefix (k + 1))
      (sub_nonneg.mpr (hmono (Nat.le_succ k)))

/-- Nonnegative coefficients of average at most C are dominated, after
multiplication by a decreasing weight, by C times the weight sum. -/
theorem weighted_prefix_le_const (f w : Nat -> Real) (C : Real)
    (hprefix : ∀ n, «prefix» f n <= C * (n : Real))
    (hw : ∀ n, 0 <= w n) (hmono : Antitone w) (n : Nat) :
    (∑ k ∈ Finset.range n, f k * w k) <=
      C * ∑ k ∈ Finset.range n, w k := by
  have h := weighted_prefix_le f (fun _ => C) w
    (fun n => by simpa [«prefix», mul_comm] using hprefix n) hw hmono n
  simpa only [Finset.mul_sum] using h

/-- This assertion includes summability. It cannot be made true by assigning
zero to a divergent total sum. -/
theorem summable_and_tsum_le (f w : Nat -> Real) (C : Real)
    (hC : 0 <= C) (hf : ∀ n, 0 <= f n)
    (hprefix : ∀ n, «prefix» f n <= C * (n : Real))
    (hw : ∀ n, 0 <= w n) (hmono : Antitone w) (hws : Summable w) :
    Summable (fun n => f n * w n) ∧
      (∑' n, f n * w n) <= C * ∑' n, w n := by
  have hnonneg : ∀ n, 0 <= f n * w n := fun n => mul_nonneg (hf n) (hw n)
  have hbound : ∀ n, (∑ k ∈ Finset.range n, f k * w k) <=
      C * ∑' k, w k := by
    intro n
    exact (weighted_prefix_le_const f w C hprefix hw hmono n).trans
      (mul_le_mul_of_nonneg_left
        (hws.sum_le_tsum (Finset.range n) (fun k _ => hw k)) hC)
  exact ⟨summable_of_sum_range_le hnonneg hbound,
    Real.tsum_le_of_sum_range_le hnonneg hbound⟩

end AbelUpper
end HardySupport
end
end

/-! ## HardySupport.AbelLower -/
section


/-!
# Finite lower partial-summation bound with an explicit prefix defect

Revision 11 source, repaired for Lean 4.24.0 in the local continuation.
See AuditLocalSupport.lean and scripts/verify_local_support.ps1 for checking.
A bounded defect in a lower prefix estimate costs only D*w(0) after
multiplication by a nonnegative decreasing weight. No asymptotic input.
-/
noncomputable section
namespace HardySupport
namespace AbelLower
open AbelUpper

/-- Adding an impulse at index zero removes a bounded prefix defect. -/
theorem prefix_impulse (f : Nat -> Real) (D : Real) (n : Nat) :
    «prefix» (fun k => f k + if k = 0 then D else 0) n =
      «prefix» f n + if n = 0 then 0 else D := by
  cases n with
  | zero => simp [«prefix»]
  | succ n => simp [«prefix», Finset.sum_add_distrib]

/-- An explicit finite lower bound. All hypotheses are about finite prefixes;
there is no assumed asymptotic theorem or convergence statement. -/
theorem weighted_prefix_ge_sub (f w : Nat -> Real) (a D : Real)
    (hD : 0 <= D)
    (hp : forall n : Nat, a * (n : Real) - D <= «prefix» f n)
    (hw : forall n, 0 <= w n) (hm : Antitone w) (n : Nat) :
    a * (Finset.range n).sum w - D * w 0 <=
      (Finset.range n).sum (fun k => f k * w k) := by
  have hc : forall n, «prefix» (fun _ => a) n <=
      «prefix» (fun k => f k + if k = 0 then D else 0) n := by
    intro n
    rw [prefix_impulse]
    cases n with
    | zero => simp [«prefix»]
    | succ n =>
      simp only [Nat.succ_ne_zero, if_false]
      have hb := hp (n + 1)
      simpa [«prefix», mul_comm] using (sub_le_iff_le_add.mp hb)
  have h := weighted_prefix_le (fun _ => a)
    (fun k => f k + if k = 0 then D else 0) w hc hw hm n
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hD (hw 0))
  | succ n =>
    have heq : (Finset.range (n + 1)).sum
        (fun k => (f k + if k = 0 then D else 0) * w k) =
        (Finset.range (n + 1)).sum (fun k => f k * w k) + D * w 0 := by
      simp [add_mul, Finset.sum_add_distrib, ite_mul]
    rw [heq, <- Finset.mul_sum] at h
    linarith

end AbelLower
end HardySupport
end
end
