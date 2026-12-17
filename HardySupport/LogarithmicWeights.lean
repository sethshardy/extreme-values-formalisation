import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.LogProducts -/
section


/-!
# Quantitative logarithmic estimates for finite Euler products

These are elementary inequalities, not assumed prime-sum asymptotics.
The lower bound keeps the leading coefficient 1, needed for the final exponent.
-/

noncomputable section
namespace HardySupport

private theorem log_one_add_upper {x : Real} (hx : 0 <= x) :
    Real.log (1 + x) <= x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  linarith

private theorem log_one_add_lower {x : Real} (hx : 0 <= x) :
    x - x ^ 2 <= Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [ne_of_gt hpos]
    <;> ring
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [hid] at hlog
  apply le_trans _ hlog
  apply (le_div_iff₀ hpos).2
  nlinarith [mul_nonneg hx (sq_nonneg x)]

/-- A local gain bound, with every loss displayed. -/
theorem local_log_gain_bounds {a b : Real} (ha : 0 <= a) (hb : 0 <= b) :
    b - (a * b + b ^ 2) <= Real.log ((1 + a + b) / (1 + a)) ∧
    Real.log ((1 + a + b) / (1 + a)) <= b := by
  have hden : 0 < 1 + a := by linarith
  have hu0 : 0 <= b / (1 + a) := div_nonneg hb hden.le
  have hu : b / (1 + a) <= b := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg ha hb]
  have hlu : b - a * b <= b / (1 + a) := by
    apply (le_div_iff₀ hden).2
    nlinarith [mul_nonneg (sq_nonneg a) hb]
  have husq : (b / (1 + a)) ^ 2 <= b ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hb hu0)]
  have hid : (1 + a + b) / (1 + a) = 1 + b / (1 + a) := by
    field_simp [ne_of_gt hden]
    <;> ring
  rw [hid]
  constructor
  · have hl := log_one_add_lower hu0
    linarith
  · exact (log_one_add_upper hu0).trans hu

/-- Logarithm of a positive finite product, with positivity explicit. -/
theorem log_prod_pos {I : Type*} (s : Finset I) (f : I -> Real)
    (hf : forall i, i ∈ s -> 0 < f i) :
    Real.log (s.prod f) = s.sum (fun i => Real.log (f i)) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro hf; simp
  | @insert i s hi ih =>
    intro hf
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : forall j, j ∈ s -> 0 < f j :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Real.log_mul (ne_of_gt hfi) (ne_of_gt (Finset.prod_pos hfs)), ih hfs]

/-- First-order Euler-product gain with an explicit quadratic loss. -/
theorem log_gain_product_bounds {I : Type*} (s : Finset I) (a b : I -> Real)
    (ha : forall i, i ∈ s -> 0 <= a i)
    (hb : forall i, i ∈ s -> 0 <= b i) :
    s.sum b - s.sum (fun i => a i * b i + (b i) ^ 2) <=
      Real.log (s.prod (fun i => 1 + a i + b i) / s.prod (fun i => 1 + a i)) ∧
    Real.log (s.prod (fun i => 1 + a i + b i) / s.prod (fun i => 1 + a i)) <=
      s.sum b := by
  have hratio : Real.log
      (s.prod (fun i => 1 + a i + b i) / s.prod (fun i => 1 + a i)) =
      s.sum (fun i => Real.log ((1 + a i + b i) / (1 + a i))) := by
    rw [<- Finset.prod_div_distrib]
    apply log_prod_pos
    intro i hi
    exact div_pos (by linarith [ha i hi, hb i hi]) (by linarith [ha i hi])
  rw [hratio]
  constructor
  · have h := Finset.sum_le_sum (fun i hi => (local_log_gain_bounds (ha i hi) (hb i hi)).1)
    simpa only [Finset.sum_sub_distrib] using h
  · exact Finset.sum_le_sum (fun i hi => (local_log_gain_bounds (ha i hi) (hb i hi)).2)

/-- Small local coefficients turn the previous loss into a relative error. -/
theorem log_gain_product_lower_of_small {I : Type*} (s : Finset I)
    (a b : I -> Real) {eta : Real}
    (ha : forall i, i ∈ s -> 0 <= a i)
    (hb : forall i, i ∈ s -> 0 <= b i)
    (ha_small : forall i, i ∈ s -> a i <= eta)
    (hb_small : forall i, i ∈ s -> b i <= eta) :
    (1 - 2 * eta) * s.sum b <=
      Real.log (s.prod (fun i => 1 + a i + b i) / s.prod (fun i => 1 + a i)) := by
  have hloss : s.sum (fun i => a i * b i + (b i) ^ 2) <= 2 * eta * s.sum b := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h1 := mul_le_mul_of_nonneg_right (ha_small i hi) (hb i hi)
    have h2 := mul_le_mul_of_nonneg_right (hb_small i hi) (hb i hi)
    nlinarith
  have h := (log_gain_product_bounds s a b ha hb).1
  nlinarith

/-- Elementary exponential product comparison. No asymptotic estimate occurs. -/
theorem gain_product_ratio_le_exp {I : Type*} (s : Finset I) (a b : I -> Real)
    (ha : forall i, i ∈ s -> 0 <= a i)
    (hb : forall i, i ∈ s -> 0 <= b i) :
    s.prod (fun i => 1 + a i + b i) / s.prod (fun i => 1 + a i) <=
      Real.exp (s.sum b) := by
  have hp : 0 < s.prod (fun i => 1 + a i + b i) / s.prod (fun i => 1 + a i) := by
    apply div_pos
    · exact Finset.prod_pos (fun i hi => by linarith [ha i hi, hb i hi])
    · exact Finset.prod_pos (fun i hi => by linarith [ha i hi])
  exact (Real.log_le_iff_le_exp hp).1 (log_gain_product_bounds s a b ha hb).2

/-- Rankin's weighted Euler product divided by its unweighted product.
The exponent on the right is explicit. Proving it tends to minus infinity
for the chosen resonator is a separate number-theoretic task. -/
theorem rankin_product_ratio_le_exp {I : Type*} (s : Finset I)
    (a p : I -> Real) {X sigma : Real}
    (ha : forall i, i ∈ s -> 0 <= a i)
    (hp : forall i, i ∈ s -> 1 <= p i)
    (hX : 0 < X) (hsigma : 0 <= sigma) :
    X ^ (-sigma) * s.prod (fun i => 1 + a i * (p i) ^ sigma) /
      s.prod (fun i => 1 + a i) <=
    Real.exp (-sigma * Real.log X + s.sum (fun i => a i * ((p i) ^ sigma - 1))) := by
  have hshift : forall i, i ∈ s -> 0 <= a i * ((p i) ^ sigma - 1) := by
    intro i hi
    apply mul_nonneg (ha i hi)
    have h := Real.rpow_le_rpow (by norm_num : (0 : Real) <= 1) (hp i hi) hsigma
    simpa using sub_nonneg.mpr (show 1 <= (p i) ^ sigma by simpa using h)
  have hprod : s.prod (fun i => 1 + a i + a i * ((p i) ^ sigma - 1)) =
      s.prod (fun i => 1 + a i * (p i) ^ sigma) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  have h := gain_product_ratio_le_exp s a
    (fun i => a i * ((p i) ^ sigma - 1)) ha hshift
  rw [hprod] at h
  calc
    X ^ (-sigma) * s.prod (fun i => 1 + a i * (p i) ^ sigma) /
        s.prod (fun i => 1 + a i) =
      X ^ (-sigma) * (s.prod (fun i => 1 + a i * (p i) ^ sigma) /
        s.prod (fun i => 1 + a i)) := by ring
    _ <= X ^ (-sigma) * Real.exp (s.sum (fun i => a i * ((p i) ^ sigma - 1))) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hX.le _)
    _ = Real.exp (-sigma * Real.log X + s.sum (fun i => a i * ((p i) ^ sigma - 1))) := by
      rw [Real.rpow_def_of_pos hX, <- Real.exp_add]
      congr 1 <;> ring

end HardySupport
end
end

/-! ## HardySupport.LogarithmicWeights -/
section




/-!
# Elementary discrete logarithmic weights

Revision 11 source, repaired for Lean 4.24.0 in the local continuation.
See AuditLocalSupport.lean and scripts/verify_local_support.ps1 for checking.
The monotonically decreasing weight
(1 + log x)/x avoids the change of monotonicity of log x/x near e.
Only elementary real calculus is used.
-/
noncomputable section
open MeasureTheory
namespace HardySupport
namespace LogarithmicWeights

def weight (x : Real) : Real := (1 + Real.log x) / x

def primitive (x : Real) : Real := Real.log x + (Real.log x) ^ 2 / 2

theorem hasDerivAt_weight {x : Real} (hx : x ≠ 0) :
    HasDerivAt weight (-Real.log x / x ^ 2) x := by
  have h := ((Real.hasDerivAt_log hx).const_add 1).div (hasDerivAt_id x) hx
  convert h using 1 <;> dsimp [weight]
  field_simp [hx]
  <;> ring

theorem hasDerivAt_primitive {x : Real} (hx : x ≠ 0) :
    HasDerivAt primitive (weight x) x := by
  have h := (Real.hasDerivAt_log hx).add
    (((Real.hasDerivAt_log hx).pow 2).div_const 2)
  convert h using 1 <;> dsimp [primitive, weight]
  field_simp [hx]
  <;> ring

theorem weight_continuousOn : ContinuousOn weight (Set.Ici 1) := by
  intro x hx
  have hx1 : 1 ≤ x := hx
  exact (hasDerivAt_weight (ne_of_gt (by linarith : 0 < x))).continuousAt.continuousWithinAt

theorem weight_antitoneOn : AntitoneOn weight (Set.Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1) weight_continuousOn
  · intro x hx
    have hx1 : 1 <= x := interior_subset hx
    exact (hasDerivAt_weight (ne_of_gt (by linarith : 0 < x))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx1 : 1 <= x := interior_subset hx
    rw [(hasDerivAt_weight (ne_of_gt (by linarith : 0 < x))).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hx1))
      (sq_nonneg x)

theorem weight_nonneg {x : Real} (hx : 1 <= x) : 0 <= weight x := by
  exact div_nonneg (by linarith [Real.log_nonneg hx]) (by linarith)

theorem weight_nat_antitone : Antitone (fun k : Nat => weight ((k : Real) + 1)) := by
  intro m n hmn
  exact weight_antitoneOn (by simp) (by simp) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- The exact integral behind the discrete lower bound. -/
theorem integral_weight {b : Real} (hb : 1 <= b) :
    (∫ x in (1 : Real)..b, weight x) = primitive b := by
  have hi : IntervalIntegrable weight volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    exact weight_continuousOn.mono (fun _ hx => hx.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive) (f' := weight)
    (fun x hx => hasDerivAt_primitive (ne_of_gt (by
      rw [Set.uIcc_of_le hb] at hx
      linarith [hx.1] : 0 < x))) hi
  simpa [primitive] using h

/-- Sum over 1,...,n dominates log(n+1) + log(n+1)^2/2. -/
theorem primitive_le_weight_sum (n : Nat) :
    primitive ((n : Real) + 1) <=
      (Finset.range n).sum (fun k => weight ((k : Real) + 1)) := by
  have ha : AntitoneOn weight (Set.Icc (1 : Real) (1 + (n : Real))) :=
    weight_antitoneOn.mono (fun _ hx => hx.1)
  have h := ha.integral_le_sum
  rw [integral_weight (by simp)] at h
  simpa only [add_comm] using h

/-- A convenient positive-index harmonic bound, including n=0. -/
theorem reciprocal_sum_le (n : Nat) :
    (Finset.range n).sum (fun k => 1 / ((k : Real) + 1)) <=
      1 + Real.log ((n : Real) + 1) := by
  have heq : (Finset.range n).sum (fun k => 1 / ((k : Real) + 1)) =
      (harmonic n : Real) := by
    simp only [harmonic]
    push_cast
    simp [one_div, Nat.cast_add, Nat.cast_one]
  rw [heq]
  by_cases hn : n = 0
  · subst n
    norm_num [harmonic]
  · have hn0 : 0 < (n : Real) := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (harmonic_le_one_add_log n).trans
      (add_le_add_left (Real.log_le_log hn0 (by linarith)) 1)

end LogarithmicWeights
end HardySupport
end
end
