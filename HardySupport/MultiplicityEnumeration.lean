import HardySupport.PrimePowerDistance
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.FiniteHeightGap -/
section


/-! Quantitative avoidance of finitely many real heights.

The radius is explicit in the number of forbidden heights; no asymptotic
bound on that number is assumed or inferred.
-/
noncomputable section

namespace HardySupport.FiniteHeightGap

def radius (F : Finset ℝ) (u v : ℝ) : ℝ := (v - u) / (4 * ((F.card : ℝ) + 1))

theorem radius_pos (F : Finset ℝ) {u v : ℝ} (huv : u < v) : 0 < radius F u v := by
  unfold radius
  exact div_pos (sub_pos.2 huv) (by positivity)

theorem exists_gap (F : Finset ℝ) {u v : ℝ} (huv : u < v) :
    ∃ t : ℝ, u + radius F u v ≤ t ∧ t ≤ v - radius F u v ∧
      ∀ γ ∈ F, radius F u v ≤ |t - γ| := by
  classical
  let step : ℝ := (v - u) / ((F.card : ℝ) + 1)
  have hs : 0 < step := by dsimp [step]; exact div_pos (sub_pos.2 huv) (by positivity)
  have hstep : step * ((F.card : ℝ) + 1) = v - u := by
    dsimp [step]
    exact div_mul_cancel₀ _ (by positivity)
  have hr : radius F u v = step / 4 := by
    unfold radius
    dsimp [step]
    field_simp
    <;> ring
  rw [hr]
  let point : Fin (F.card + 1) → ℝ := fun j => u + ((j.val : ℝ) + 1 / 2) * step
  have hpoint : ∀ j, u + step / 4 ≤ point j ∧ point j ≤ v - step / 4 := by
    intro j
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hjhi : (j.val : ℝ) ≤ F.card := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    dsimp [point]
    constructor
    · nlinarith [mul_nonneg hs.le hj0]
    · nlinarith [mul_le_mul_of_nonneg_right hjhi hs.le]
  by_contra hnone
  have hbad : ∀ j : Fin (F.card + 1), ∃ γ ∈ F, |point j - γ| < step / 4 := by
    intro j
    by_contra hj
    apply hnone
    refine ⟨point j, (hpoint j).1, (hpoint j).2, ?_⟩
    intro γ hγ
    by_contra hclose
    exact hj ⟨γ, hγ, lt_of_not_ge hclose⟩
  choose g hg hdist using hbad
  let assign : Fin (F.card + 1) → {γ : ℝ // γ ∈ F} := fun j => ⟨g j, hg j⟩
  have hinj : Function.Injective assign := by
    intro j k he
    by_contra hjk
    have hval : g j = g k := congrArg Subtype.val he
    have hjval : (j.val : ℝ) ≠ (k.val : ℝ) := by
      intro hh
      apply hjk
      exact Fin.ext (by exact_mod_cast hh)
    have hsep := PrimePowerDistance.rational_integer_separation j.val 1 k.val
      (by norm_num) (by simpa using hjval)
    simp only [Nat.cast_one, div_one, Real.dist_eq] at hsep
    have hdiff : |point j - point k| = step * |(j.val : ℝ) - k.val| := by
      have heq : point j - point k = step * ((j.val : ℝ) - k.val) := by dsimp [point]; ring
      rw [heq, abs_mul, abs_of_pos hs]
    have hgrid : step ≤ |point j - point k| := by
      rw [hdiff]
      nlinarith [mul_le_mul_of_nonneg_left hsep hs.le]
    have htri : |point j - point k| ≤ |point j - g j| + |point k - g k| := by
      have hh := abs_sub_le (point j) (g j) (point k)
      simpa only [hval, abs_sub_comm (g k) (point k)] using hh
    linarith [hdist j, hdist k]
  have hc := Fintype.card_le_of_injective assign hinj
  have hh : F.card + 1 ≤ F.card := by simpa using hc
  omega

end HardySupport.FiniteHeightGap
end
end

/-! ## HardySupport.MultiplicityEnumeration -/
section


/-!
# Enumerating a finite set with prescribed multiplicities

Revision-5 construction checked in the zero-window continuation on Lean 4.24.0.
See scripts/verify_zero_windows.py and its saved compiler/axiom evidence.
The construction uses an actual sigma type of copies, not an assumed list.
Zero multiplicities and the empty index set are allowed.
-/
noncomputable section
namespace HardySupport

/-- A finite set can be listed with any prescribed natural multiplicities.
Every list value belongs to s, and its fiber has exactly the requested size. -/
theorem exists_finite_multiplicity_enumeration {alpha : Type*} [DecidableEq alpha]
    (s : Finset alpha) (m : alpha -> Nat) :
    ∃ n : Nat, ∃ f : Fin n -> alpha,
      (forall j, f j ∈ s) ∧
      (forall x, (Finset.univ.filter (fun j => f j = x)).card =
        if x ∈ s then m x else 0) := by
  classical
  -- A copy is a point together with one of its multiplicity indices.
  let Copies := Sigma (fun a : {a : alpha // a ∈ s} => Fin (m a.val))
  let e : Copies ≃ Fin (Fintype.card Copies) := Fintype.equivFin Copies
  let f : Fin (Fintype.card Copies) -> alpha := fun j => (e.symm j).1.val
  have hf : forall j, f j ∈ s := fun j => (e.symm j).1.property
  refine ⟨Fintype.card Copies, f, hf, ?_⟩
  intro x
  by_cases hx : x ∈ s
  . rw [if_pos hx]
    let e1 : {j : Fin (Fintype.card Copies) // f j = x} ≃
        {a : Copies // a.1.val = x} :=
      { toFun := fun j => ⟨e.symm j.val, j.property⟩
        invFun := fun a => ⟨e a.val, by simpa [f] using a.property⟩
        left_inv := by intro j; apply Subtype.ext; simp
        right_inv := by intro a; apply Subtype.ext; simp }
    let e2 : {a : Copies // a.1.val = x} ≃ Fin (m x) :=
      { toFun := fun a => ⟨a.val.2.val, by
          have h := a.val.2.isLt
          simpa only [a.property] using h⟩
        invFun := fun k => ⟨⟨ ⟨x, hx⟩, k ⟩, rfl⟩
        left_inv := by
          rintro ⟨ ⟨ ⟨a, ha⟩, k ⟩, h ⟩
          cases h
          rfl
        right_inv := by intro k; rfl }
    calc
      (Finset.univ.filter (fun j => f j = x)).card =
          Fintype.card {j : Fin (Fintype.card Copies) // f j = x} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin (m x)) := Fintype.card_congr (e1.trans e2)
      _ = m x := Fintype.card_fin _
  . rw [if_neg hx]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have heq := (Finset.mem_filter.mp hj).2
    exact hx (heq ▸ hf j)

end HardySupport
end
end
