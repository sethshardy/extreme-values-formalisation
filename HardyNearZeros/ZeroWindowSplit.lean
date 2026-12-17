import HardyNearZeros.PaperStatements
import HardySupport.MultiplicityEnumeration
import HardyNearZeros.ZetaRegularParts
import HardySupport.MultiplicitySums
import HardyNearZeros.LandauRightSharp

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ZeroEnumeration -/
section





/-!
# Actual finite zero samples, with analytic multiplicity

The original Revision-5 draft is repaired for Lean/Mathlib 4.24.0.
No RH or GRH hypothesis is needed. The compact-zero input is the local
checked theorem, including compact sets containing the zeta pole.
This constructs finite samples; it asserts no zero-counting asymptotic.
-/
noncomputable section
namespace HardyNearZeros
open Filter
open scoped Topology

@[simp] theorem criticalPoint_re (t : Real) : (criticalPoint t).re = 1 / 2 := by
  simp [criticalPoint]

@[simp] theorem criticalPoint_im (t : Real) : (criticalPoint t).im = t := by
  simp [criticalPoint]

theorem criticalPoint_ne_one (t : Real) : criticalPoint t ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

theorem continuous_criticalPoint : Continuous criticalPoint := by
  unfold criticalPoint
  fun_prop

/-- Finite analytic order everywhere, including the nonzero junk value at one. -/
theorem zeta_analyticOrderAt_ne_top (z : Complex) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  by_cases hz : z = 1
  · subst z
    rw [analyticOrderAt_eq_zero.mpr (Or.inr riemannZeta_one_ne_zero)]
    exact ENat.zero_ne_top
  · exact ZetaLocalMultiplicity.order_ne_top hz

theorem zeta_analyticOrderAt_toNat_pos {z : Complex}
    (hz1 : z ≠ 1) (hz : riemannZeta z = 0) :
    0 < (analyticOrderAt riemannZeta z).toNat :=
  ZetaLocalMultiplicity.multiplicity_pos hz1 hz

theorem zeta_analyticOrderAt_toNat_zero {z : Complex}
    (hz : riemannZeta z ≠ 0) :
    (analyticOrderAt riemannZeta z).toNat = 0 := by
  rw [analyticOrderAt_eq_zero.mpr (Or.inr hz)]
  rfl

/-- The lower endpoint is open, just as in the paper's zero sums. -/
def criticalZeroOrdinates (A B : Real) : Set Real :=
  {t | A < t ∧ t <= B ∧ riemannZeta (criticalPoint t) = 0}

theorem criticalZeroOrdinates_finite (A B : Real) :
    (criticalZeroOrdinates A B).Finite := by
  have hc : IsCompact (criticalPoint '' Set.Icc A B) :=
    isCompact_Icc.image continuous_criticalPoint
  have hf := ZetaGlobalFinite.finite_zeros_on_compact hc
  apply (hf.image Complex.im).subset
  intro t ht
  exact ⟨criticalPoint t,
    ⟨⟨t, ⟨ht.1.le, ht.2.1⟩, rfl⟩, ht.2.2⟩,
    criticalPoint_im t⟩

/-- Construction of the actual sample, including every zero and its full
analytic multiplicity. This does NOT assert the sample is nonempty. -/
theorem exists_completeZeroSample (T : Real) :
    ∃ Z : ZeroSample T, Z.IsComplete := by
  classical
  let S := (criticalZeroOrdinates_finite T (2 * T)).toFinset
  let m := fun t : Real => (analyticOrderAt riemannZeta (criticalPoint t)).toNat
  have hS : forall t, t ∈ S <->
      T < t ∧ t <= 2 * T ∧ riemannZeta (criticalPoint t) = 0 := by
    intro t
    simp [S, criticalZeroOrdinates]
  obtain ⟨n, f, hf, hcount⟩ :=
    HardySupport.exists_finite_multiplicity_enumeration S m
  let Z : ZeroSample T :=
    { size := n
      ordinate := f
      lower := fun j => ((hS _).mp (hf j)).1
      upper := fun j => ((hS _).mp (hf j)).2.1
      isZero := fun j => ((hS _).mp (hf j)).2.2 }
  refine ⟨Z, ?_, ?_⟩
  . intro t ht h2t hz
    have hs : t ∈ S := (hS _).mpr ⟨ht, h2t, hz⟩
    have hc := hcount t
    rw [if_pos hs] at hc
    have hpos : 0 < (Finset.univ.filter (fun j => f j = t)).card := by
      rw [hc]
      exact zeta_analyticOrderAt_toNat_pos (criticalPoint_ne_one t) hz
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  . intro t ht h2t
    change (Finset.univ.filter (fun j => f j = t)).card = m t
    rw [hcount]
    by_cases hz : riemannZeta (criticalPoint t) = 0
    . rw [if_pos ((hS _).mpr ⟨ht, h2t, hz⟩)]
    . have hs : t ∉ S := fun hs => hz ((hS _).mp hs).2.2
      rw [if_neg hs]
      exact (zeta_analyticOrderAt_toNat_zero hz).symm

/-- Open critical strip and the same half-open ordinate window. -/
def nontrivialZerosInWindow (A B : Real) : Set Complex :=
  {z | 0 < z.re ∧ z.re < 1 ∧ A < z.im ∧ z.im <= B ∧ riemannZeta z = 0}

theorem nontrivialZerosInWindow_finite (A B : Real) :
    (nontrivialZerosInWindow A B).Finite := by
  apply (ZetaGlobalFinite.finite_zeros_in_rectangle 0 1 A B).subset
  intro z hz
  exact ⟨⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.1⟩⟩, hz.2.2.2.2⟩

/-- Unconditional construction of a complete nontrivial-zero sample.
Repeated values are deliberately retained, with their analytic orders. -/
theorem exists_completeComplexZeroSample (A B : Real) :
    ∃ Z : ComplexZeroSample A B, Z.IsComplete := by
  classical
  let S := (nontrivialZerosInWindow_finite A B).toFinset
  let m := fun z : Complex => (analyticOrderAt riemannZeta z).toNat
  have hS : forall z, z ∈ S <->
      0 < z.re ∧ z.re < 1 ∧ A < z.im ∧ z.im <= B ∧ riemannZeta z = 0 := by
    intro z
    simp [S, nontrivialZerosInWindow]
  obtain ⟨n, f, hf, hcount⟩ :=
    HardySupport.exists_finite_multiplicity_enumeration S m
  let Z : ComplexZeroSample A B :=
    { size := n
      zero := f
      re_pos := fun j => ((hS _).mp (hf j)).1
      re_lt_one := fun j => ((hS _).mp (hf j)).2.1
      lower := fun j => ((hS _).mp (hf j)).2.2.1
      upper := fun j => ((hS _).mp (hf j)).2.2.2.1
      isZero := fun j => ((hS _).mp (hf j)).2.2.2.2 }
  refine ⟨Z, ?_, ?_⟩
  . intro z h0 h1 hA hB hz
    have hs : z ∈ S := (hS _).mpr ⟨h0, h1, hA, hB, hz⟩
    have hc := hcount z
    rw [if_pos hs] at hc
    have hz1 : z ≠ 1 := by
      intro hz1
      subst z
      norm_num at h1
    have hpos : 0 < (Finset.univ.filter (fun j => f j = z)).card := by
      rw [hc]
      exact zeta_analyticOrderAt_toNat_pos hz1 hz
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  . intro z h0 h1 hA hB
    change (Finset.univ.filter (fun j => f j = z)).card = m z
    rw [hcount]
    by_cases hz : riemannZeta z = 0
    . rw [if_pos ((hS _).mpr ⟨h0, h1, hA, hB, hz⟩)]
    . have hs : z ∉ S := fun hs => hz ((hS _).mp hs).2.2.2.2
      rw [if_neg hs]
      exact (zeta_analyticOrderAt_toNat_zero hz).symm

/-- A chosen actual complete sample, rather than a sample parameter. -/
def canonicalZeroSample (T : Real) : ZeroSample T :=
  Classical.choose (exists_completeZeroSample T)

theorem canonicalZeroSample_complete (T : Real) :
    (canonicalZeroSample T).IsComplete :=
  Classical.choose_spec (exists_completeZeroSample T)

/-- The corresponding actual nontrivial-zero sample, without an RH assumption. -/
def canonicalComplexZeroSample (A B : Real) : ComplexZeroSample A B :=
  Classical.choose (exists_completeComplexZeroSample A B)

theorem canonicalComplexZeroSample_complete (A B : Real) :
    (canonicalComplexZeroSample A B).IsComplete :=
  Classical.choose_spec (exists_completeComplexZeroSample A B)

end HardyNearZeros
end
end

/-! ## HardyNearZeros.ZeroSampleSums -/
section



/-! Replace any complete indexed sample by the actual finite weighted zero sum.

These statements preserve every analytic multiplicity. In particular, the
value of a complete sample sum is independent of its enumeration.
-/
noncomputable section

namespace HardyNearZeros.ZeroSampleSums

def complexZeros (A B : ℝ) : Finset ℂ := (nontrivialZerosInWindow_finite A B).toFinset
def criticalOrdinates (T : ℝ) : Finset ℝ := (criticalZeroOrdinates_finite T (2 * T)).toFinset

theorem mem_complexZeros (A B : ℝ) (z : ℂ) : z ∈ complexZeros A B ↔
    0 < z.re ∧ z.re < 1 ∧ A < z.im ∧ z.im ≤ B ∧ riemannZeta z = 0 := by
  simp [complexZeros, nontrivialZerosInWindow]

theorem mem_criticalOrdinates (T t : ℝ) : t ∈ criticalOrdinates T ↔
    T < t ∧ t ≤ 2 * T ∧ riemannZeta (criticalPoint t) = 0 := by
  simp [criticalOrdinates, criticalZeroOrdinates]

theorem complex_sum {M : Type*} [AddCommMonoid M] {A B : ℝ}
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) (F : ℂ → M) :
    ∑ j, F (Z.zero j) = ∑ z ∈ complexZeros A B, (analyticOrderAt riemannZeta z).toNat • F z := by
  classical
  apply HardySupport.MultiplicitySums.sum_eq_weighted
  · intro j
    exact (mem_complexZeros A B _).2 ⟨Z.re_pos j, Z.re_lt_one j, Z.lower j, Z.upper j, Z.isZero j⟩
  · intro z hz
    obtain ⟨h0, h1, hA, hB, _⟩ := (mem_complexZeros A B z).1 hz
    exact hZ.2 z h0 h1 hA hB

theorem critical_sum {M : Type*} [AddCommMonoid M] {T : ℝ}
    (Z : ZeroSample T) (hZ : Z.IsComplete) (F : ℝ → M) :
    ∑ j, F (Z.ordinate j) =
      ∑ t ∈ criticalOrdinates T, (analyticOrderAt riemannZeta (criticalPoint t)).toNat • F t := by
  classical
  apply HardySupport.MultiplicitySums.sum_eq_weighted
  · intro j
    exact (mem_criticalOrdinates T _).2 ⟨Z.lower j, Z.upper j, Z.isZero j⟩
  · intro t ht
    obtain ⟨hlo, hhi, _⟩ := (mem_criticalOrdinates T t).1 ht
    exact hZ.2 t hlo hhi

theorem complex_sum_independent {M : Type*} [AddCommMonoid M] {A B : ℝ}
    (Z W : ComplexZeroSample A B) (hZ : Z.IsComplete) (hW : W.IsComplete) (F : ℂ → M) :
    ∑ j, F (Z.zero j) = ∑ j, F (W.zero j) := by
  rw [complex_sum Z hZ F, complex_sum W hW F]

theorem critical_sum_independent {M : Type*} [AddCommMonoid M] {T : ℝ}
    (Z W : ZeroSample T) (hZ : Z.IsComplete) (hW : W.IsComplete) (F : ℝ → M) :
    ∑ j, F (Z.ordinate j) = ∑ j, F (W.ordinate j) := by
  rw [critical_sum Z hZ F, critical_sum W hW F]

theorem complex_size {A B : ℝ} (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    Z.size = ∑ z ∈ complexZeros A B, (analyticOrderAt riemannZeta z).toNat := by
  simpa using complex_sum Z hZ (fun _ => (1 : ℕ))

theorem critical_size {T : ℝ} (Z : ZeroSample T) (hZ : Z.IsComplete) :
    Z.size = ∑ t ∈ criticalOrdinates T, (analyticOrderAt riemannZeta (criticalPoint t)).toNat := by
  simpa using critical_sum Z hZ (fun _ => (1 : ℕ))

end HardyNearZeros.ZeroSampleSums
end
end

/-! ## HardyNearZeros.ZeroSampleRectangle -/
section



/-! Identify actual rectangle zero sums with the paper's complete samples.

The contour must avoid zeros and its lower height must be positive. These
are geometric hypotheses, not an assumed Landau--Gonek estimate.
-/
noncomputable section

namespace HardyNearZeros.ZeroSampleRectangle
open HardySupport.RectangleBoundary (boundary closedRect)
open ZetaRectangleFormula ZeroSampleSums LandauRectangleBridge

theorem zeros_eq_complexZeros {a b A B : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A)
    (h1 : (1 : ℂ) ∉ closedRect a b A B)
    (hboundary : ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0) :
    zeros a b A B h1 = complexZeros A B := by
  classical
  ext z
  rw [mem_zeros h1, mem_complexZeros]
  constructor
  · rintro ⟨hrect, hz⟩
    have hstrip := ZetaStripNonvanishing.zero_in_open_strip hz (ne_of_gt (hA.trans_le hrect.2.1))
    have hne : z.im ≠ A := by
      intro he
      exact hboundary z ⟨hrect, Or.inr (Or.inr (Or.inl he))⟩ hz
    exact ⟨hstrip.1, hstrip.2, lt_of_le_of_ne hrect.2.1 hne.symm, hrect.2.2, hz⟩
  · rintro ⟨hlo, hhi, htlo, hthi, hz⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨htlo.le, hthi⟩⟩, hz⟩

theorem weighted_sum_eq {a b A B : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A)
    (h1 : (1 : ℂ) ∉ closedRect a b A B)
    (hboundary : ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) (H : ℂ → ℂ) :
    ∑ z ∈ zeros a b A B h1, ((analyticOrderAt riemannZeta z).toNat : ℂ) * H z =
      ∑ j, H (Z.zero j) := by
  rw [zeros_eq_complexZeros ha hb hA h1 hboundary]
  simpa only [nsmul_eq_mul] using (complex_sum Z hZ H).symm

theorem power_zeroSum_eq {a b A B x : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A)
    (h1 : (1 : ℂ) ∉ closedRect a b A B)
    (hboundary : ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    zeroSum x a b A B h1 = ∑ j, (x : ℂ) ^ Z.zero j :=
  weighted_sum_eq ha hb hA h1 hboundary Z hZ (fun z => (x : ℂ) ^ z)

/-- The existing sharp right-edge bound now applies to the original sample type. -/
theorem exists_sample_error_bound : ∃ C : ℝ, 0 < C ∧ ∀ x a A B : ℝ,
    1 < x → a ≤ 0 → 0 < A → A ≤ B →
    ∀ Z : ComplexZeroSample A B, Z.IsComplete →
    (∀ z ∈ boundary a (LandauCoefficientMass.abscissa x) A B, riemannZeta z ≠ 0) →
    ‖(∑ j, (x : ℂ) ^ Z.zero j) +
      ((((B - A) / (2 * Real.pi)) * realVonMangoldt x : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (C * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
          128 * Real.log x * min (B - A) (x / otherPrimePowerDistance x)) +
            ‖otherSides x a (LandauCoefficientMass.abscissa x) A B‖ := by
  obtain ⟨C, hC, hbound⟩ := LandauRightSharp.exists_rectangle_error_bound
  refine ⟨C, hC, ?_⟩
  intro x a A B hx ha hA hAB Z hZ hboundary
  have hb := LandauCoefficientMass.abscissa_gt_one hx
  have h1 : (1 : ℂ) ∉ closedRect a (LandauCoefficientMass.abscissa x) A B :=
    ZetaFiniteContours.one_not_mem_of_positive_height hA
  have hh := hbound x a A B hx (by linarith) hAB h1 hboundary
  rw [power_zeroSum_eq ha hb.le hA h1 hboundary Z hZ] at hh
  simpa only [realVonMangoldt, otherPrimePowerDistance,
    HardySupport.PrimePowerDistance.otherPrimePowers] using hh

end HardyNearZeros.ZeroSampleRectangle
end
end

/-! ## HardyNearZeros.ZeroWindowSplit -/
section


/-! Half-open window splitting and the elementary size of a fixed low zero sum. -/
noncomputable section

namespace HardyNearZeros.ZeroWindowSplit
open ZeroSampleSums

theorem complexZeros_union {A B C : ℝ} (hAB : A ≤ B) (hBC : B ≤ C) :
    complexZeros A C = complexZeros A B ∪ complexZeros B C := by
  classical
  ext z
  simp only [Finset.mem_union, mem_complexZeros]
  constructor
  · rintro ⟨h0, h1, hlo, hhi, hz⟩
    by_cases hmid : z.im ≤ B
    · exact Or.inl ⟨h0, h1, hlo, hmid, hz⟩
    · exact Or.inr ⟨h0, h1, lt_of_not_ge hmid, hhi, hz⟩
  · rintro (⟨h0, h1, hlo, hhi, hz⟩ | ⟨h0, h1, hlo, hhi, hz⟩)
    · exact ⟨h0, h1, hlo, hhi.trans hBC, hz⟩
    · exact ⟨h0, h1, lt_of_le_of_lt hAB hlo, hhi, hz⟩

theorem complexZeros_disjoint (A B C : ℝ) : Disjoint (complexZeros A B) (complexZeros B C) := by
  classical
  apply Finset.disjoint_left.2
  intro z hz1 hz2
  have h1 := (mem_complexZeros A B z).1 hz1
  have h2 := (mem_complexZeros B C z).1 hz2
  linarith [h1.2.2.2.1, h2.2.2.1]

theorem weighted_sum_split {M : Type*} [AddCommMonoid M] {A B C : ℝ}
    (hAB : A ≤ B) (hBC : B ≤ C) (F : ℂ → M) :
    (∑ z ∈ complexZeros A C, (analyticOrderAt riemannZeta z).toNat • F z) =
      (∑ z ∈ complexZeros A B, (analyticOrderAt riemannZeta z).toNat • F z) +
      (∑ z ∈ complexZeros B C, (analyticOrderAt riemannZeta z).toNat • F z) := by
  rw [complexZeros_union hAB hBC, Finset.sum_union (complexZeros_disjoint A B C)]

theorem sample_sum_split {M : Type*} [AddCommMonoid M] {A B C : ℝ}
    (hAB : A ≤ B) (hBC : B ≤ C)
    (Z : ComplexZeroSample A C) (hZ : Z.IsComplete)
    (U : ComplexZeroSample A B) (hU : U.IsComplete)
    (V : ComplexZeroSample B C) (hV : V.IsComplete) (F : ℂ → M) :
    (∑ j, F (Z.zero j)) = (∑ j, F (U.zero j)) + (∑ j, F (V.zero j)) := by
  rw [complex_sum Z hZ, complex_sum U hU, complex_sum V hV]
  exact weighted_sum_split hAB hBC F

theorem norm_power_sum_le {A B x : ℝ} (hx : 1 < x) (Z : ComplexZeroSample A B) :
    ‖∑ j, (x : ℂ) ^ Z.zero j‖ ≤ (Z.size : ℝ) * x := by
  calc
    _ ≤ ∑ j, ‖(x : ℂ) ^ Z.zero j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin Z.size, x := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
      exact (Real.rpow_le_rpow_of_exponent_le hx.le (Z.re_lt_one j).le).trans_eq (Real.rpow_one x)
    _ = _ := by simp

theorem realVonMangoldt_nonneg (x : ℝ) : 0 ≤ realVonMangoldt x := by
  classical
  unfold realVonMangoldt
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem realVonMangoldt_le_log {x : ℝ} (hx : 1 < x) : realVonMangoldt x ≤ Real.log x := by
  classical
  unfold realVonMangoldt
  split_ifs with h
  · simpa only [← h] using (ArithmeticFunction.vonMangoldt_le_log (n := Nat.floor x))
  · exact (Real.log_pos hx).le

end HardyNearZeros.ZeroWindowSplit
end
end
