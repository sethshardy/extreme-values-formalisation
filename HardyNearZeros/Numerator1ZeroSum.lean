import HardyNearZeros.ZeroWindowSplit

/-! Exact finite zero-sum forms of the actual first numerator.

The RH step turns a complete critical-line sample into a complete sample of
all nontrivial zeros in the same window. No numerator approximation or
Landau--Gonek estimate is assumed or concluded.
-/
noncomputable section

namespace HardyNearZeros.Numerator1ZeroSum
open ZeroSampleSums

theorem criticalPoint_eq_of_RH (hRH : RiemannHypothesis) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1) (hz : riemannZeta z = 0) : criticalPoint z.im = z := by
  have htriv : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    have hr : z.re = -2 * ((n : ℝ) + 1) := by simpa using congrArg Complex.re he
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hz1 : z ≠ 1 := by intro he; simp [he] at h1
  have hr := hRH z hz htriv hz1
  apply Complex.ext
  · simpa using hr.symm
  · simp

def toComplex {T : ℝ} (Z : ZeroSample T) : ComplexZeroSample T (2 * T) where
  size := Z.size
  zero := fun j => criticalPoint (Z.ordinate j)
  re_pos := fun j => by simp
  re_lt_one := fun j => by rw [criticalPoint_re]; norm_num
  lower := fun j => by simpa using Z.lower j
  upper := fun j => by simpa using Z.upper j
  isZero := Z.isZero

theorem toComplex_complete (hRH : RiemannHypothesis) {T : ℝ}
    (Z : ZeroSample T) (hZ : Z.IsComplete) : (toComplex Z).IsComplete := by
  classical
  constructor
  · intro z h0 h1 hlo hhi hz
    have he := criticalPoint_eq_of_RH hRH h0 h1 hz
    obtain ⟨j, hj⟩ := hZ.1 z.im hlo hhi (by rwa [he])
    refine ⟨j, ?_⟩
    change criticalPoint (Z.ordinate j) = z
    rw [hj, he]
  · intro z h0 h1 hlo hhi
    by_cases hz : riemannZeta z = 0
    · have he := criticalPoint_eq_of_RH hRH h0 h1 hz
      have hf : (Finset.univ.filter (fun j => (toComplex Z).zero j = z)) =
          (Finset.univ.filter (fun j => Z.ordinate j = z.im)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          simpa [toComplex] using congrArg Complex.im hj
        · intro hj
          change criticalPoint (Z.ordinate j) = z
          rw [hj, he]
      rw [hf, hZ.2 z.im hlo hhi, he]
    · have hf : (Finset.univ.filter (fun j => (toComplex Z).zero j = z)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro j hj
        have he := (Finset.mem_filter.1 hj).2
        have hjz : riemannZeta ((toComplex Z).zero j) = 0 := Z.isZero j
        exact hz (he ▸ hjz)
      rw [hf, Finset.card_empty, zeta_analyticOrderAt_toNat_zero hz]

theorem firstNumerator_eq_critical_sum {T : ℝ} (Z : ZeroSample T) (hZ : Z.IsComplete)
    (N c δ : ℝ) : firstNumerator Z N c δ =
      ∑ t ∈ criticalOrdinates T, ((analyticOrderAt riemannZeta (criticalPoint t)).toNat : ℂ) *
        ((‖resonator N (t + δ)‖ ^ 2 : ℝ) : ℂ) *
          firstDirichletPiece ((t / (2 * Real.pi)) ^ c) (t + δ) := by
  have hh := critical_sum Z hZ (fun t =>
    ((‖resonator N (t + δ)‖ ^ 2 : ℝ) : ℂ) *
      firstDirichletPiece ((t / (2 * Real.pi)) ^ c) (t + δ))
  simpa only [firstNumerator, ZeroSample.weight, nsmul_eq_mul, mul_assoc] using hh

theorem firstNumerator_eq_complex_sum (hRH : RiemannHypothesis) {T : ℝ}
    (Z : ZeroSample T) (hZ : Z.IsComplete) (N c δ : ℝ) : firstNumerator Z N c δ =
      ∑ z ∈ complexZeros T (2 * T), ((analyticOrderAt riemannZeta z).toNat : ℂ) *
        ((‖resonator N (z.im + δ)‖ ^ 2 : ℝ) : ℂ) *
          firstDirichletPiece ((z.im / (2 * Real.pi)) ^ c) (z.im + δ) := by
  have hh := complex_sum (toComplex Z) (toComplex_complete hRH Z hZ) (fun z =>
    ((‖resonator N (z.im + δ)‖ ^ 2 : ℝ) : ℂ) *
      firstDirichletPiece ((z.im / (2 * Real.pi)) ^ c) (z.im + δ))
  simpa only [toComplex, criticalPoint_im, firstNumerator, ZeroSample.weight,
    nsmul_eq_mul, mul_assoc] using hh

end HardyNearZeros.Numerator1ZeroSum
