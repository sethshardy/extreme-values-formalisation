import HardyNearZeros.AFEPoissonCoefficients
import HardyNearZeros.PaperStatements

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.AFEPoissonPairs -/
section


/-! Two integrations by parts identify each paired oscillatory tail with
the absolutely convergent Euler--Maclaurin Fourier remainder. -/
noncomputable section
namespace HardyNearZeros.AFEPoissonPairs
open Set Complex MeasureTheory AFEOscillatoryTails AFEPoissonCoefficients
open HardySupport.PeriodicBernoulli

theorem modulation_frequency (n : ℤ) (u : ℝ) :
    modulation (2 * Real.pi * n) u = wave n u := by
  rw [modulation_eq]
  unfold wave
  congr 1
  push_cast
  ring

theorem kernel_integer (s : ℂ) (n : ℤ) (N : ℕ) :
    kernel s (2 * Real.pi * n) N = (N : ℂ) ^ (-s) := by
  unfold kernel
  rw [AFEPairedFrequency.modulation_integer, mul_one, Complex.ofReal_natCast]

theorem integral_frequency (s : ℂ) (a : ℝ) (n : ℤ) :
    (∫ u in Ioi a, kernel (s + 2) (2 * Real.pi * n) u) =
      ∫ u in Ioi a, wave n u * (u : ℂ) ^ (-(s + 2)) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by
    dsimp only [kernel]
    rw [modulation_frequency, mul_comm])

theorem paired_second_parts {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N)
    {n : ℤ} (hn : n ≠ 0) :
    tail s (2 * Real.pi * n) N + tail s (-(2 * Real.pi * n)) N =
      s * (N : ℂ) ^ (-(s + 1)) * coefficient n -
        s * (s + 1) / 2 * (remainderTerm s N n + remainderTerm s N (-n)) := by
  rw [AFEPairedFrequency.integer_paired_shift hs hN hn]
  unfold tail
  rw [show s + 1 + 1 = s + 2 by ring]
  rw [show -(2 * Real.pi * (n : ℝ)) = 2 * Real.pi * (-n : ℤ) by push_cast; ring]
  rw [kernel_integer, kernel_integer, integral_frequency, integral_frequency]
  unfold remainderTerm
  rw [coefficient_neg, coefficient_denominator]
  push_cast
  simp only [mul_neg, div_eq_mul_inv, inv_neg, ← inv_pow]
  ring

end HardyNearZeros.AFEPoissonPairs
end
end

/-! ## HardyNearZeros.AFEZetaPoisson -/
section


/-! Exact Poisson reconstruction of the continued zeta function, using
the explicitly defined conditional oscillatory tails. -/
noncomputable section
namespace HardyNearZeros.AFEZetaPoisson
open Complex AFEPoissonCoefficients AFEPoissonPairs AFEFrequencyExtraction
open HardySupport.PeriodicBernoulli

theorem pair_formula (t : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    AFERemoteFrequencies.pair t N (j + 1) =
      criticalPoint t * (N : ℂ) ^ (-(criticalPoint t + 1)) * coefficient ((j : ℤ) + 1) -
        criticalPoint t * (criticalPoint t + 1) / 2 *
          (remainderTerm (criticalPoint t) N ((j : ℤ) + 1) +
            remainderTerm (criticalPoint t) N (-((j : ℤ) + 1))) := by
  simpa only [AFERemoteFrequencies.pair, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Nat.cast_add, Nat.cast_one] using
    (paired_second_parts (s := criticalPoint t) (by norm_num [criticalPoint]) hN
      (show (j : ℤ) + 1 ≠ 0 by omega))

theorem summable_pairs (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun j : ℕ => AFERemoteFrequencies.pair t N (j + 1)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh := (summable_positive_coefficient.mul_left
    (criticalPoint t * (N : ℂ) ^ (-(criticalPoint t + 1)))).sub
    ((summable_remainder_pairs (s := criticalPoint t) (by norm_num [criticalPoint]) hN0).mul_left
      (criticalPoint t * (criticalPoint t + 1) / 2))
  apply hh.congr
  intro j
  exact (pair_formula t hN j).symm

theorem series_formula (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    pairedSeries t N = criticalPoint t / 12 * (N : ℂ) ^ (-(criticalPoint t + 1)) -
      criticalPoint t * (criticalPoint t + 1) / 2 * AFEEulerFourier.secondRemainder (criticalPoint t) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold pairedSeries
  simp_rw [pair_formula t hN]
  rw [tsum_sub (summable_positive_coefficient.mul_left _)
    ((summable_remainder_pairs (s := criticalPoint t) (by norm_num [criticalPoint]) hN0).mul_left _),
    tsum_mul_left, tsum_mul_left, positive_coefficient_mass,
    paired_remainder_sum (s := criticalPoint t) (by norm_num [criticalPoint]) hN0]
  ring

theorem zeta_identity (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta (criticalPoint t) = firstDirichletPiece N t +
      (N : ℂ) ^ (1 - criticalPoint t) / (criticalPoint t - 1) -
        (N : ℂ) ^ (-criticalPoint t) / 2 + pairedSeries t N := by
  have hs : 0 < (criticalPoint t).re := by norm_num [criticalPoint]
  have hs1 : criticalPoint t ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [criticalPoint] at hh
  rw [series_formula t hN]
  have hh := AFEEulerFourier.natural_cutoff_formula hs hs1 N hN
  dsimp only [firstDirichletPiece]
  linear_combination hh

end HardyNearZeros.AFEZetaPoisson
end
end

/-! ## HardyNearZeros.MovingCutoffs -/
section


/-! Finite cutoff changes used in the paper's approximate-functional-equation
step. These are finite-sum and real-calculus deductions, without admissions. -/
noncomputable section
namespace HardyNearZeros.MovingCutoffs

theorem cutoff_sdiff_card {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hgap : y - x ≤ 1) :
    (positiveIntegersUpTo y \ positiveIntegersUpTo x).card ≤ 1 := by
  classical
  have hfloor : Nat.floor y ≤ Nat.floor x + 1 := by
    have hy := Nat.floor_le (by linarith : 0 ≤ y)
    have hx' := Nat.lt_floor_add_one x
    have hh : (Nat.floor y : ℝ) < ((Nat.floor x + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hh' : Nat.floor y < Nat.floor x + 2 := by exact_mod_cast hh
    omega
  have he : positiveIntegersUpTo y \ positiveIntegersUpTo x = Finset.Ioc (Nat.floor x) (Nat.floor y) := by
    ext n
    simp only [positiveIntegersUpTo, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he, Nat.card_Ioc]
  omega

theorem norm_short_sum_ordered {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hgap : y - x ≤ 1)
    (f : ℕ → ℂ) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    ‖(positiveIntegersUpTo y).sum f - (positiveIntegersUpTo x).sum f‖ ≤ 1 := by
  classical
  have hsub : positiveIntegersUpTo x ⊆ positiveIntegersUpTo y := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact Finset.mem_Icc.2 ⟨h1, h2.trans (Nat.floor_mono hxy)⟩
  rw [← Finset.sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ n ∈ positiveIntegersUpTo y \ positiveIntegersUpTo x, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ positiveIntegersUpTo y \ positiveIntegersUpTo x, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact hf n (Finset.mem_Icc.1 (Finset.mem_sdiff.1 hn).1).1
    _ = ((positiveIntegersUpTo y \ positiveIntegersUpTo x).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast cutoff_sdiff_card hx hxy hgap

theorem norm_short_sum {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hgap : |x - y| ≤ 1)
    (f : ℕ → ℂ) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) :
    ‖(positiveIntegersUpTo x).sum f - (positiveIntegersUpTo y).sum f‖ ≤ 1 := by
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev]
    exact norm_short_sum_ordered hx hxy (by have hh := neg_le_abs (x - y); linarith) f hf
  · exact norm_short_sum_ordered hy hyx ((le_abs_self _).trans hgap) f hf

theorem norm_term_le_one {s : ℂ} (hs : 0 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖1 / (n : ℂ) ^ s‖ ≤ 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
    simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hn0 (y := s)
  rw [norm_div, norm_one, he]
  exact (div_le_one (Real.rpow_pos_of_pos hn0 _)).2 (Real.one_le_rpow hn1 hs)

theorem norm_piece_difference {s : ℂ} (hs : 0 ≤ s.re) {x y : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hgap : |x - y| ≤ 1) :
    ‖(∑ n ∈ positiveIntegersUpTo x, 1 / (n : ℂ) ^ s) -
      (∑ n ∈ positiveIntegersUpTo y, 1 / (n : ℂ) ^ s)‖ ≤ 1 :=
  norm_short_sum hx hy hgap _ (fun _ hn => norm_term_le_one hs hn)

theorem cutoff_lipschitz {u v c : ℝ} (hu : 2 * Real.pi ≤ u) (hv : 2 * Real.pi ≤ v)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    |(u / (2 * Real.pi)) ^ c - (v / (2 * Real.pi)) ^ c| ≤ |u - v| := by
  let f : ℝ → ℝ := fun t => (t / (2 * Real.pi)) ^ c
  let g : ℝ → ℝ := fun t => (1 / (2 * Real.pi)) * c * (t / (2 * Real.pi)) ^ (c - 1)
  have hp : 0 < 2 * Real.pi := by positivity
  have hd : ∀ t ∈ Set.Ici (2 * Real.pi), HasDerivWithinAt f (g t) (Set.Ici (2 * Real.pi)) t := by
    intro t ht
    have hb : 1 ≤ t / (2 * Real.pi) := (le_div_iff₀ hp).2 (by simpa using ht)
    have hh := ((hasDerivAt_id t).div_const (2 * Real.pi)).rpow_const
      (p := c) (Or.inl (by linarith : t / (2 * Real.pi) ≠ 0))
    exact hh.hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ici (2 * Real.pi), ‖g t‖ ≤ 1 := by
    intro t ht
    have hbase : 1 ≤ t / (2 * Real.pi) := (le_div_iff₀ hp).2 (by simpa using ht)
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith : c - 1 ≤ 0)
    have hfrac : 1 / (2 * Real.pi) ≤ (1 : ℝ) :=
      (div_le_one hp).2 (by have hh := Real.pi_gt_three; linarith)
    have hfc : 1 / (2 * Real.pi) * c ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      nlinarith
    have hn : 0 ≤ g t := by dsimp [g]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by simpa [g] using hfc)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici _) hv hu
  simpa only [Real.norm_eq_abs, one_mul] using hh

end HardyNearZeros.MovingCutoffs
end
end
