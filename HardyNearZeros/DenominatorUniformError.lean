import HardyNearZeros.Numerator2FinalError
import HardyNearZeros.ZeroCountAsymptotic
import HardyNearZeros.ResonatorExpansion
import HardyNearZeros.Numerator1BelowIdentity
import HardyNearZeros.Numerator1Ranges

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.DenominatorCompletion -/
section



/-! Exact square-mass completion and its proved relative decay. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace HardyNearZeros.DenominatorCompletion
open Numerator2RankinEuler Numerator2CompletedEuler Numerator2CompletedSupport

theorem weighted_complete (N σ : ℝ) :
    (∑ n ∈ (supportProduct N 1).divisors, (resonatorCoeff N n) ^ 2 * (n : ℝ) ^ σ) =
      ∏ p ∈ resonatorPrimes N, (1 + (primeCoeff N p) ^ 2 * (p : ℝ) ^ σ) := by
  have hh := (squareTwist_multiplicative N σ).prodPrimeFactors_one_add_of_squarefree (support_squarefree N 1)
  change (∏ p ∈ (supportProduct N 1).primeFactors, (1 + (resonatorCoeff N p) ^ 2 * (p : ℝ) ^ σ)) =
    ∑ n ∈ (supportProduct N 1).divisors, (resonatorCoeff N n) ^ 2 * (n : ℝ) ^ σ at hh
  rw [support_primeFactors] at hh
  rw [← hh]
  have hi : Numerator2EulerFactors.indices N 1 = resonatorPrimes N := by
    ext p
    simp only [Numerator2EulerFactors.indices, Finset.mem_filter]
    exact ⟨And.left, fun h => ⟨h, (Finset.mem_filter.mp h).2.not_dvd_one⟩⟩
  rw [hi]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Numerator2ArithmeticKernels.resonatorCoeff_prime N (Finset.mem_filter.mp hp).2]

theorem mass_rankin {N σ : ℝ} (hN : 0 < N) (hσ : 0 ≤ σ) :
    0 ≤ eulerMass N - ZeroCountAsymptotic.truncatedMass N ∧
    eulerMass N - ZeroCountAsymptotic.truncatedMass N ≤
      N ^ (-σ) * ∏ p ∈ resonatorPrimes N, (1 + (primeCoeff N p) ^ 2 * (p : ℝ) ^ σ) := by
  have hc := HardySupport.cutoff_eq_filtered_divisors (fun n => (resonatorCoeff N n) ^ 2)
    (support_squarefree N 1).ne_zero (fun n hn => Nat.dvd_of_mem_divisors
      (nonzero_support (fun hh => hn (by simp [hh])) (Nat.coprime_one_right n))) hN.le
  have hr := HardySupport.finite_rankin_truncation (supportProduct N 1).divisors
    (fun n => (resonatorCoeff N n) ^ 2) (fun n hn => sq_nonneg _) hN hσ
  have hzero := weighted_complete N 0
  simp only [Real.rpow_zero, mul_one] at hzero
  rw [hzero, ← hc, weighted_complete N σ] at hr
  exact hr

theorem mass_le {N : ℝ} (hN : 0 < N) : ZeroCountAsymptotic.truncatedMass N ≤ eulerMass N := by
  have hh := (mass_rankin hN (σ := 0) le_rfl).1
  linarith

theorem tail_ratio_le {N σ : ℝ} (hN : 0 < N) (hσ : 0 ≤ σ) :
    (eulerMass N - ZeroCountAsymptotic.truncatedMass N) / eulerMass N ≤
      Real.exp (Numerator2RankinExponent.exponent N σ) := by
  have hprod : (∏ p ∈ resonatorPrimes N, (1 + (primeCoeff N p) ^ 2 * (p : ℝ) ^ σ)) ≤ globalProduct N σ := by
    apply Finset.prod_le_prod (fun p hp => by positivity)
    intro p hp
    have hu := Numerator2PrimeWeights.plus_nonneg N p
    have hv := Numerator2PrimeWeights.minus_nonneg N (Finset.mem_filter.mp hp).2
    have hw := Real.rpow_nonneg (Nat.cast_nonneg p) σ
    nlinarith
  exact ((div_le_div_of_nonneg_right ((mass_rankin hN hσ).2.trans
    (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hN.le _))) (eulerMass_pos N).le)).trans
      (Numerator2RankinExponent.product_ratio_le_exp hN hσ)

theorem decay_le {u a η : ℝ} (hu : 1 ≤ u) (hη : 0 < η) (huη : 1 / η ≤ u)
    {k : ℕ} (hk : 1 ≤ k) (hdec : u ^ k * Real.exp a ≤ 1) : Real.exp a ≤ η := by
  have hu0 : 0 < u := by linarith
  have hp : u ≤ u ^ k := by simpa using pow_le_pow_right₀ hu hk
  have h1 : Real.exp a ≤ 1 / u ^ k := (le_div_iff₀ (pow_pos hu0 k)).mpr (by nlinarith)
  have h2 : 1 / u ^ k ≤ η := (div_le_iff₀ (pow_pos hu0 k)).mpr (by
    have hh := (div_le_iff₀ hη).mp (huη.trans hp)
    nlinarith)
  exact h1.trans h2

theorem eventually_mass_relative {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℝ in atTop,
    |ZeroCountAsymptotic.truncatedMass N - eulerMass N| ≤ η * eulerMass N := by
  filter_upwards [Numerator2PrimeDecay.eventually_decay,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1 / η))] with N h hlog
  obtain ⟨hN, hσ, hB, hA⟩ := h
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hh := decay_le ((le_max_left _ _).trans hlog) hη ((le_max_right _ _).trans hlog) (by omega : 1 ≤ 2) hA
  have hr := (tail_ratio_le hN0 hσ).trans hh
  have hp := (div_le_iff₀ (eulerMass_pos N)).mp hr
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (mass_le hN0))]
  exact hp

theorem eventually_coefficient_relative {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℝ in atTop,
    (coefficientSum N) ^ 2 ≤ η * eulerMass N := by
  filter_upwards [Numerator2PrimeDecay.eventually_decay,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1 / η))] with N h hlog
  have hh := decay_le ((le_max_left _ _).trans hlog) hη ((le_max_right _ _).trans hlog) (by omega : 1 ≤ 3) h.2.2.1
  exact (div_le_iff₀ (eulerMass_pos N)).mp ((Numerator2CoefficientProduct.coefficientSum_ratio_le_exp N).trans hh)

end HardyNearZeros.DenominatorCompletion
end
end

/-! ## HardyNearZeros.DenominatorExpansion -/
section



/-! The actual denominator's exact diagonal/off-diagonal expansion, with
the original real cutoff and arbitrary shift. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.DenominatorExpansion
open ResonatorExpansion

def phaseSum {T : ℝ} (Z : ZeroSample T) (x : ℝ) : ℂ := ∑ j, wave x (Z.ordinate j)
def atom {T : ℝ} (Z : ZeroSample T) (N δ : ℝ) (m n : ℕ) : ℂ :=
  ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * wave ((m : ℝ) / n) δ * phaseSum Z ((m : ℝ) / n)
def offDiagonal {T : ℝ} (Z : ZeroSample T) (N δ : ℝ) : ℂ :=
  ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, if m = n then 0 else atom Z N δ m n

theorem denominator_eq {T : ℝ} (Z : ZeroSample T) (N δ : ℝ) :
    (Z.denominator N δ : ℂ) = ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, atom Z N δ m n := by
  unfold ZeroSample.denominator ZeroSample.weight
  simp only [Complex.ofReal_sum]
  simp_rw [resonator_norm_sq_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  unfold atom phaseSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← wave_div hm0 hn0, wave_add]
  ring

theorem diagonal_split {T : ℝ} (Z : ZeroSample T) (N δ : ℝ) :
    (Z.denominator N δ : ℂ) =
      (((Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N : ℝ) : ℂ) + offDiagonal Z N δ := by
  classical
  rw [denominator_eq]
  have he : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, atom Z N δ m n) =
      (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, if m = n then atom Z N δ m n else 0) + offDiagonal Z N δ := by
    simp only [offDiagonal, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs <;> simp
  rw [he]
  congr 1
  have hi (m : ℕ) (hm : m ∈ positiveIntegersUpTo N) :
      (∑ n ∈ positiveIntegersUpTo N, if m = n then atom Z N δ m n else 0) = atom Z N δ m m := by
    simp [eq_comm, hm]
  rw [show (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      if m = n then atom Z N δ m n else 0) = ∑ m ∈ positiveIntegersUpTo N, atom Z N δ m m
    from Finset.sum_congr rfl hi]
  have hdiag (m : ℕ) (hm : m ∈ positiveIntegersUpTo N) :
      atom Z N δ m m = ((Z.size : ℂ) * ((resonatorCoeff N m) ^ 2 : ℂ)) := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega)
    simp [atom, phaseSum, div_self hm0, wave, pow_two]
    ring
  simp_rw [ZeroCountAsymptotic.truncatedMass, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simpa [hm] using hdiag m hm

end HardyNearZeros.DenominatorExpansion
end
end

/-! ## HardyNearZeros.DenominatorLandauError -/
section





/-! The actual denominator is the k=1 frequency slice. The classical
Landau errors are bounded in a uniform square-root-length scale. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.DenominatorLandauError
open Numerator1Expansion Numerator1Arithmetic Numerator1ErrorParts

theorem one_mem {T : ℝ} (hT : 4 ≤ T) : 1 ∈ positiveIntegersUpTo (upperCutoff T (1 / 2)) :=
  Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using Numerator1Ranges.cutoff_one_le hT (by norm_num : (0 : ℝ) ≤ 1 / 2))⟩

theorem cutoffSum_one {T : ℝ} (hT : 8 ≤ T) (Z : ZeroSample T) (x : ℝ) :
    cutoffSum Z (1 / 2) 1 x = DenominatorExpansion.phaseSum Z x := by
  have hall (j : Fin Z.size) : (1 : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    exact (one_le_div (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith [Z.lower j, Real.pi_lt_four])
  simp only [cutoffSum, Nat.cast_one, hall, if_true, DenominatorExpansion.phaseSum]

theorem cutoff_max {T : ℝ} (hT : 8 ≤ T) : max T (cutoffHeight (1 / 2) 1) = T := by
  apply max_eq_left
  simp only [cutoffHeight, Nat.cast_one, Real.one_rpow, mul_one]
  linarith [Real.pi_lt_four]

theorem base_swap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    LandauConjugate.base (ratio m n 1) = LandauConjugate.base (ratio n m 1) := by
  rcases lt_trichotomy m n with h | h | h
  · rw [base_below hm hn (by omega : 0 < 1) (by simpa using h),
      base_above hn hm (by omega : 0 < 1) (by simpa using h.le)]
    simp
  · subst n; rfl
  · rw [base_above hm hn (by omega : 0 < 1) (by simpa using h.le),
      base_below hn hm (by omega : 0 < 1) (by simpa using h)]
    simp

theorem component_swap (f : ℝ → ℝ → ℝ) (T N c : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    componentAtom f T N c m n 1 = componentAtom f T N c n m 1 := by
  classical
  unfold componentAtom
  simp only [Nat.one_mul, base_swap hm hn]
  by_cases h : m = n
  · subst n; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    simp only [coefficient, Nat.cast_one, Real.sqrt_one, div_one]
    ring

theorem distance_atom_le {T N : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hNT : N ≤ Real.sqrt T)
    {m n : ℕ} (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N) :
    componentAtom distanceError T N (1 / 2) m n 1 ≤ (2 * N ^ 2 * Real.log T) * pairWeight N m n := by
  have hNp : N ≤ T ^ (1 - (1 / 2 : ℝ)) := by norm_num; simpa only [Real.sqrt_eq_rpow] using hNT
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  rcases lt_trichotomy m n with h | h | h
  · rw [component_swap distanceError T N (1 / 2) hm0 hn0]
    have hh := Numerator1DistanceError.positiveDistanceAtom_le hT hN (by norm_num : (0 : ℝ) < 1 / 2) hNp hn hm (one_mem hT)
    simpa [Nat.one_mul, h, pairWeight, mul_comm] using hh
  · subst n
    simp only [componentAtom, Nat.one_mul, if_pos rfl]
    exact mul_nonneg (by have := Real.log_nonneg (by linarith : 1 ≤ T); positivity) (pairWeight_nonneg N m m)
  · have hh := Numerator1DistanceError.positiveDistanceAtom_le hT hN (by norm_num : (0 : ℝ) < 1 / 2) hNp hm hn (one_mem hT)
    simpa [Nat.one_mul, h] using hh

theorem error_atom_le {T N : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hNT : N ≤ Real.sqrt T)
    {m n : ℕ} (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N) :
    Numerator1Landau.errorAtom T N (1 / 2) m n 1 ≤
      (38 * N ^ 2 * (Real.log T) ^ 2) * pairWeight N m n := by
  have hNp : N ≤ T ^ (1 - (1 / 2 : ℝ)) := by norm_num; simpa only [Real.sqrt_eq_rpow] using hNT
  have hf := Numerator1FirstError.firstAtom_le hT hN (by norm_num : (0 : ℝ) < 1 / 2) hNp hm hn (one_mem hT)
  have hl := Numerator1LogError.logAtom_le hT hN (by norm_num : (0 : ℝ) < 1 / 2) hNp hm hn (one_mem hT)
  have hd := distance_atom_le hT hN hNT hm hn
  simp only [Nat.cast_one, div_one] at hl
  have hlog := LandauEndpointCorrection.log_height_ge_one hT
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hll : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hNN
    (show 0 ≤ 24 * (Real.log T) ^ 2 * pairWeight N m n by have := pairWeight_nonneg N m n; positivity)
  have h2 := mul_le_mul_of_nonneg_right hll
    (show 0 ≤ 14 * N ^ 2 * pairWeight N m n by have := pairWeight_nonneg N m n; positivity)
  rw [Numerator1ErrorParts.errorAtom_split]
  nlinarith

theorem error_sum_le {T N : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hNT : N ≤ Real.sqrt T) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      Numerator1Landau.errorAtom T N (1 / 2) m n 1) ≤ 38 * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  calc
    _ ≤ ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        (38 * N ^ 2 * (Real.log T) ^ 2) * pairWeight N m n :=
      Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => error_atom_le hT hN hNT hm hn))
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [pairWeight_sum]

end HardyNearZeros.DenominatorLandauError
end
end

/-! ## HardyNearZeros.DenominatorMangoldt -/
section




/-! Bound the Landau main term by the actual prime budget and truncated
square mass. Rational support and every reindexing are proved. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.DenominatorMangoldt
open Numerator2PrimeWeights Numerator2EulerFactors Numerator2RankinEuler
open Numerator2ArithmeticKernels

def positiveMain (N : ℝ) (m n : ℕ) : ℝ :=
  resonatorCoeff N m * resonatorCoeff N n * realVonMangoldt ((m : ℝ) / n) / Real.sqrt ((m : ℝ) / n)
def baseMain (N : ℝ) (m n : ℕ) : ℝ := if m = n then 0 else
  resonatorCoeff N m * resonatorCoeff N n * realVonMangoldt (LandauConjugate.base (Numerator1Expansion.ratio m n 1)) /
    Real.sqrt (LandauConjugate.base (Numerator1Expansion.ratio m n 1))

theorem mangoldt_nonneg (x : ℝ) : 0 ≤ realVonMangoldt x := by
  unfold realVonMangoldt
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem positiveMain_nonneg (N : ℝ) (m n : ℕ) : 0 ≤ positiveMain N m n := by
  unfold positiveMain
  exact div_nonneg (mul_nonneg (mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n))
    (mangoldt_nonneg _)) (Real.sqrt_nonneg _)

theorem product_bound (N : ℝ) (n d : ℕ) :
    resonatorCoeff N (n * d) * resonatorCoeff N n ≤ (resonatorCoeff N n) ^ 2 * resonatorCoeff N d := by
  by_cases hr : resonatorCoeff N (n * d) = 0
  · rw [hr, zero_mul]
    exact mul_nonneg (sq_nonneg _) (resonatorCoeff_nonneg N d)
  have hc := Nat.coprime_of_squarefree_mul (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr)
  rw [Numerator1Coefficient.mul_of_coprime N hc]
  exact le_of_eq (by ring)

theorem prime_budget_le (N K : ℝ) :
    (∑ d ∈ positiveIntegersUpTo K, resonatorCoeff N d * ArithmeticFunction.vonMangoldt d / Real.sqrt (d : ℝ)) ≤ envelope N := by
  have hh : (∑ d ∈ positiveIntegersUpTo K, resonatorCoeff N d * ArithmeticFunction.vonMangoldt d / Real.sqrt (d : ℝ)) ≤
      ∑ p ∈ resonatorPrimes N, Real.log (p : ℝ) * plus N p := by
    apply sum_le_supported
    · intro d hd hnot
      by_cases hr : resonatorCoeff N d = 0
      · simp [hr]
      by_cases hv : ArithmeticFunction.vonMangoldt d = 0
      · simp [hv]
      have hp := Numerator1Mangoldt.prime_of_squarefree_mangoldt_ne_zero
        (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr) hv
      have hi := Numerator2CompletedSupport.prime_mem_indices hr (Nat.coprime_one_right d)
        (by simpa only [hp.primeFactors, Finset.mem_singleton] : d ∈ d.primeFactors)
      exact (hnot (Finset.mem_filter.mp hi).1).elim
    · intro d hd hdP
      have hp := (Finset.mem_filter.mp hdP).2
      rw [resonatorCoeff_prime N hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact le_of_eq (by unfold plus; ring)
    · intro p hp
      exact mul_nonneg (Real.log_natCast_nonneg _) (plus_nonneg N p)
  have hsum : (∑ p ∈ resonatorPrimes N, Real.log (p : ℝ) * plus N p) ≤ slopeBudget N := by
    have he := Numerator2EulerBounds.supported_sum N
      (fun p => Real.log (p : ℝ) * (plus N p + minus N p))
      (fun p hp hn => by simp [plus, minus, coefficient_zero_of_not_active hp hn])
    change _ ≤ ∑ p ∈ activePrimes N, Real.log (p : ℝ) * (plus N p + minus N p)
    rw [← he]
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (by linarith [minus_nonneg N (Finset.mem_filter.mp hp).2]) (Real.log_natCast_nonneg _)
  exact hh.trans (hsum.trans (slopeBudget_le N))

theorem inner_bound {N : ℝ} (hN : 0 ≤ N) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ positiveIntegersUpTo N, positiveMain N m n) ≤ (resonatorCoeff N n) ^ 2 * envelope N := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz (m : ℕ) (hnot : ¬n ∣ m) : positiveMain N m n = 0 := by
    simp [positiveMain, Numerator1Mangoldt.rational_argument m n hn, hnot]
  have he : (∑ m ∈ positiveIntegersUpTo N, positiveMain N m n) =
      ∑ d ∈ positiveIntegersUpTo (N / (n : ℝ)), positiveMain N (n * d) n := by
    have hh := congrArg Complex.re (Numerator1Multiples.sum_multiples hN hn
      (fun m => (positiveMain N m n : ℂ)))
    have heq (m : ℕ) : (if n ∣ m then positiveMain N m n else 0) = positiveMain N m n := by
      split_ifs with h
      · rfl
      · exact (hz m h).symm
    simpa only [Complex.re_sum, apply_ite, Complex.ofReal_re, Complex.zero_re, heq] using hh
  rw [he]
  calc
    _ ≤ ∑ d ∈ positiveIntegersUpTo (N / (n : ℝ)), (resonatorCoeff N n) ^ 2 *
        (resonatorCoeff N d * ArithmeticFunction.vonMangoldt d / Real.sqrt (d : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hh := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (product_bound N n d) (ArithmeticFunction.vonMangoldt_nonneg (n := d))) (Real.sqrt_nonneg (d : ℝ))
      simpa only [positiveMain, Nat.cast_mul, mul_div_cancel_left₀ _ hnR,
        Numerator1Mangoldt.natural_argument, mul_div_assoc, mul_assoc] using hh
    _ = (resonatorCoeff N n) ^ 2 * ∑ d ∈ positiveIntegersUpTo (N / (n : ℝ)),
        resonatorCoeff N d * ArithmeticFunction.vonMangoldt d / Real.sqrt (d : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_budget_le N _) (sq_nonneg _)

theorem positive_sum_bound {N : ℝ} (hN : 0 ≤ N) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, positiveMain N m n) ≤
      ZeroCountAsymptotic.truncatedMass N * envelope N := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ n ∈ positiveIntegersUpTo N, (resonatorCoeff N n) ^ 2 * envelope N :=
      Finset.sum_le_sum (fun n hn => inner_bound hN (by have := (Finset.mem_Icc.mp hn).1; omega))
    _ = _ := (Finset.sum_mul ..).symm

theorem mangoldt_below_one {x : ℝ} (hx : x < 1) : realVonMangoldt x = 0 := by
  simp [realVonMangoldt, Nat.floor_eq_zero.mpr hx]

theorem baseMain_split (N : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    baseMain N m n = positiveMain N m n + positiveMain N n m := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_trichotomy m n with h | h | h
  · have he : m ≠ n := h.ne
    rw [baseMain, if_neg he, Numerator1Arithmetic.base_below hm hn (by omega : 0 < 1) (by simpa using h)]
    have hv := mangoldt_below_one (show (m : ℝ) / (n : ℝ) < 1 from (div_lt_one hnR).mpr (by exact_mod_cast h))
    simp only [positiveMain, hv, mul_zero, zero_div, zero_add, Nat.one_mul, Nat.cast_one, one_mul]
    ring
  · subst n
    have hv1 : realVonMangoldt (1 : ℝ) = 0 := by norm_num [realVonMangoldt]
    simp [baseMain, positiveMain, div_self hmR.ne', hv1]
  · rw [baseMain, if_neg h.ne', Numerator1Arithmetic.base_above hm hn (by omega : 0 < 1) (by simpa using h.le)]
    have hv := mangoldt_below_one (show (n : ℝ) / (m : ℝ) < 1 from (div_lt_one hmR).mpr (by exact_mod_cast h))
    simp only [positiveMain, hv, mul_zero, zero_div, add_zero, Nat.one_mul, Nat.cast_one, one_mul]

theorem baseMain_sum_bound {N : ℝ} (hN : 0 ≤ N) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, baseMain N m n) ≤
      2 * ZeroCountAsymptotic.truncatedMass N * envelope N := by
  have he : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, baseMain N m n) =
      2 * ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, positiveMain N m n := by
    have hterm : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, baseMain N m n) =
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, (positiveMain N m n + positiveMain N n m) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      exact baseMain_split N (by have := (Finset.mem_Icc.mp hm).1; omega) (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [hterm]
    simp_rw [Finset.sum_add_distrib]
    have hswap : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, positiveMain N n m) =
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, positiveMain N m n := Finset.sum_comm
    rw [hswap]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (positive_sum_bound hN) (by norm_num : (0 : ℝ) ≤ 2)
  convert hh using 1 <;> ring

end HardyNearZeros.DenominatorMangoldt
end
end

/-! ## HardyNearZeros.DenominatorOffDiagonal -/
section




/-! Uniform off-diagonal estimate for the actual denominator, conditional
only on C06 and RH. Every real shift is allowed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.DenominatorOffDiagonal
open DenominatorExpansion DenominatorMangoldt DenominatorLandauError
open Numerator1Expansion Numerator1Arithmetic

theorem baseMain_nonneg (N : ℝ) (m n : ℕ) : 0 ≤ baseMain N m n := by
  unfold baseMain
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n))
      (mangoldt_nonneg _)) (Real.sqrt_nonneg _)

theorem uniform_atom (hRH : RiemannHypothesis) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ T N δ : ℝ, 8 ≤ T → ∀ Z : ZeroSample T, Z.IsComplete →
      ∀ m ∈ positiveIntegersUpTo N, ∀ n ∈ positiveIntegersUpTo N,
      ‖(if m = n then 0 else atom Z N δ m n)‖ ≤
        (T / (2 * Real.pi)) * baseMain N m n +
          C * Numerator1Landau.errorAtom T N (1 / 2) m n 1 +
          D * Real.log (2 * T) * (resonatorCoeff N m * resonatorCoeff N n) := by
  obtain ⟨C, D, hC, hD, hb⟩ := LandauConjugate.cutoff_general_landau hRH
  refine ⟨C, D, hC, hD, ?_⟩
  intro T N δ hT Z hZ m hm n hn
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hcoef : 0 ≤ resonatorCoeff N m * resonatorCoeff N n :=
    mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n)
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  by_cases he : m = n
  · simp only [if_pos he, norm_zero, baseMain, if_pos he, Numerator1Landau.errorAtom, Nat.one_mul]
    positivity
  have hne : m ≠ 1 * n := by simpa using he
  have hh := hb T (1 / 2) (ratio m n 1) (by linarith) (by norm_num)
    (Numerator1Landau.ratio_pos hm0 hn0 (by omega))
    (Numerator1Landau.ratio_ne_one hn0 (by omega) hne) 1 (one_mem (by linarith)) Z hZ
  dsimp only at hh
  rw [cutoffSum_one hT, cutoff_max hT, show 2 * T - T = T by ring] at hh
  let x := ratio m n 1
  let M : ℝ := T / (2 * Real.pi) * realVonMangoldt (LandauConjugate.base x) / Real.sqrt (LandauConjugate.base x)
  have hnorm : ‖((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * ResonatorExpansion.wave x δ‖ =
      resonatorCoeff N m * resonatorCoeff N n := by
    rw [norm_mul, ResonatorExpansion.wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef]
  have hproduct := mul_le_mul_of_nonneg_left hh hcoef
  have hbound : ‖atom Z N δ m n + ((T / (2 * Real.pi) * baseMain N m n : ℝ) : ℂ) * ResonatorExpansion.wave x δ‖ ≤
      C * Numerator1Landau.errorAtom T N (1 / 2) m n 1 + D * Real.log (2 * T) * (resonatorCoeff N m * resonatorCoeff N n) := by
    have hid : atom Z N δ m n + ((T / (2 * Real.pi) * baseMain N m n : ℝ) : ℂ) * ResonatorExpansion.wave x δ =
        (((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * ResonatorExpansion.wave x δ) *
          (phaseSum Z x + (M : ℂ)) := by
      dsimp [atom, baseMain, x, M, ratio]
      simp only [Nat.cast_one, one_mul, if_neg he]
      push_cast
      ring
    rw [hid, norm_mul, hnorm]
    convert hproduct using 1 <;>
      simp only [Numerator1Landau.errorAtom, if_neg hne, coefficient, Nat.cast_one, Real.sqrt_one, div_one, cutoff_max hT]
    <;> ring
  have hmainnorm : ‖((T / (2 * Real.pi) * baseMain N m n : ℝ) : ℂ) * ResonatorExpansion.wave x δ‖ =
      T / (2 * Real.pi) * baseMain N m n := by
    rw [norm_mul, ResonatorExpansion.wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (baseMain_nonneg N m n))]
  rw [if_neg he]
  have htri := norm_sub_le (atom Z N δ m n + ((T / (2 * Real.pi) * baseMain N m n : ℝ) : ℂ) * ResonatorExpansion.wave x δ)
    (((T / (2 * Real.pi) * baseMain N m n : ℝ) : ℂ) * ResonatorExpansion.wave x δ)
  rw [add_sub_cancel_right, hmainnorm] at htri
  linarith

theorem coefficient_sum_le {N : ℝ} (hN : 1 ≤ N) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N m * resonatorCoeff N n) ≤
      N * (coefficientSum N) ^ 2 := by
  have he : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N m * resonatorCoeff N n) =
      (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [he]
  exact Numerator1EndpointBound.unweighted_square_le hN

theorem uniform_off_diagonal (hRH : RiemannHypothesis) : ∃ E : ℝ, 0 < E ∧
    ∀ T N δ : ℝ, 8 ≤ T → 1 ≤ N → N ≤ Real.sqrt T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      |Z.denominator N δ - (Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N| ≤
        T * Numerator2PrimeWeights.envelope N * eulerMass N +
          E * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨C, D, hC, hD, hb⟩ := uniform_atom hRH
  refine ⟨38 * C + 3 * D, by positivity, ?_⟩
  intro T N δ hT hN hNT Z hZ
  have hT0 : 0 ≤ T := by linarith
  have hlog := LandauEndpointCorrection.log_height_ge_one (by linarith : 4 ≤ T)
  have hlog2 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have henv : 0 ≤ Numerator2PrimeWeights.envelope N := by
    have hL : 0 ≤ resonatorL N := Real.sqrt_nonneg _
    unfold Numerator2PrimeWeights.envelope
    positivity
  have herr := error_sum_le (by linarith : 4 ≤ T) hN hNT
  have hbase := (baseMain_sum_bound (by linarith : 0 ≤ N)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (DenominatorCompletion.mass_le (by linarith : 0 < N)) (by norm_num : (0 : ℝ) ≤ 2)) henv)
  have hsum : ‖offDiagonal Z N δ‖ ≤
      T / (2 * Real.pi) * (2 * eulerMass N * Numerator2PrimeWeights.envelope N) +
      C * (38 * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2) +
      D * Real.log (2 * T) * (N * (coefficientSum N) ^ 2) := by
    calc
      _ ≤ ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          ‖(if m = n then 0 else atom Z N δ m n)‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => norm_sum_le _ _))
      _ ≤ ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          (T / (2 * Real.pi) * baseMain N m n + C * Numerator1Landau.errorAtom T N (1 / 2) m n 1 +
            D * Real.log (2 * T) * (resonatorCoeff N m * resonatorCoeff N n)) :=
        Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hb T N δ hT Z hZ m hm n hn))
      _ = T / (2 * Real.pi) * (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, baseMain N m n) +
          C * (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, Numerator1Landau.errorAtom T N (1 / 2) m n 1) +
          D * Real.log (2 * T) * (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N m * resonatorCoeff N n) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity))
        (mul_le_mul_of_nonneg_left herr hC.le))
        (mul_le_mul_of_nonneg_left (coefficient_sum_le hN) (by positivity))
  have hmain : T / (2 * Real.pi) * (2 * eulerMass N * Numerator2PrimeWeights.envelope N) ≤
      T * Numerator2PrimeWeights.envelope N * eulerMass N := by
    have hh := mul_le_mul_of_nonneg_right (div_le_self hT0 (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi))
      (mul_nonneg (eulerMass_pos N).le henv)
    convert hh using 1 <;> dsimp only <;> ring
  have hheight := Numerator1Ranges.height_log_le (by linarith : 4 ≤ T) (by linarith : 0 < T) (by linarith : T ≤ 2 * T)
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hll : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have hend : D * Real.log (2 * T) * (N * (coefficientSum N) ^ 2) ≤
      3 * D * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hheight (show 0 ≤ D * N * (coefficientSum N) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hNN (show 0 ≤ 3 * D * Real.log T * (coefficientSum N) ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hll (show 0 ≤ 3 * D * N ^ 2 * (coefficientSum N) ^ 2 by positivity)
    nlinarith
  have he : ((Z.denominator N δ - (Z.size : ℝ) * ZeroCountAsymptotic.truncatedMass N : ℝ) : ℂ) = offDiagonal Z N δ := by
    push_cast
    rw [diagonal_split]
    push_cast
    ring
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  rw [hn]
  nlinarith

end HardyNearZeros.DenominatorOffDiagonal
end
end

/-! ## HardyNearZeros.DenominatorUniformError -/
section


/-! Uniform absorption of the coarse finite-length Landau error over the
original full range log(T)<N<=sqrt(T). -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.DenominatorUniformError

theorem eventually_log_coefficient {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℝ in atTop,
    Real.log N * (coefficientSum N) ^ 2 ≤ η * eulerMass N := by
  filter_upwards [Numerator2PrimeDecay.eventually_decay,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1 / η))] with N h hlog
  have hu : 1 ≤ Real.log N := (le_max_left _ _).trans hlog
  have hp : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := pow_le_pow_right₀ hu (by omega : 2 ≤ 3)
  have hb2 : (Real.log N) ^ 2 * Real.exp (Numerator2CoefficientProduct.exponent N) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans h.2.2.1
  have hsmall : Real.log N * Real.exp (Numerator2CoefficientProduct.exponent N) ≤ η := by
    have h1 : Real.log N * Real.exp (Numerator2CoefficientProduct.exponent N) ≤ 1 / Real.log N :=
      (le_div_iff₀ (by linarith : 0 < Real.log N)).mpr (by nlinarith [hb2])
    have h2 : 1 / Real.log N ≤ η := (div_le_iff₀ (by linarith : 0 < Real.log N)).mpr
      (by have hh := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hlog); nlinarith)
    exact h1.trans h2
  have hq := (div_le_iff₀ (eulerMass_pos N)).mp (Numerator2CoefficientProduct.coefficientSum_ratio_le_exp N)
  have hh := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ Real.log N)
  have hm := mul_le_mul_of_nonneg_right hsmall (eulerMass_pos N).le
  nlinarith

theorem eventually_length_error {η : ℝ} (hη : 0 < η) : ∀ᶠ T : ℝ in atTop,
    ∀ N : ℝ, Real.log T < N → N ≤ Real.sqrt T →
      N ^ 2 * Real.log T * (coefficientSum N) ^ 2 ≤ η * T * eulerMass N := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (DenominatorCompletion.eventually_coefficient_relative (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (eventually_log_coefficient (show 0 < η / 4 by positivity))
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def hη
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max N1 N2), hsmall] with T hT hlogcut hsmallT
  intro N hN hNT
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := (Real.log_pos hT).le
  have hN0 : 0 < N := hlog.trans_lt hN
  have hQ := hN1 N (((le_max_left _ _).trans hlogcut).trans hN.le)
  simp only [one_mul] at hQ
  have hQlog := hN2 N (((le_max_right _ _).trans hlogcut).trans hN.le)
  by_cases hs : N ≤ T ^ (1 / 4 : ℝ)
  · have hN2sqrt : N ^ 2 ≤ Real.sqrt T := by
      calc
        _ ≤ (T ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hN0.le hs 2
        _ = Real.sqrt T := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, Real.sqrt_eq_rpow]; congr 1; norm_num
    have hlogsmall : Real.log T ≤ η * Real.sqrt T := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg hT0.le _)] using hsmallT
    have hsmallprod := mul_le_mul_of_nonneg_left hlogsmall (Real.sqrt_nonneg T)
    have he : Real.sqrt T * (η * Real.sqrt T) = η * T := by
      calc
        _ = η * (Real.sqrt T) ^ 2 := by ring
        _ = η * T := by rw [Real.sq_sqrt hT0.le]
    rw [he] at hsmallprod
    calc
      _ ≤ (Real.sqrt T) * Real.log T * eulerMass N :=
        mul_le_mul (mul_le_mul_of_nonneg_right hN2sqrt hlog) hQ (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hsmallprod (eulerMass_pos N).le
        convert hh using 1 <;> ring
  · have hpow : T ^ (1 / 4 : ℝ) ≤ N := (lt_of_not_ge hs).le
    have hlogN := Real.log_le_log (Real.rpow_pos_of_pos hT0 _) hpow
    rw [Real.log_rpow hT0] at hlogN
    have hlogcomp : Real.log T ≤ 4 * Real.log N := by linarith
    have hN2T : N ^ 2 ≤ T := by nlinarith [Real.sq_sqrt hT0.le]
    have hmid : Real.log T * (coefficientSum N) ^ 2 ≤ η * eulerMass N := by
      have hh := mul_le_mul_of_nonneg_right hlogcomp (sq_nonneg (coefficientSum N))
      nlinarith [hQlog]
    calc
      _ ≤ T * (Real.log T * (coefficientSum N) ^ 2) := by
        have hh := mul_le_mul_of_nonneg_right hN2T (mul_nonneg hlog (sq_nonneg (coefficientSum N)))
        convert hh using 1 <;> ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hmid hT0.le
        convert hh using 1 <;> ring

end HardyNearZeros.DenominatorUniformError
end
end
