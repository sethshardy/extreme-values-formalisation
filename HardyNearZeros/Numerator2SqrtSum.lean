import HardyNearZeros.TwistedZerosPhase
import HardyNearZeros.Numerator2ZeroErrorArithmetic
import HardyNearZeros.Numerator1Ranges
import HardyNearZeros.Numerator2PaperPrimeIntervals

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2ZerosApplication -/
section



/-! Conditional on the exact paper Zeros Result 2, apply it to the actual
second numerator. The explicit prime main sum and every error are retained.
No approximation to the completed candidate is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2ZerosApplication
open Filter ResonatorExpansion
open scoped Topology

def lowerHeight (T c : ℝ) (k : ℕ) : ℝ := max T (Numerator1Expansion.cutoffHeight (1 - c) k)

def primeAtom (T N c δ : ℝ) (m n k : ℕ) : ℂ :=
  -((Numerator1Expansion.coefficient N m n k * Real.sqrt (Numerator2Expansion.ratio m n k) : ℝ) : ℂ) *
    twistedPrimeIntervalSum (lowerHeight T c k) (2 * T) (Numerator2Expansion.ratio m n k) δ

def primeMain (T N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, primeAtom T N c δ m n k

theorem eventually_open_approximation (χ : ℂ → ℂ) (hZ2 : TwistedZerosObligation χ)
    (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ N δ : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖Numerator2EndpointAtoms.openNumerator χ Z N c δ - primeMain T N c δ‖ ≤
        C * Numerator2ZeroErrorArithmetic.errorBudget T N c := by
  obtain ⟨C, hC, hphase⟩ := TwistedZerosPhase.interval_formula χ hZ2 hRH
  refine ⟨C, hC, ?_⟩
  intro c hc hc1
  filter_upwards [eventually_ge_atTop (4 : ℝ), Numerator2ZeroRanges.eventually_ratio_range hc hc1]
    with T hT hrange
  intro N δ hN hNT hδ Z hZ
  have hb (k : ℕ) (hk : k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)))
      (m : ℕ) (hm : m ∈ positiveIntegersUpTo N) (n : ℕ) (hn : n ∈ positiveIntegersUpTo N) :
      ‖(Numerator1Expansion.coefficient N m n k : ℂ) * wave (Numerator2Expansion.ratio m n k) δ *
          ZeroSubwindows.intervalSum Z (lowerHeight T c k) (2 * T)
            (fun t => χ (criticalPoint (t + δ)) * wave (Numerator2Expansion.ratio m n k) t) -
        primeAtom T N c δ m n k‖ ≤ C * Numerator2ZeroErrorArithmetic.errorAtom T N m n k := by
    obtain ⟨hxlo, hxhi⟩ := hrange N hN hNT m hm n hn k hk
    obtain ⟨hTA, hA⟩ := Numerator2ZeroRanges.moving_height_range hT hc1 hk
    have hh := hphase T (lowerHeight T c k) (2 * T) (Numerator2Expansion.ratio m n k) δ
      (by linarith) hδ hTA hA le_rfl hxlo hxhi Z hZ
    have hw := Numerator1EndpointBound.coefficient_nonneg N m n k
    have he : (Numerator1Expansion.coefficient N m n k : ℂ) * wave (Numerator2Expansion.ratio m n k) δ *
          ZeroSubwindows.intervalSum Z (lowerHeight T c k) (2 * T)
            (fun t => χ (criticalPoint (t + δ)) * wave (Numerator2Expansion.ratio m n k) t) -
        primeAtom T N c δ m n k =
      (Numerator1Expansion.coefficient N m n k : ℂ) *
        (ZeroSubwindows.intervalSum Z (lowerHeight T c k) (2 * T)
            (fun t => χ (criticalPoint (t + δ)) * wave (Numerator2Expansion.ratio m n k) (t + δ)) +
          (Real.sqrt (Numerator2Expansion.ratio m n k) : ℂ) *
            twistedPrimeIntervalSum (lowerHeight T c k) (2 * T) (Numerator2Expansion.ratio m n k) δ) := by
      rw [mul_assoc, TwistedZerosPhase.shifted_interval]
      unfold primeAtom
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    have hmultip := mul_le_mul_of_nonneg_left hh hw
    convert hmultip using 1
    unfold Numerator2ZeroErrorArithmetic.errorAtom
    ring
  have he : Numerator2EndpointAtoms.openNumerator χ Z N c δ - primeMain T N c δ =
      ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          ((Numerator1Expansion.coefficient N m n k : ℂ) * wave (Numerator2Expansion.ratio m n k) δ *
            ZeroSubwindows.intervalSum Z (lowerHeight T c k) (2 * T)
              (fun t => χ (criticalPoint (t + δ)) * wave (Numerator2Expansion.ratio m n k) t) -
              primeAtom T N c δ m n k) := by
    simp only [Numerator2EndpointAtoms.openNumerator, primeMain, lowerHeight, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          ‖(Numerator1Expansion.coefficient N m n k : ℂ) * wave (Numerator2Expansion.ratio m n k) δ *
            ZeroSubwindows.intervalSum Z (lowerHeight T c k) (2 * T)
              (fun t => χ (criticalPoint (t + δ)) * wave (Numerator2Expansion.ratio m n k) t) -
              primeAtom T N c δ m n k‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun m hm => norm_sum_le _ _)
    _ ≤ ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          C * Numerator2ZeroErrorArithmetic.errorAtom T N m n k := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => hb k hk m hm n hn)
    _ = _ := by simp only [Numerator2ZeroErrorArithmetic.errorBudget, Finset.mul_sum]

theorem eventually_actual_approximation (hZ2 : TwistedZerosObligation chiStandard)
    (hRH : RiemannHypothesis) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ N δ : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - primeMain T N c δ‖ ≤
        C * Numerator2ZeroErrorArithmetic.errorBudget T N c +
          D * Real.log (2 * T) * Numerator1EndpointBound.coefficientMass N
            (Numerator1Expansion.upperCutoff T (1 - c)) := by
  obtain ⟨C, hC, hopen⟩ := eventually_open_approximation chiStandard hZ2 hRH
  obtain ⟨D, hD, hend⟩ := Numerator2EndpointAtoms.exists_endpoint_bound
  refine ⟨C, D, hC, hD, ?_⟩
  intro c hc hc1
  filter_upwards [eventually_ge_atTop (4 : ℝ), hopen c hc hc1] with T hT happrox
  intro N δ hN hNT hδ Z hZ
  have h1 := hend T N c δ hT hc1 Z hZ
  have h2 := happrox N δ hN hNT hδ Z hZ
  exact (norm_sub_le_norm_sub_add_norm_sub (secondNumerator chiStandard Z N c δ)
    (Numerator2EndpointAtoms.openNumerator chiStandard Z N c δ) (primeMain T N c δ)).trans
      (by linarith)

end HardyNearZeros.Numerator2ZerosApplication
end
end

/-! ## HardyNearZeros.Numerator2FirstErrorBound -/
section


/-! The Z2 and equality-endpoint errors satisfy the paper's explicit E1
scale. The final comparison with T*eulerMass is a separate obligation. -/
noncomputable section
namespace HardyNearZeros.Numerator2FirstErrorBound
open Filter
open scoped Topology

def scale (T N c : ℝ) : ℝ :=
  N * (T ^ (1 - c) * Real.log T + Real.sqrt T * (Real.log T) ^ 3) * (coefficientSum N) ^ 2

theorem endpoint_budget_le {T N c D : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N)
    (hc1 : c < 1) (hD : 0 ≤ D) :
    D * Real.log (2 * T) * Numerator1EndpointBound.coefficientMass N
      (Numerator1Expansion.upperCutoff T (1 - c)) ≤
        2 * D * N * T ^ (1 - c) * Real.log T * (coefficientSum N) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hlog := LandauEndpointCorrection.log_height_ge_one hT
  have hlog2 : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hT0.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ T)]
  have hK : Numerator1Expansion.upperCutoff T (1 - c) ≤ T ^ (1 - c) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_gt_three]
  have hm := (Numerator1EndpointBound.coefficientMass_le hN
    (Real.rpow_nonneg (by positivity : 0 ≤ T / Real.pi) (1 - c))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ N)) (sq_nonneg _))
  calc
    _ ≤ D * (2 * Real.log T) * (T ^ (1 - c) * N * (coefficientSum N) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog2 hD
      · exact hm
      · exact Finset.sum_nonneg (fun k hk => Finset.sum_nonneg
          (fun m hm => Finset.sum_nonneg (fun n hn => Numerator1EndpointBound.coefficient_nonneg N m n k)))
      · positivity
    _ = _ := by ring

theorem combined_budget_le {T N c C D : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N)
    (hc : 0 < c) (hc1 : c < 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    C * Numerator2ZeroErrorArithmetic.errorBudget T N c +
      D * Real.log (2 * T) * Numerator1EndpointBound.coefficientMass N
        (Numerator1Expansion.upperCutoff T (1 - c)) ≤ 2 * (C + D) * scale T N c := by
  have h1 := mul_le_mul_of_nonneg_left (Numerator2ZeroErrorArithmetic.errorBudget_le hT hN hc hc1) hC
  have h2 := endpoint_budget_le hT hN hc1 hD
  have hlog := LandauEndpointCorrection.log_height_ge_one hT
  have hA : 0 ≤ N * T ^ (1 - c) * Real.log T * (coefficientSum N) ^ 2 := by positivity
  have hB : 0 ≤ N * Real.sqrt T * (Real.log T) ^ 3 * (coefficientSum N) ^ 2 := by positivity
  unfold scale
  nlinarith only [h1, h2, mul_nonneg hC hA, mul_nonneg hD hB]

theorem eventually_actual_prime_approximation (hZ2 : TwistedZerosObligation chiStandard)
    (hRH : RiemannHypothesis) : ∃ E : ℝ, 0 < E ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ N δ : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - Numerator2ZerosApplication.primeMain T N c δ‖ ≤
        E * scale T N c := by
  obtain ⟨C, D, hC, hD, happrox⟩ := Numerator2ZerosApplication.eventually_actual_approximation hZ2 hRH
  refine ⟨2 * (C + D), by positivity, ?_⟩
  intro c hc hc1
  filter_upwards [eventually_ge_atTop (4 : ℝ), happrox c hc hc1] with T hT hprime
  intro N δ hN hNT hδ Z hZ
  exact (hprime N δ hN hNT hδ Z hZ).trans (combined_budget_le hT hN hc hc1 hC.le hD.le)

theorem uniform_actual_prime_approximation (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E : ℝ, 0 < E ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N δ : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      ‖secondNumerator chiStandard Z N c δ - Numerator2ZerosApplication.primeMain T N c δ‖ ≤
        E * scale T N c := by
  obtain ⟨E, hE, happrox⟩ := eventually_actual_prime_approximation hZ2 hGRH.1
  refine ⟨E, hE, ?_⟩
  intro c hc hc1
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (happrox c hc hc1)
  refine ⟨max 4 T1, le_max_left _ _, ?_⟩
  intro T N δ hT hN hNT hδ Z hZ
  exact hT1 T ((le_max_right _ _).trans hT) N δ hN hNT hδ Z hZ

end HardyNearZeros.Numerator2FirstErrorBound
end
end

/-! ## HardyNearZeros.Numerator2PrimeMainGCD -/
section




/-! The first gcd decomposition of the actual prime main sum, following
the paper. No estimate or completed-main-term identification is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PrimeMainGCD
open Numerator2ZerosApplication
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (nIndices)

def kernel (T c δ : ℝ) (m n k : ℕ) : ℂ :=
  -((Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
    twistedPrimeIntervalSum (lowerHeight T c k) (2 * T) (Numerator2Expansion.ratio m n k) δ

theorem main_weight (N : ℝ) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    Numerator1Expansion.coefficient N m n k * Real.sqrt (Numerator2Expansion.ratio m n k) =
      resonatorCoeff N m * resonatorCoeff N n * (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) := by
  rw [Numerator2ZeroErrorArithmetic.main_coefficient N hm hn hk]
  unfold Numerator1Arithmetic.pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

theorem primeAtom_eq_kernel (T N c δ : ℝ) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    primeAtom T N c δ m n k =
      ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel T c δ m n k := by
  rw [primeAtom, main_weight N hm hn hk]
  unfold kernel
  push_cast
  ring

theorem ratio_common_factor {d : ℕ} (hd : 0 < d) (m n k : ℕ) :
    Numerator2Expansion.ratio (d * m) (d * n) k = Numerator2Expansion.ratio m n k := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Numerator2Expansion.ratio, Nat.cast_mul]
  field_simp

theorem sqrt_ratio_common_factor {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    Real.sqrt (d * m : ℕ) / Real.sqrt (d * n : ℕ) =
      Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) := by
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d)]
  field_simp

theorem kernel_common_factor (T c δ : ℝ) {d : ℕ} (hd : 0 < d) (m n k : ℕ) :
    kernel T c δ (d * m) (d * n) k = kernel T c δ m n k := by
  rw [kernel, kernel, ratio_common_factor hd, sqrt_ratio_common_factor hd]

theorem primeMain_gcd {T N c : ℝ} (hN : 0 ≤ N) (δ : ℝ) :
    primeMain T N c δ =
      ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
        ∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
          ∑ m ∈ coprimeIndices N d, ∑ n ∈ nIndices N d m,
            ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel T c δ m n k := by
  unfold primeMain
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  calc
    _ = ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel T c δ m n k := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      exact primeAtom_eq_kernel T N c δ (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1 hk0
    _ = ∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
        ∑ m ∈ coprimeIndices N d, ∑ n ∈ nIndices N d m,
          ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel T c δ (d * m) (d * n) k :=
      Numerator1GCDWeights.weighted_sum_gcd hN (fun m n => kernel T c δ m n k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
      simp only [kernel_common_factor T c δ hd0]

theorem primeInterval_eq_full {m n k : ℕ} [NeZero n] (hm : 0 < m) (hk : 0 < k)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (δ : ℝ) :
    twistedPrimeIntervalSum A B (Numerator2Expansion.ratio m n k) δ =
      Numerator2AdditiveInterval.fullInterval (k * m) n
        (A / (2 * Real.pi * Numerator2Expansion.ratio m n k))
        (B / (2 * Real.pi * Numerator2Expansion.ratio m n k)) (-δ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hx : 0 < Numerator2Expansion.ratio m n k := by
    unfold Numerator2Expansion.ratio
    positivity
  rw [Numerator2AdditiveInterval.fullInterval_explicit (k * m) n (by positivity) (by positivity)]
  unfold twistedPrimeIntervalSum
  apply Finset.sum_congr rfl
  intro l hl
  have he : (l : ℝ) * Numerator2Expansion.ratio m n k =
      ((k * m : ℕ) : ℝ) * (l : ℝ) / (n : ℝ) := by
    simp only [Numerator2Expansion.ratio, Nat.cast_mul]
    ring
  rw [he]

end HardyNearZeros.Numerator2PrimeMainGCD
end
end

/-! ## HardyNearZeros.Numerator2GCDReduction -/
section


/-! Canonical coprime parameters of each actual prime-main atom. -/
noncomputable section
namespace HardyNearZeros.Numerator2GCDReduction

def numerator (m n : ℕ) : ℕ := m / Nat.gcd m n
def denominator (m n : ℕ) : ℕ := n / Nat.gcd m n

theorem data {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < numerator m n ∧ 0 < denominator m n ∧ numerator m n ≤ m ∧ denominator m n ≤ n ∧
      Nat.Coprime (numerator m n) (denominator m n) ∧
      Nat.gcd m n * numerator m n = m ∧ Nat.gcd m n * denominator m n = n := by
  have hd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  exact ⟨Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd,
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd,
    Nat.div_le_self _ _, Nat.div_le_self _ _, Nat.coprime_div_gcd_div_gcd hd,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)⟩

theorem kernel_reduced (T c δ : ℝ) {m n : ℕ} (hm : 0 < m) (k : ℕ) :
    Numerator2PrimeMainGCD.kernel T c δ m n k =
      Numerator2PrimeMainGCD.kernel T c δ (numerator m n) (denominator m n) k := by
  have hd := Nat.gcd_pos_of_pos_left n hm
  have hh := Numerator2PrimeMainGCD.kernel_common_factor T c δ hd
    (numerator m n) (denominator m n) k
  simpa only [numerator, denominator, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)] using hh

theorem denominator_squarefree {N : ℝ} {m n : ℕ} (hr : resonatorCoeff N n ≠ 0) :
    Squarefree (denominator m n) :=
  (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr).squarefree_of_dvd
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m n))

end HardyNearZeros.Numerator2GCDReduction
end
end

/-! ## HardyNearZeros.Numerator2PrimeMainBlocks -/
section


/-! Identify the exact prime main term with the two rationally twisted
intervals in the paper. The high block has a strict lower k cutoff. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PrimeMainBlocks
open Numerator2ZerosApplication Numerator2PrimeIntervalRanges
open Numerator2PrimeMainGCD Numerator2AdditiveInterval

def primeBlock (T c δ : ℝ) (m n k : ℕ) [NeZero n] : ℂ :=
  if (k : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c) then
    fullInterval (k * m) n (bulkLower (T / (2 * Real.pi)) k m n)
      (intervalUpper (T / (2 * Real.pi)) k m n) (-δ)
  else
    fullInterval (k * m) n (highLower c k m n)
      (intervalUpper (T / (2 * Real.pi)) k m n) (-δ)

theorem lowerHeight_bulk {T c : ℝ} (hT : 0 ≤ T) (hc : c < 1) (k : ℕ)
    (hk : (k : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c)) : lowerHeight T c k = T := by
  exact max_eq_left ((Numerator1Expansion.cutoff_iff_height hT (sub_pos.mpr hc) k).mp hk)

theorem lowerHeight_high {T c : ℝ} (hT : 0 ≤ T) (hc : c < 1) (k : ℕ)
    (hk : (T / (2 * Real.pi)) ^ (1 - c) < (k : ℝ)) :
    lowerHeight T c k = Numerator1Expansion.cutoffHeight (1 - c) k := by
  have hnot : ¬Numerator1Expansion.cutoffHeight (1 - c) k ≤ T := fun hh =>
    (not_le_of_gt hk) ((Numerator1Expansion.cutoff_iff_height hT (sub_pos.mpr hc) k).mpr hh)
  exact max_eq_right (le_of_lt (lt_of_not_ge hnot))

theorem upper_normalised (T : ℝ) (m n k : ℕ) :
    (2 * T) / (2 * Real.pi * Numerator2Expansion.ratio m n k) =
      intervalUpper (T / (2 * Real.pi)) k m n := by
  unfold Numerator2Expansion.ratio intervalUpper
  field_simp

theorem bulk_normalised (T : ℝ) (m n k : ℕ) :
    T / (2 * Real.pi * Numerator2Expansion.ratio m n k) =
      bulkLower (T / (2 * Real.pi)) k m n := by
  unfold Numerator2Expansion.ratio bulkLower
  field_simp

theorem high_normalised {c : ℝ} (hc : c < 1) {k : ℕ} (hk : 0 < k) (m n : ℕ) :
    Numerator1Expansion.cutoffHeight (1 - c) k /
        (2 * Real.pi * Numerator2Expansion.ratio m n k) = highLower c k m n := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < 1 - c := sub_pos.mpr hc
  have hp : (k : ℝ) ^ (1 / (1 - c)) = (k : ℝ) * (k : ℝ) ^ (c / (1 - c)) := by
    calc
      _ = (k : ℝ) ^ (1 + c / (1 - c)) := by congr 1; field_simp [hd.ne']; ring
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (c / (1 - c)) := Real.rpow_add hk0 _ _
      _ = _ := by rw [Real.rpow_one]
  unfold Numerator1Expansion.cutoffHeight Numerator2Expansion.ratio highLower
  rw [hp]
  field_simp

theorem primeInterval_eq_block {T c : ℝ} (hT : 0 ≤ T) (hc : c < 1)
    {m n k : ℕ} [NeZero n] (hm : 0 < m) (hk : 0 < k) (δ : ℝ) :
    twistedPrimeIntervalSum (lowerHeight T c k) (2 * T) (Numerator2Expansion.ratio m n k) δ =
      primeBlock T c δ m n k := by
  have hA : 0 ≤ lowerHeight T c k := hT.trans (le_max_left _ _)
  rw [primeInterval_eq_full hm hk hA (by linarith) δ, upper_normalised]
  unfold primeBlock
  split_ifs with hbulk
  · rw [lowerHeight_bulk hT hc k hbulk, bulk_normalised]
  · rw [lowerHeight_high hT hc k (lt_of_not_ge hbulk), high_normalised hc hk]

theorem kernel_eq_block {T c : ℝ} (hT : 0 ≤ T) (hc : c < 1)
    {m n k : ℕ} [NeZero n] (hm : 0 < m) (hk : 0 < k) (δ : ℝ) :
    kernel T c δ m n k =
      -((Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) : ℝ) : ℂ) * primeBlock T c δ m n k := by
  rw [kernel, primeInterval_eq_block hT hc hm hk δ]

end HardyNearZeros.Numerator2PrimeMainBlocks
end
end

/-! ## HardyNearZeros.Numerator2ProgressionErrorBounds -/
section


/-! Uniform square-root and logarithm bookkeeping for the E2 progression errors. -/
noncomputable section
namespace HardyNearZeros.Numerator2ProgressionErrorBounds
open Numerator2PrimeIntervalRanges

theorem sqrt_weight {T : ℝ} (hT : 0 < T) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) *
      Real.sqrt (intervalUpper (T / (2 * Real.pi)) k m n) =
        Real.sqrt T / (Real.sqrt Real.pi * Real.sqrt (k : ℝ)) := by
  rw [(paper_endpoints T k m n).2]
  simp only [Real.sqrt_div (by positivity : 0 ≤ T * (n : ℝ)), Real.sqrt_mul hT.le,
    Real.sqrt_mul (by positivity : 0 ≤ Real.pi * (k : ℝ)), Real.sqrt_mul Real.pi_pos.le]
  have hm0 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hn0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp

theorem sqrt_weight_le {T : ℝ} (hT : 0 < T) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) *
      Real.sqrt (intervalUpper (T / (2 * Real.pi)) k m n) ≤ Real.sqrt T / Real.sqrt (k : ℝ) := by
  rw [sqrt_weight hT hm hn hk]
  have hp : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg T) (Real.sqrt_pos.mpr (by exact_mod_cast hk))
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

theorem upper_log_sq {T N : ℝ} (hT : 4 ≤ T) (hNT : N ≤ T)
    {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hnN : (n : ℝ) ≤ N)
    (hX : 4 ≤ intervalUpper (T / (2 * Real.pi)) k m n) :
    (Real.log (intervalUpper (T / (2 * Real.pi)) k m n)) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hd : 1 ≤ Real.pi * (k : ℝ) * (m : ℝ) := by
    calc
      1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      _ ≤ Real.pi * ((k : ℝ) * (m : ℝ)) := by
        exact le_mul_of_one_le_right Real.pi_pos.le (by nlinarith)
      _ = _ := by ring
  have hXT : intervalUpper (T / (2 * Real.pi)) k m n ≤ T ^ 2 := by
    rw [(paper_endpoints T k m n).2]
    exact (div_le_self (by positivity : 0 ≤ T * (n : ℝ)) hd).trans
      (by nlinarith [hnN.trans hNT])
  have hlog := Real.log_le_log (by linarith : 0 < intervalUpper (T / (2 * Real.pi)) k m n) hXT
  rw [Real.log_pow] at hlog
  have hlog0 := Real.log_nonneg (by linarith : 1 ≤ intervalUpper (T / (2 * Real.pi)) k m n)
  have hTlog := LandauEndpointCorrection.log_height_ge_one hT
  nlinarith

theorem local_bound {T N δ : ℝ} (hT : 4 ≤ T) (hNT : N ≤ T) (hδ : |δ| ≤ 1)
    {m n k q : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hnN : (n : ℝ) ≤ N)
    (hq : q ≤ n) (hX : 4 ≤ intervalUpper (T / (2 * Real.pi)) k m n) :
    (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) * (q : ℝ) * (1 + |δ|) *
      Real.sqrt (intervalUpper (T / (2 * Real.pi)) k m n) *
        (Real.log (intervalUpper (T / (2 * Real.pi)) k m n)) ^ 2 ≤
      8 * Real.sqrt T * (n : ℝ) / Real.sqrt (k : ℝ) * (Real.log T) ^ 2 := by
  have hs := sqrt_weight_le (by linarith : 0 < T) hm hn hk
  have hl := upper_log_sq hT hNT hm hn hk hnN hX
  have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq
  calc
    _ = (q : ℝ) * (1 + |δ|) *
        (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) *
          Real.sqrt (intervalUpper (T / (2 * Real.pi)) k m n)) *
            (Real.log (intervalUpper (T / (2 * Real.pi)) k m n)) ^ 2 := by ring
    _ ≤ (n : ℝ) * 2 * (Real.sqrt T / Real.sqrt (k : ℝ)) * (4 * (Real.log T) ^ 2) := by
      gcongr
      linarith
    _ = _ := by ring

end HardyNearZeros.Numerator2ProgressionErrorBounds
end
end

/-! ## HardyNearZeros.Numerator2ProgressionMain -/
section



/-! The evaluated finite progression main kernel, with a local E2 bound.
The only admitted analytic dependency is the existing C09 under GRH. -/
noncomputable section
namespace HardyNearZeros.Numerator2ProgressionMain
open Filter Numerator2PrimeIntervalRanges Numerator2PrimeMainBlocks
open Numerator2PaperPrimeIntervals Numerator2RamanujanInterval
open scoped Topology

def meanBlock (T c δ : ℝ) (m n k : ℕ) : ℂ :=
  mainCoefficient k n *
    (if (k : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c) then
      Numerator2Prefactor.value (intervalUpper (T / (2 * Real.pi)) k m n)
        (bulkLower (T / (2 * Real.pi)) k m n) δ
    else Numerator2Prefactor.value (intervalUpper (T / (2 * Real.pi)) k m n)
      (highLower c k m n) δ)

def meanKernel (T c δ : ℝ) (m n k : ℕ) : ℂ :=
  -((Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) : ℝ) : ℂ) * meanBlock T c δ m n k

theorem error_identity {T c : ℝ} (hT : 0 ≤ T) (hc : c < 1)
    {m n k : ℕ} [NeZero n] (hm : 0 < m) (hk : 0 < k) (δ : ℝ) :
    ‖Numerator2PrimeMainGCD.kernel T c δ m n k - meanKernel T c δ m n k‖ =
      (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) *
        (if (k : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c) then
          error k m n (bulkLower (T / (2 * Real.pi)) k m n)
            (intervalUpper (T / (2 * Real.pi)) k m n) δ
        else error k m n (highLower c k m n)
          (intervalUpper (T / (2 * Real.pi)) k m n) δ) := by
  rw [Numerator2PrimeMainBlocks.kernel_eq_block hT hc hm hk δ]
  have hr : 0 ≤ Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) := by positivity
  unfold meanKernel meanBlock primeBlock error
  split_ifs <;> rw [← mul_sub, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

theorem eventually_local_error (hGRH : GRH) : ∃ E : ℝ, 0 < E ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ T : ℝ in atTop,
      ∀ N δ : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) → |δ| ≤ 1 / Real.log T →
      ∀ (m n k : ℕ), 0 < m → 0 < n → 0 < k → (m : ℝ) ≤ N → (n : ℝ) ≤ N →
        (k : ℝ) ≤ Numerator1Expansion.upperCutoff T (1 - c) → Squarefree n → Nat.Coprime m n →
        ‖Numerator2PrimeMainGCD.kernel T c δ m n k - meanKernel T c δ m n k‖ ≤
          E * Real.sqrt T * (n : ℝ) / Real.sqrt (k : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C, hC, hAP⟩ := eventually_paper_prime_intervals hGRH
  refine ⟨8 * C, by positivity, ?_⟩
  intro c hc hc1
  filter_upwards [eventually_ge_atTop (4 : ℝ), hAP c hc hc1, eventually_paper_ranges hc hc1]
    with T hT hinterval hrange
  intro N δ hN hNT hδ m n k hm hn hk hmN hnN hkcut hs hcop
  letI : NeZero n := ⟨hn.ne'⟩
  have hN0 : 0 ≤ N := by linarith
  have hNT' := hNT.trans (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ T) (by linarith : c / 4 ≤ 1))
  have hlog := LandauEndpointCorrection.log_height_ge_one hT
  have hδ' : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith : 0 < Real.log T)).mpr hlog)
  obtain ⟨hbulk, hhigh⟩ := hinterval N hN0 hNT n k m δ hk hm hmN hnN hs hcop
  obtain ⟨hrbulk, hrhigh⟩ := hrange N hN0 hNT k m n hk hm hn hmN hnN
  have hroot : 0 ≤ Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) := by positivity
  have hbound : ‖Numerator2PrimeMainGCD.kernel T c δ m n k - meanKernel T c δ m n k‖ ≤
      (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) *
        errorBound C n (intervalUpper (T / (2 * Real.pi)) k m n) δ := by
    rw [error_identity (by linarith) hc1 hm hk δ]
    split_ifs with hcut
    · exact mul_le_mul_of_nonneg_left (hbulk hcut) hroot
    · exact mul_le_mul_of_nonneg_left (hhigh (lt_of_not_ge hcut) hkcut) hroot
  have hX : 4 ≤ intervalUpper (T / (2 * Real.pi)) k m n := by
    by_cases hcut : (k : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c)
    · obtain ⟨hY, hYX, _, _⟩ := hrbulk hcut
      exact hY.trans hYX
    · obtain ⟨hY, hYX, _, _⟩ := hrhigh (lt_of_not_ge hcut) hkcut
      exact hY.trans hYX
  have hl := mul_le_mul_of_nonneg_left
    (Numerator2ProgressionErrorBounds.local_bound hT hNT' hδ' hm hn hk hnN le_rfl hX) hC.le
  apply hbound.trans
  unfold errorBound
  convert hl using 1 <;> ring

end HardyNearZeros.Numerator2ProgressionMain
end
end

/-! ## HardyNearZeros.Numerator2ReindexedKernel -/
section



/-! The individual reindexed Ramanujan terms are the actual positive and
Mobius/totient kernels used in the paper's completion argument. -/
noncomputable section
namespace HardyNearZeros.Numerator2ReindexedKernel
open Numerator2PrefactorScaling Numerator2ArithmeticKernels
open Numerator2ProgressionMain Numerator2RamanujanInterval
open Numerator2PrimeIntervalRanges ResonatorExpansion

theorem coefficient_support (N : ℝ) (e b : ℕ) :
    resonatorCoeff N (e * b) =
      if Nat.Coprime e b then resonatorCoeff N e * resonatorCoeff N b else 0 := by
  classical
  split_ifs with hcop
  · exact Numerator1Coefficient.mul_of_coprime N hcop
  · by_contra hr
    exact hcop (Nat.coprime_of_squarefree_mul
      (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr))

theorem weighted_coefficient (N : ℝ) {e b j : ℕ} (he : 0 < e) (hb : 0 < b)
    (heb : Nat.Coprime e b) (hjb : Nat.Coprime j b) :
    (resonatorCoeff N (e * b) : ℂ) * mainCoefficient (e * j) (e * b) =
      ((resonatorCoeff N e * resonatorCoeff N b : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ)) := by
  letI : NeZero (e * b) := ⟨by positivity⟩
  by_cases hr : resonatorCoeff N (e * b) = 0
  · rw [← Numerator1Coefficient.mul_of_coprime N heb, hr]
    simp
  · rw [coefficient_reindexed j e b
      (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr) hjb,
      Numerator1Coefficient.mul_of_coprime N heb]

theorem arithmetic_scaling (N δ : ℝ) {e b m : ℕ} (he : 0 < e) (hb : 0 < b) (hm : 0 < m) :
    (((resonatorCoeff N m * resonatorCoeff N e * resonatorCoeff N b *
      (Real.sqrt (m : ℝ) / Real.sqrt (e * b : ℕ)) : ℝ) : ℂ) *
      Numerator2Prefactor.power ((b : ℝ) / (m : ℝ)) δ *
      ((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ))) =
    ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) * positive N δ m * negative N δ b := by
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hse : (Real.sqrt (e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr he0).ne'
  have hsb : (Real.sqrt (b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hb0).ne'
  have hsm : (Real.sqrt (m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hm0).ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsmb : (Real.sqrt (m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by exact_mod_cast Real.sq_sqrt hm0.le
  have hsbb : (Real.sqrt (b : ℝ) : ℂ) ^ 2 = (b : ℂ) := by exact_mod_cast Real.sq_sqrt hb0.le
  rw [power_wave, wave_div hb0 hm0, neg_neg, positive_apply, negative_apply]
  simp only [Nat.cast_mul, Real.sqrt_mul he0.le]
  push_cast
  field_simp
  ring_nf
  simp only [hsmb, hsbb]
  ring

theorem cutoff_bulk {T c : ℝ} {e j : ℕ} (he : 0 < e) :
    ((e * j : ℕ) : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c) ↔
      (j : ℝ) ≤ Numerator2Candidate.bulkCutoff T c e := by
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  rw [Numerator2Candidate.bulkCutoff, le_div_iff₀ he0, Nat.cast_mul, mul_comm]

theorem cutoff_high {T c : ℝ} {e j : ℕ} (he : 0 < e) :
    (T / (2 * Real.pi)) ^ (1 - c) < ((e * j : ℕ) : ℝ) ↔
      Numerator2Candidate.bulkCutoff T c e < (j : ℝ) := by
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  simp only [Numerator2Candidate.bulkCutoff, div_lt_iff₀ he0, Nat.cast_mul, mul_comm]

end HardyNearZeros.Numerator2ReindexedKernel
end
end

/-! ## HardyNearZeros.Numerator2ReindexedTerms -/
section


/-! Pointwise identification with the paper's truncated coprime kernels. -/
noncomputable section
namespace HardyNearZeros.Numerator2ReindexedTerms
open Numerator2ReindexedKernel Numerator2PrefactorScaling Numerator2ArithmeticKernels
open Numerator2ProgressionMain Numerator2RamanujanInterval

def prefactor (T c δ : ℝ) (e j : ℕ) : ℂ :=
  if (j : ℝ) ≤ Numerator2Candidate.bulkCutoff T c e then
    Numerator2Prefactor.value (Numerator2Candidate.upperEndpoint T j)
      (Numerator2Candidate.upperEndpoint T j / 2) δ
  else Numerator2Prefactor.value (Numerator2Candidate.upperEndpoint T j)
    (Numerator2Candidate.lowerEndpoint c e j) δ

theorem scaled_term (N δ : ℝ) {e b m j : ℕ} (he : 0 < e) (hb : 0 < b) (hm : 0 < m)
    (heb : Nat.Coprime e b) (hjb : Nat.Coprime j b)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ((resonatorCoeff N m * resonatorCoeff N (e * b) : ℝ) : ℂ) *
      (-((Real.sqrt (m : ℝ) / Real.sqrt (e * b : ℕ) : ℝ) : ℂ)) * mainCoefficient (e * j) (e * b) *
        Numerator2Prefactor.value (((b : ℝ) / (m : ℝ)) * A) (((b : ℝ) / (m : ℝ)) * B) δ =
      -((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) * positive N δ m * negative N δ b *
        Numerator2Prefactor.value A B δ := by
  have hu : 0 < (b : ℝ) / (m : ℝ) := by positivity
  rw [value_scale hu hA hB]
  have hw := weighted_coefficient N he hb heb hjb
  have ha := arithmetic_scaling N δ he hb hm
  calc
    _ = -(resonatorCoeff N m : ℂ) * ((Real.sqrt (m : ℝ) / Real.sqrt (e * b : ℕ) : ℝ) : ℂ) *
        ((resonatorCoeff N (e * b) : ℂ) * mainCoefficient (e * j) (e * b)) *
        Numerator2Prefactor.power ((b : ℝ) / (m : ℝ)) δ * Numerator2Prefactor.value A B δ := by
      push_cast
      ring
    _ = -((((resonatorCoeff N m * resonatorCoeff N e * resonatorCoeff N b *
        (Real.sqrt (m : ℝ) / Real.sqrt (e * b : ℕ)) : ℝ) : ℂ) *
        Numerator2Prefactor.power ((b : ℝ) / (m : ℝ)) δ *
          ((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ)))) *
            Numerator2Prefactor.value A B δ := by
      rw [hw]
      push_cast
      ring
    _ = _ := by rw [ha]; ring

theorem weighted_meanKernel (N T c δ : ℝ) (hT : 0 < T) (hc : c < 1)
    {e b m j : ℕ} (he : 0 < e) (hb : 0 < b) (hm : 0 < m) (hj : 0 < j)
    (heb : Nat.Coprime e b) (hjb : Nat.Coprime j b) :
    ((resonatorCoeff N m * resonatorCoeff N (e * b) : ℝ) : ℂ) *
      meanKernel T c δ m (e * b) (e * j) =
      -((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) * positive N δ m * negative N δ b *
        prefactor T c δ e j := by
  have hA : 0 < Numerator2Candidate.upperEndpoint T j := by
    unfold Numerator2Candidate.upperEndpoint
    positivity
  have hB : 0 < Numerator2Candidate.lowerEndpoint c e j := by
    unfold Numerator2Candidate.lowerEndpoint
    positivity
  have hmul (P : ℂ) : ((resonatorCoeff N m * resonatorCoeff N (e * b) : ℝ) : ℂ) *
      (-((Real.sqrt (m : ℝ) / Real.sqrt (e * b : ℕ) : ℝ) : ℂ) * (mainCoefficient (e * j) (e * b) * P)) =
      ((resonatorCoeff N m * resonatorCoeff N (e * b) : ℝ) : ℂ) *
        (-((Real.sqrt (m : ℝ) / Real.sqrt (e * b : ℕ) : ℝ) : ℂ)) * mainCoefficient (e * j) (e * b) * P := by ring
  unfold meanKernel meanBlock prefactor
  rw [hmul]
  by_cases hcut : (j : ℝ) ≤ Numerator2Candidate.bulkCutoff T c e
  · rw [if_pos ((cutoff_bulk he).mpr hcut), if_pos hcut, upper_reindexed he, bulk_reindexed he]
    exact scaled_term N δ he hb hm heb hjb hA (by linarith)
  · rw [if_neg (fun h => hcut ((cutoff_bulk he).mp h)), if_neg hcut,
      upper_reindexed he, high_reindexed hc he hj]
    exact scaled_term N δ he hb hm heb hjb hA hB

end HardyNearZeros.Numerator2ReindexedTerms
end
end

/-! ## HardyNearZeros.Numerator2SqrtSum -/
section


/-! The elementary inverse-square-root sum and the weighted E2 majorant. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2SqrtSum

theorem step (n : ℕ) :
    1 / Real.sqrt (n + 1 : ℕ) ≤ 2 * (Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℝ)) := by
  have hs : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
  have h0 := Real.sq_sqrt (Nat.cast_nonneg n)
  have h1 := Real.sq_sqrt (Nat.cast_nonneg (n + 1))
  push_cast at h1
  push_cast at hs ⊢
  apply (div_le_iff₀ hs).mpr
  nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]

theorem sum_Icc_le (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hh := step n
    linarith

theorem sum_le {K : ℝ} (hK : 0 ≤ K) :
    (∑ k ∈ positiveIntegersUpTo K, 1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt K :=
  (sum_Icc_le ⌊K⌋₊).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hK)) (by norm_num))

theorem weighted_pairs_le {N : ℝ} (hN : 1 ≤ N) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      resonatorCoeff N m * resonatorCoeff N n * (n : ℝ)) ≤ N ^ 2 * (coefficientSum N) ^ 2 := by
  calc
    _ ≤ N * (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 := by
      have he : N * (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 =
          ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
            resonatorCoeff N m * resonatorCoeff N n * N := by
        rw [pow_two, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        ring
      rw [he]
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n))
      exact (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (Numerator1EndpointBound.unweighted_square_le hN)
        (show 0 ≤ N by linarith)
      convert hh using 1
      ring

end HardyNearZeros.Numerator2SqrtSum
end
end
