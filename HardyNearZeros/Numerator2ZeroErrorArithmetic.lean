import HardyNearZeros.Numerator2ShiftProducts
import HardyNearZeros.Numerator2RankinWeights
import HardyNearZeros.Numerator2PaperPrimeIntervals
import HardyNearZeros.Numerator1Ranges
import HardyNearZeros.Numerator2Expansion

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2PrefactorScaling -/
section




/-! Exact homogeneous scaling of the prefactor and the reindexed endpoints. -/
noncomputable section
namespace HardyNearZeros.Numerator2PrefactorScaling
open Numerator2Prefactor Numerator2PrimeIntervalRanges ResonatorExpansion

theorem power_wave (x δ : ℝ) : power x δ = (x : ℂ) * wave x (-δ) := by
  unfold power wave
  congr 1
  push_cast
  ring

theorem power_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (δ : ℝ) :
    power (x * y) δ = power x δ * power y δ := by
  rw [power_wave, power_wave, power_wave, wave_mul hx hy]
  push_cast
  ring

theorem value_scale {u A B : ℝ} (hu : 0 < u) (hA : 0 < A) (hB : 0 < B) (δ : ℝ) :
    value (u * A) (u * B) δ = power u δ * value A B δ := by
  rw [value, power_mul hu hA, power_mul hu hB, value]
  ring

theorem upper_reindexed {e : ℕ} (he : 0 < e) (T : ℝ) (m b j : ℕ) :
    intervalUpper (T / (2 * Real.pi)) ((e * j : ℕ) : ℝ) m ((e * b : ℕ) : ℝ) =
      ((b : ℝ) / (m : ℝ)) * Numerator2Candidate.upperEndpoint T j := by
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  unfold intervalUpper Numerator2Candidate.upperEndpoint
  push_cast
  field_simp

theorem bulk_reindexed {e : ℕ} (he : 0 < e) (T : ℝ) (m b j : ℕ) :
    bulkLower (T / (2 * Real.pi)) ((e * j : ℕ) : ℝ) m ((e * b : ℕ) : ℝ) =
      ((b : ℝ) / (m : ℝ)) * (Numerator2Candidate.upperEndpoint T j / 2) := by
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  unfold bulkLower Numerator2Candidate.upperEndpoint
  push_cast
  field_simp

theorem high_reindexed {c : ℝ} (hc : c < 1) {e j : ℕ} (he : 0 < e) (hj : 0 < j) (m b : ℕ) :
    highLower c ((e * j : ℕ) : ℝ) m ((e * b : ℕ) : ℝ) =
      ((b : ℝ) / (m : ℝ)) * Numerator2Candidate.lowerEndpoint c e j := by
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast hj
  have hd : 0 < 1 - c := sub_pos.mpr hc
  have hp : (e : ℝ) ^ (c / (1 - c)) * (e : ℝ) = (e : ℝ) ^ (1 / (1 - c)) := by
    nth_rw 2 [← Real.rpow_one (e : ℝ)]
    rw [← Real.rpow_add he0]
    congr 1
    field_simp [hd.ne']
    ring
  unfold highLower Numerator2Candidate.lowerEndpoint
  push_cast
  rw [Real.mul_rpow he0.le hj0.le]
  calc
    _ = ((b : ℝ) / (m : ℝ)) * ((j : ℝ) ^ (c / (1 - c)) *
        ((e : ℝ) ^ (c / (1 - c)) * (e : ℝ))) := by ring
    _ = _ := by rw [hp]

end HardyNearZeros.Numerator2PrefactorScaling
end
end

/-! ## HardyNearZeros.Numerator2ZeroRanges -/
section




/-! Zeros Result 2's rational-base and height hypotheses follow from P2's
actual ranges. Thresholds depend on c; no range premise is added to P2. -/
noncomputable section
namespace HardyNearZeros.Numerator2ZeroRanges
open Filter
open scoped Topology

theorem eventually_cutoff_product {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 0 ≤ N → N ≤ T ^ (c / 4) →
      Numerator1Expansion.upperCutoff T (1 - c) * N ≤ T / 50 := by
  have hlim := (tendsto_rpow_atTop (by linarith : 0 < 3 * c / 4)).eventually_ge_atTop 50
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlim] with T hT hpow
  intro N hN hNT
  have hT0 : 0 < T := by linarith
  have hK : Numerator1Expansion.upperCutoff T (1 - c) ≤ T ^ (1 - c) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_gt_three]
  have hprod : Numerator1Expansion.upperCutoff T (1 - c) * N ≤ T ^ (1 - 3 * c / 4) := by
    calc
      _ ≤ T ^ (1 - c) * T ^ (c / 4) := mul_le_mul hK hNT hN (Real.rpow_nonneg hT0.le _)
      _ = _ := by rw [← Real.rpow_add hT0]; congr 1; ring
  have he : T ^ (1 - 3 * c / 4) * T ^ (3 * c / 4) = T := by
    rw [← Real.rpow_add hT0, show (1 - 3 * c / 4) + 3 * c / 4 = 1 by ring, Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hT0.le (1 - 3 * c / 4))
  rw [he] at hh
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr (by nlinarith)

theorem ratio_range {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hNT : N ≤ T)
    (hprod : Numerator1Expansion.upperCutoff T (1 - c) * N ≤ T / 50)
    {m n k : ℕ} (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N)
    (hk : k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c))) :
    1 / (50 * T) ≤ Numerator2Expansion.ratio m n k ∧
      Numerator2Expansion.ratio m n k ≤ T / 50 := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hmN : (m : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2
  have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
  have hK0 : 0 ≤ Numerator1Expansion.upperCutoff T (1 - c) := Real.rpow_nonneg (by positivity) _
  have hkK : (k : ℝ) ≤ Numerator1Expansion.upperCutoff T (1 - c) :=
    (Nat.le_floor_iff hK0).mp (Finset.mem_Icc.mp hk).2
  have hkm : 1 ≤ (k : ℝ) * (m : ℝ) := by nlinarith
  constructor
  · unfold Numerator2Expansion.ratio
    apply (div_le_div_iff₀ (by positivity : 0 < 50 * T) (by linarith : 0 < (n : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_right hkm (show 0 ≤ 50 * T by linarith)]
  · exact (div_le_self (by positivity : 0 ≤ (k : ℝ) * (m : ℝ)) hn1).trans
      ((mul_le_mul hkK hmN (by positivity) hK0).trans hprod)

theorem moving_height_range {T c : ℝ} (hT : 4 ≤ T) (hc : c < 1)
    {k : ℕ} (hk : k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c))) :
    T ≤ max T (Numerator1Expansion.cutoffHeight (1 - c) k) ∧
      max T (Numerator1Expansion.cutoffHeight (1 - c) k) ≤ 2 * T := by
  exact ⟨le_max_left _ _, max_le (by linarith)
    (Numerator1Ranges.cutoff_height_le hT (sub_pos.mpr hc) hk)⟩

theorem eventually_ratio_range {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T ^ (c / 4) →
      ∀ m ∈ positiveIntegersUpTo N, ∀ n ∈ positiveIntegersUpTo N,
      ∀ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
      1 / (50 * T) ≤ Numerator2Expansion.ratio m n k ∧
        Numerator2Expansion.ratio m n k ≤ T / 50 := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_cutoff_product hc hc1] with T hT hprod
  intro N hN hNT m hm n hn k hk
  have hNT' := hNT.trans (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ T)
    (by linarith : c / 4 ≤ 1))
  exact ratio_range hT hN hNT' (hprod N (by linarith) hNT) hm hn hk

end HardyNearZeros.Numerator2ZeroRanges
end
end

/-! ## HardyNearZeros.Numerator2ZeroErrorArithmetic -/
section


/-! Exact normalized Z2 errors and their sum over the actual three indices.
This finite E1 calculation has no zero-formula or analytic hypothesis. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2ZeroErrorArithmetic
open Numerator1Arithmetic

def errorAtom (T N : ℝ) (m n k : ℕ) : ℝ :=
  Numerator1Expansion.coefficient N m n k *
    (Numerator2Expansion.ratio m n k * Real.log T + Real.sqrt T * (Real.log T) ^ 2) /
      Real.sqrt (Numerator2Expansion.ratio m n k)

def errorBudget (T N c : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo (Numerator1Expansion.upperCutoff T (1 - c)),
    ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, errorAtom T N m n k

theorem ratio_sqrt (m n k : ℕ) :
    Real.sqrt (Numerator2Expansion.ratio m n k) =
      Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) := by
  rw [Numerator2Expansion.ratio, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]

theorem main_coefficient (N : ℝ) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    Numerator1Expansion.coefficient N m n k * Real.sqrt (Numerator2Expansion.ratio m n k) =
      (m : ℝ) * pairWeight N m n := by
  rw [ratio_sqrt]
  unfold Numerator1Expansion.coefficient pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (Nat.cast_nonneg m)]

theorem inverse_coefficient (N : ℝ) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    Numerator1Expansion.coefficient N m n k / Real.sqrt (Numerator2Expansion.ratio m n k) =
      ((n : ℝ) / (k : ℝ)) * pairWeight N m n := by
  rw [ratio_sqrt]
  unfold Numerator1Expansion.coefficient pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem errorAtom_eq (T N : ℝ) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    errorAtom T N m n k = pairWeight N m n *
      ((m : ℝ) * Real.log T + (n : ℝ) / (k : ℝ) * Real.sqrt T * (Real.log T) ^ 2) := by
  have hx : 0 < Numerator2Expansion.ratio m n k := by
    unfold Numerator2Expansion.ratio
    positivity
  have hs : Real.sqrt (Numerator2Expansion.ratio m n k) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have he : errorAtom T N m n k =
      (Numerator1Expansion.coefficient N m n k * Real.sqrt (Numerator2Expansion.ratio m n k)) * Real.log T +
        (Numerator1Expansion.coefficient N m n k / Real.sqrt (Numerator2Expansion.ratio m n k)) *
          Real.sqrt T * (Real.log T) ^ 2 := by
    unfold errorAtom
    have hh := Real.sq_sqrt hx.le
    field_simp
    nlinarith only [congrArg
      (fun z : ℝ => z * (Numerator1Expansion.coefficient N m n k * Real.log T)) hh]
  rw [he, main_coefficient N hm hn hk, inverse_coefficient N hm hn hk]
  ring

theorem errorBudget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hc1 : c < 1) :
    errorBudget T N c ≤
      N * (T ^ (1 - c) * Real.log T + 2 * Real.sqrt T * (Real.log T) ^ 3) *
        (coefficientSum N) ^ 2 := by
  let K := Numerator1Expansion.upperCutoff T (1 - c)
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hKT := Numerator1Ranges.cutoff_le_T hT (by linarith : 0 ≤ 1 - c) (by linarith : 1 - c ≤ 1)
  have hK1 := Numerator1Ranges.cutoff_one_le hT (by linarith : 0 ≤ 1 - c)
  have hlog := LandauEndpointCorrection.log_height_ge_one hT
  have hsum := Numerator1Ranges.harmonic_cutoff_le hT hK1 hKT
  have hKpow : K ≤ T ^ (1 - c) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_gt_three]
  have hcardK : ((positiveIntegersUpTo K).card : ℝ) ≤ K := by
    simpa [positiveIntegersUpTo, Nat.card_Icc] using Nat.floor_le hK0
  have hcard := hcardK.trans hKpow
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo K, ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N, pairWeight N m n *
          (N * Real.log T + N / (k : ℝ) * Real.sqrt T * (Real.log T) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
      have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
      have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
      have hmN : (m : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2
      have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
      rw [errorAtom_eq T N hm0 hn0 hk0]
      apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg N m n)
      gcongr
    _ = ((positiveIntegersUpTo K).card : ℝ) * (N * Real.log T * (coefficientSum N) ^ 2) +
        (N * Real.sqrt T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2) *
          ∑ k ∈ positiveIntegersUpTo K, 1 / (k : ℝ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hf (k : ℕ) : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          pairWeight N m n * (N / (k : ℝ) * Real.sqrt T * (Real.log T) ^ 2)) =
          N * Real.sqrt T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 * (1 / (k : ℝ)) := by
        simp_rw [← Finset.sum_mul]
        rw [pairWeight_sum]
        ring
      simp_rw [hf]
      rw [← Finset.mul_sum]
      have hh : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          pairWeight N m n * (N * Real.log T)) = N * Real.log T * (coefficientSum N) ^ 2 := by
        simp_rw [← Finset.sum_mul]
        rw [pairWeight_sum]
        ring
      simp [hh, nsmul_eq_mul]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ N * Real.log T * (coefficientSum N) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsum
        (show 0 ≤ N * Real.sqrt T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 by positivity)
      nlinarith only [h1, h2]

end HardyNearZeros.Numerator2ZeroErrorArithmetic
end
end
