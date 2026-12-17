import HardyNearZeros.Numerator1Expansion
import HardyNearZeros.LandauSampleRectangle

/-! The endpoint atoms from the moving cutoff fit Proposition 1's stated
error scale. This is a finite positive-coefficient argument, independent
of C06 and of any numerator approximation hypothesis. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1EndpointBound
open Numerator1Expansion

def coefficientMass (N K : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo K, ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, coefficient N m n k

theorem coefficient_nonneg (N : ℝ) (m n k : ℕ) : 0 ≤ coefficient N m n k :=
  div_nonneg (mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n))
    (Real.sqrt_nonneg _)

theorem unweighted_sum_le {N : ℝ} (hN : 1 ≤ N) :
    (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ≤ Real.sqrt N * coefficientSum N := by
  unfold coefficientSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  calc
    _ = (resonatorCoeff N n / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by field_simp
    _ ≤ (resonatorCoeff N n / Real.sqrt (n : ℝ)) * Real.sqrt N :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnN)
        (div_nonneg (resonatorCoeff_nonneg N n) hs.le)
    _ = _ := by ring

theorem unweighted_square_le {N : ℝ} (hN : 1 ≤ N) :
    (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 ≤ N * (coefficientSum N) ^ 2 := by
  have hs : 0 ≤ ∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n :=
    Finset.sum_nonneg (fun n hn => resonatorCoeff_nonneg N n)
  have hh := pow_le_pow_left₀ hs (unweighted_sum_le hN) 2
  simpa only [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ N)] using hh

theorem coefficientMass_le {N K : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K) :
    coefficientMass N K ≤ K * N * (coefficientSum N) ^ 2 := by
  have hpair : (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      resonatorCoeff N m * resonatorCoeff N n) =
      (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
  have hcard : ((positiveIntegersUpTo K).card : ℝ) ≤ K := by
    simpa [positiveIntegersUpTo, Nat.card_Icc] using Nat.floor_le hK
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo K, ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N m * resonatorCoeff N n := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact div_le_self (mul_nonneg (resonatorCoeff_nonneg N m) (resonatorCoeff_nonneg N n))
        (Real.one_le_sqrt.mpr hk1)
    _ = ((positiveIntegersUpTo K).card : ℝ) *
        (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 := by simp [hpair]
    _ ≤ K * (∑ n ∈ positiveIntegersUpTo N, resonatorCoeff N n) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (unweighted_square_le hN) hK
      simpa only [mul_assoc] using hh

theorem cutoff_mul_N_le {T N c : ℝ} (hT : 1 ≤ T) (hN : 0 ≤ N) (hc : 0 ≤ c)
    (hNT : N ≤ T ^ (1 - c)) : upperCutoff T c * N ≤ T := by
  have hT0 : 0 < T := by linarith
  have hbase : T / Real.pi ≤ T := (div_le_iff₀ Real.pi_pos).mpr (by
    have hp := Real.pi_gt_three
    nlinarith)
  have hK : upperCutoff T c ≤ T ^ c :=
    Real.rpow_le_rpow (div_nonneg hT0.le Real.pi_pos.le) hbase hc
  calc
    _ ≤ T ^ c * T ^ (1 - c) := mul_le_mul hK hNT hN (Real.rpow_nonneg hT0.le _)
    _ = T := by rw [← Real.rpow_add hT0, show c + (1 - c) = 1 by ring, Real.rpow_one]

/-- The full lower-endpoint contribution is at most 2D times the paper's
T*(log T)^2*Q(N)^2 scale, uniformly in c,N and the shift. -/
theorem endpoint_error_le {T N c D : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 ≤ c)
    (hNT : N ≤ T ^ (1 - c)) (hD : 0 ≤ D) :
    D * Real.log (2 * T) * coefficientMass N (upperCutoff T c) ≤
      2 * D * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one hT
  have hlog2 : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hT0.ne']
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ T)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hmass : coefficientMass N (upperCutoff T c) ≤ T * (coefficientSum N) ^ 2 :=
    (coefficientMass_le hN (Real.rpow_nonneg (by positivity) c)).trans
      (mul_le_mul_of_nonneg_right (cutoff_mul_N_le (by linarith) (by linarith) hc hNT) (sq_nonneg _))
  calc
    _ ≤ D * Real.log (2 * T) * (T * (coefficientSum N) ^ 2) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg hD hlog0)
    _ ≤ _ := by
      have hh : Real.log (2 * T) ≤ 2 * (Real.log T) ^ 2 := by nlinarith
      have hprod := mul_le_mul_of_nonneg_left hh
        (mul_nonneg (mul_nonneg hD hT0.le) (sq_nonneg (coefficientSum N)))
      nlinarith

end HardyNearZeros.Numerator1EndpointBound
