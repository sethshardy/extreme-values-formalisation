import HardyNearZeros.Numerator1Ranges
import HardyNearZeros.ResonatorExpansion
import HardyNearZeros.Numerator1Curvature

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator1ErrorParts -/
section


/-! Exact separation of the three C06 errors in the actual numerator
budget. None of the three components is assumed small. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1ErrorParts
open Numerator1Expansion Numerator1Arithmetic

def firstError (A x : ℝ) : ℝ := x * Real.log (2 * x * A) * Real.log (Real.log (3 * x))
def distanceError (A x : ℝ) : ℝ := Real.log x * min A (x / otherPrimePowerDistance x)
def logError (A x : ℝ) : ℝ := Real.log (2 * A) * min A (1 / Real.log x)

def componentAtom (f : ℝ → ℝ → ℝ) (T N c : ℝ) (m n k : ℕ) : ℝ :=
  if m = k * n then 0 else coefficient N m n k *
    ((f (max T (cutoffHeight c k)) (LandauConjugate.base (ratio m n k)) +
      f (2 * T) (LandauConjugate.base (ratio m n k))) /
        Real.sqrt (LandauConjugate.base (ratio m n k)))

def budget (f : ℝ → ℝ → ℝ) (T N c : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, componentAtom f T N c m n k

theorem errorAtom_split (T N c : ℝ) (m n k : ℕ) :
    Numerator1Landau.errorAtom T N c m n k =
      componentAtom firstError T N c m n k + componentAtom distanceError T N c m n k +
        componentAtom logError T N c m n k := by
  unfold Numerator1Landau.errorAtom componentAtom
  split_ifs <;> (try simp only [PaperDeductions.landauError, firstError, distanceError, logError]) <;> ring

theorem rawErrorBudget_split (T N c : ℝ) : Numerator1Landau.rawErrorBudget T N c =
    budget firstError T N c + budget distanceError T N c + budget logError T N c := by
  simp only [Numerator1Landau.rawErrorBudget, budget, errorAtom_split, Finset.sum_add_distrib]

theorem harmonic_majorant_sum (N K A : ℝ) :
    (∑ k ∈ positiveIntegersUpTo K, ∑ m ∈ positiveIntegersUpTo N,
      ∑ n ∈ positiveIntegersUpTo N, (A / (k : ℝ)) * pairWeight N m n) =
        A * (∑ k ∈ positiveIntegersUpTo K, 1 / (k : ℝ)) * (coefficientSum N) ^ 2 := by
  simp_rw [← Finset.mul_sum]
  rw [pairWeight_sum, ← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem constant_majorant_sum {N K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    (∑ k ∈ positiveIntegersUpTo K, ∑ m ∈ positiveIntegersUpTo N,
      ∑ n ∈ positiveIntegersUpTo N, A * pairWeight N m n) ≤
        A * K * (coefficientSum N) ^ 2 := by
  simp_rw [← Finset.mul_sum]
  rw [pairWeight_sum]
  have hcard : ((positiveIntegersUpTo K).card : ℝ) ≤ K := by
    simpa [positiveIntegersUpTo, Nat.card_Icc] using Nat.floor_le hK
  have hh := mul_le_mul_of_nonneg_right hcard (mul_nonneg hA (sq_nonneg (coefficientSum N)))
  simpa [mul_assoc, mul_left_comm, mul_comm] using hh

end HardyNearZeros.Numerator1ErrorParts
end
end

/-! ## HardyNearZeros.Numerator1DistanceError -/
section


/-! Separate the distance errors by frequency sign. The m>kn contribution
is controlled by the checked rational-distance bound. The m<kn budget is
left explicit for the paper's coprime residue-class argument. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1DistanceError
open Numerator1Expansion Numerator1EndpointBound Numerator1Arithmetic Numerator1Ranges Numerator1ErrorParts

def negativeDistanceBudget (T N c : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, if m < k * n then componentAtom distanceError T N c m n k else 0

def positiveDistanceBudget (T N c : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, if k * n < m then componentAtom distanceError T N c m n k else 0

theorem distanceBudget_split (T N c : ℝ) : budget distanceError T N c =
    negativeDistanceBudget T N c + positiveDistanceBudget T N c := by
  simp only [budget, negativeDistanceBudget, positiveDistanceBudget, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rcases lt_trichotomy m (k * n) with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · simp [h, componentAtom]
  · simp [h, not_lt_of_ge h.le]

theorem positiveDistanceAtom_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c)
    (hNT : N ≤ T ^ (1 - c)) {m n k : ℕ}
    (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N)
    (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) :
    (if k * n < m then componentAtom distanceError T N c m n k else 0) ≤
      (2 * N ^ 2 * Real.log T / (k : ℝ)) * pairWeight N m n := by
  have hw := pairWeight_nonneg N m n
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  by_cases hlt : k * n < m
  · have he : m ≠ k * n := Ne.symm hlt.ne
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
    have hmR : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmN : (m : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2
    obtain ⟨hb, hbT⟩ := base_range hT hN hc.le hNT hm hn hk he
    have hlogb : 0 ≤ Real.log (LandauConjugate.base (ratio m n k)) := (Real.log_pos hb).le
    have hlogbT := Real.log_le_log (by linarith : 0 < LandauConjugate.base (ratio m n k)) hbT
    have hd : LandauConjugate.base (ratio m n k) /
        otherPrimePowerDistance (LandauConjugate.base (ratio m n k)) ≤ (m : ℝ) := by
      rw [base_above hm0 hn0 hk0 hlt.le]
      simpa only [otherPrimePowerDistance, HardySupport.PrimePowerDistance.otherPrimePowers] using
        HardySupport.PrimePowerDistance.ratio_over_distance_le m (k * n) (by positivity)
    have hpart (A : ℝ) : distanceError A (LandauConjugate.base (ratio m n k)) ≤
        Real.log (LandauConjugate.base (ratio m n k)) * (m : ℝ) := by
      exact (mul_le_mul_of_nonneg_left (min_le_right A _) hlogb).trans
        (mul_le_mul_of_nonneg_left hd hlogb)
    have hpoly : (k : ℝ) * (m : ℝ) * (n : ℝ) ≤ N ^ 2 := by
      have hkn : (k : ℝ) * (n : ℝ) ≤ m := by exact_mod_cast hlt.le
      have hp := mul_le_mul_of_nonneg_left hkn hmR
      nlinarith
    simp only [if_pos hlt, componentAtom, if_neg he]
    calc
      _ ≤ coefficient N m n k * ((2 * Real.log (LandauConjugate.base (ratio m n k)) * (m : ℝ)) /
          Real.sqrt (LandauConjugate.base (ratio m n k))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by linarith [hpart (max T (cutoffHeight c k)), hpart (2 * T)]) (Real.sqrt_nonneg _))
          (coefficient_nonneg N m n k)
      _ = 2 * Real.log (LandauConjugate.base (ratio m n k)) *
          (coefficient N m n k / Real.sqrt (LandauConjugate.base (ratio m n k))) * (m : ℝ) := by ring
      _ = 2 * Real.log (LandauConjugate.base (ratio m n k)) * (pairWeight N m n * (n : ℝ)) * (m : ℝ) := by
        rw [scaled_coefficient_above N hm0 hn0 hk0 hlt.le]
      _ ≤ 2 * Real.log T * (pairWeight N m n * (n : ℝ)) * (m : ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hlogbT
          (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * pairWeight N m n) hnR) hmR)
        convert hh using 1 <;> ring
      _ ≤ _ := by
        have hh := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly (mul_nonneg (by positivity : 0 ≤ 2 * Real.log T) hw)) hkR.le
        convert hh using 1 <;> field_simp <;> ring
  · simp only [if_neg hlt]
    positivity

theorem positiveDistanceBudget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1)
    (hNc : N ≤ T ^ c) (hNT : N ≤ T ^ (1 - c)) : positiveDistanceBudget T N c ≤
      4 * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hH := harmonic_cutoff_le hT (cutoff_one_le hT hc.le) (cutoff_le_T hT hc.le hc1)
  have hNsq := N_sq_le_T (by linarith : 1 ≤ T) (by linarith : 0 ≤ N) hNc hNT
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          (2 * N ^ 2 * Real.log T / (k : ℝ)) * pairWeight N m n := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => positiveDistanceAtom_le hT hN hc hNT hm hn hk)
    _ = (2 * N ^ 2 * Real.log T) *
        (∑ k ∈ positiveIntegersUpTo (upperCutoff T c), 1 / (k : ℝ)) * (coefficientSum N) ^ 2 :=
      harmonic_majorant_sum N (upperCutoff T c) _
    _ ≤ 4 * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2 * N ^ 2 * Real.log T))
        (sq_nonneg (coefficientSum N))
      convert hh using 1 <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hNsq
        (mul_nonneg (by positivity : 0 ≤ 4 * (Real.log T) ^ 2) (sq_nonneg (coefficientSum N)))
      convert hh using 1 <;> ring

end HardyNearZeros.Numerator1DistanceError
end
end

/-! ## HardyNearZeros.Numerator1FirstError -/
section


/-! The first classical Landau error in Proposition 1 fits the complete
T*(log T)^2*Q(N)^2 scale. No classical admission is used in this bound. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1FirstError
open Numerator1Expansion Numerator1EndpointBound Numerator1Arithmetic Numerator1Ranges Numerator1ErrorParts

theorem firstError_le {T A x : ℝ} (hT : 4 ≤ T) (hTA : T ≤ A) (hAT : A ≤ 2 * T)
    (hx : 1 < x) (hxT : x ≤ T) : firstError A x ≤ 12 * x * (Real.log T) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have hlogT : 0 ≤ Real.log T := by
    have hh := LandauEndpointCorrection.log_height_ge_one hT
    linarith
  have harg : 2 * x * A ≤ 4 * T ^ 2 := by
    have hh := mul_le_mul hxT hAT hA0.le hT0.le
    nlinarith
  have hlog1 : Real.log (2 * x * A) ≤ 4 * Real.log T := by
    have hh := Real.log_le_log (by positivity : 0 < 2 * x * A) harg
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hT0.ne'), Real.log_pow] at hh
    norm_num at hh
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hT
    nlinarith
  have hlog2 : Real.log (Real.log (3 * x)) ≤ 3 * Real.log T := by
    have h3x : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    have hxt := Real.log_le_log hx0 hxT
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : 3 ≤ T)
    apply (Real.log_le_self h3x).trans
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx0.ne']
    linarith
  have hll : 0 ≤ Real.log (Real.log (3 * x)) :=
    LandauRegularSharp.log_log_three_pos.le.trans (LandauRegularSharp.log_log_lower hx)
  have hp := mul_le_mul hlog1 hlog2 hll (by positivity : 0 ≤ 4 * Real.log T)
  have hh := mul_le_mul_of_nonneg_left hp hx0.le
  unfold firstError
  convert hh using 1 <;> ring

theorem firstAtom_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c)
    (hNT : N ≤ T ^ (1 - c)) {m n k : ℕ}
    (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N)
    (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) :
    componentAtom firstError T N c m n k ≤
      (24 * N * (Real.log T) ^ 2) * pairWeight N m n := by
  have hw := pairWeight_nonneg N m n
  by_cases he : m = k * n
  · simp only [componentAtom, if_pos he]
    positivity
  · obtain ⟨hb, hbT⟩ := base_range hT hN hc.le hNT hm hn hk he
    have hheight := cutoff_height_le hT hc hk
    have hmax : max T (cutoffHeight c k) ≤ 2 * T := max_le (by linarith) hheight
    have h1 := firstError_le hT (le_max_left T (cutoffHeight c k)) hmax hb hbT
    have h2 := firstError_le hT (by linarith : T ≤ 2 * T) le_rfl hb hbT
    have hs := sqrt_coefficient_le (N := N) (m := m) (n := n) (k := k)
      (by have := (Finset.mem_Icc.mp hm).1; omega)
      (by have := (Finset.mem_Icc.mp hn).1; omega)
      (by have := (Finset.mem_Icc.mp hk).1; omega)
      ((Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2)
      ((Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2)
    simp only [componentAtom, if_neg he]
    calc
      _ ≤ coefficient N m n k * ((24 * LandauConjugate.base (ratio m n k) *
          (Real.log T) ^ 2) / Real.sqrt (LandauConjugate.base (ratio m n k))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [h1, h2])
          (Real.sqrt_nonneg _)) (coefficient_nonneg N m n k)
      _ = 24 * (Real.log T) ^ 2 * (coefficient N m n k *
          (LandauConjugate.base (ratio m n k) / Real.sqrt (LandauConjugate.base (ratio m n k)))) := by ring
      _ = 24 * (Real.log T) ^ 2 *
          (coefficient N m n k * Real.sqrt (LandauConjugate.base (ratio m n k))) := by rw [Real.div_sqrt]
      _ ≤ 24 * (Real.log T) ^ 2 * (N * pairWeight N m n) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

theorem firstBudget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c)
    (hNT : N ≤ T ^ (1 - c)) : budget firstError T N c ≤
      24 * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  have hK : 0 ≤ upperCutoff T c := Real.rpow_nonneg (by positivity) _
  have hsum : budget firstError T N c ≤
      ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N, (24 * N * (Real.log T) ^ 2) * pairWeight N m n := by
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro m hm
    exact Finset.sum_le_sum (fun n hn => firstAtom_le hT hN hc hNT hm hn hk)
  have hconst := constant_majorant_sum (N := N) hK
    (by positivity : 0 ≤ 24 * N * (Real.log T) ^ 2)
  have hKN := cutoff_mul_N_le (by linarith : 1 ≤ T) (by linarith : 0 ≤ N) hc.le hNT
  refine (hsum.trans hconst).trans ?_
  have hh := mul_le_mul_of_nonneg_right hKN
    (mul_nonneg (by positivity : 0 ≤ 24 * (Real.log T) ^ 2) (sq_nonneg (coefficientSum N)))
  convert hh using 1 <;> ring

end HardyNearZeros.Numerator1FirstError
end
end

/-! ## HardyNearZeros.Numerator1LogError -/
section


/-! The reciprocal-logarithm error of C06, in both frequency directions,
is bounded in Proposition 1's scale using the rational logarithm gap and
Mathlib's harmonic bound. No classical admission is used. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1LogError
open Numerator1Expansion Numerator1EndpointBound Numerator1Arithmetic Numerator1Ranges Numerator1ErrorParts

theorem logError_le {T A x : ℝ} (hT : 4 ≤ T) (hTA : T ≤ A) (hAT : A ≤ 2 * T)
    (hx : 1 < x) : logError A x ≤ 3 * Real.log T * (1 / Real.log x) := by
  have hA0 : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hinv : 0 ≤ 1 / Real.log x := (one_div_pos.mpr (Real.log_pos hx)).le
  exact (mul_le_mul_of_nonneg_left (min_le_right A (1 / Real.log x)) hlogA).trans
    (mul_le_mul_of_nonneg_right (height_log_le hT hA0 hAT) hinv)

theorem logAtom_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c)
    (hNT : N ≤ T ^ (1 - c)) {m n k : ℕ}
    (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N)
    (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) :
    componentAtom logError T N c m n k ≤
      (12 * N ^ 2 * Real.log T / (k : ℝ)) * pairWeight N m n := by
  have hw := pairWeight_nonneg N m n
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  by_cases he : m = k * n
  · simp only [componentAtom, if_pos he]
    positivity
  · obtain ⟨hb, hbT⟩ := base_range hT hN hc.le hNT hm hn hk he
    have hheight := cutoff_height_le hT hc hk
    have hmax : max T (cutoffHeight c k) ≤ 2 * T := max_le (by linarith) hheight
    have h1 := logError_le hT (le_max_left T (cutoffHeight c k)) hmax hb
    have h2 := logError_le hT (by linarith : T ≤ 2 * T) le_rfl hb
    have hs := log_factor_le (N := N) (m := m) (n := n) (k := k)
      (by have := (Finset.mem_Icc.mp hm).1; omega)
      (by have := (Finset.mem_Icc.mp hn).1; omega)
      (by have := (Finset.mem_Icc.mp hk).1; omega)
      ((Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2) he
    simp only [componentAtom, if_neg he]
    calc
      _ ≤ coefficient N m n k * ((6 * Real.log T *
          (1 / Real.log (LandauConjugate.base (ratio m n k)))) /
            Real.sqrt (LandauConjugate.base (ratio m n k))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [h1, h2])
          (Real.sqrt_nonneg _)) (coefficient_nonneg N m n k)
      _ = 6 * Real.log T * (coefficient N m n k /
          Real.sqrt (LandauConjugate.base (ratio m n k)) *
            (1 / Real.log (LandauConjugate.base (ratio m n k)))) := by ring
      _ ≤ 6 * Real.log T * ((2 * N ^ 2 / (k : ℝ)) * pairWeight N m n) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

theorem logBudget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1)
    (hNc : N ≤ T ^ c) (hNT : N ≤ T ^ (1 - c)) : budget logError T N c ≤
      24 * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hH := harmonic_cutoff_le hT (cutoff_one_le hT hc.le) (cutoff_le_T hT hc.le hc1)
  have hNsq := N_sq_le_T (by linarith : 1 ≤ T) (by linarith : 0 ≤ N) hNc hNT
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          (12 * N ^ 2 * Real.log T / (k : ℝ)) * pairWeight N m n := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => logAtom_le hT hN hc hNT hm hn hk)
    _ = (12 * N ^ 2 * Real.log T) *
        (∑ k ∈ positiveIntegersUpTo (upperCutoff T c), 1 / (k : ℝ)) * (coefficientSum N) ^ 2 :=
      harmonic_majorant_sum N (upperCutoff T c) _
    _ ≤ 24 * N ^ 2 * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 12 * N ^ 2 * Real.log T))
        (sq_nonneg (coefficientSum N))
      convert hh using 1 <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hNsq
        (mul_nonneg (by positivity : 0 ≤ 24 * (Real.log T) ^ 2) (sq_nonneg (coefficientSum N)))
      convert hh using 1 <;> ring

end HardyNearZeros.Numerator1LogError
end
end

/-! ## HardyNearZeros.Numerator1ErrorReduction -/
section




/-! Proposition 1's actual numerator approximation with only the explicit
prime-power-distance budget left to bound. This does not assume that budget
is small and does not assert the completed numerator proposition. -/
noncomputable section
namespace HardyNearZeros.Numerator1ErrorReduction
open Numerator1ErrorParts Numerator1Landau

theorem norm_actual_raw_distance_only (hRH : RiemannHypothesis) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ T c N δ : ℝ, 4 ≤ T → 0 < c → c ≤ 1 →
      1 ≤ N → N ≤ T ^ c → N ≤ T ^ (1 - c) → ∀ Z : ZeroSample T, Z.IsComplete →
        ‖firstNumerator Z N c δ - rawMain Z N c δ‖ ≤
          C * budget distanceError T N c + E * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨C, D, hC, hD, h⟩ := norm_actual_raw_endpoint_absorbed hRH
  refine ⟨C, 48 * C + 2 * D, hC, by positivity, ?_⟩
  intro T c N δ hT hc hc1 hN hNc hNT Z hZ
  have hf := Numerator1FirstError.firstBudget_le hT hN hc hNT
  have hl := Numerator1LogError.logBudget_le hT hN hc hc1 hNc hNT
  have hh := h T c N δ hT hc hN hNT Z hZ
  rw [rawErrorBudget_split] at hh
  have herr : C * (budget firstError T N c + budget logError T N c) ≤
      48 * C * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hf hl) hC.le
    convert hm using 1 <;> ring
  refine hh.trans ?_
  nlinarith [herr]

/-- All errors except the m<kn distance sum are now in the paper's scale.
The remaining sum still requires the author's coprime residue argument. -/
theorem norm_actual_raw_negative_distance_only (hRH : RiemannHypothesis) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ T c N δ : ℝ, 4 ≤ T → 0 < c → c ≤ 1 →
      1 ≤ N → N ≤ T ^ c → N ≤ T ^ (1 - c) → ∀ Z : ZeroSample T, Z.IsComplete →
        ‖firstNumerator Z N c δ - rawMain Z N c δ‖ ≤
          C * Numerator1DistanceError.negativeDistanceBudget T N c +
            E * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨C, E, hC, hE, h⟩ := norm_actual_raw_distance_only hRH
  refine ⟨C, E + 4 * C, hC, by positivity, ?_⟩
  intro T c N δ hT hc hc1 hN hNc hNT Z hZ
  have hp := Numerator1DistanceError.positiveDistanceBudget_le hT hN hc hc1 hNc hNT
  have hh := h T c N δ hT hc hc1 hN hNc hNT Z hZ
  rw [Numerator1DistanceError.distanceBudget_split] at hh
  have herr := mul_le_mul_of_nonneg_left hp hC.le
  nlinarith [hh, herr]

/-- The same conclusion in the manuscript's epsilon-dependent N range.
Both error constants are still chosen before epsilon and the shift. -/
theorem norm_actual_raw_negative_distance_paper_range (hRH : RiemannHypothesis) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ T c ε N δ : ℝ, 4 ≤ T → 0 < c → c < 1 →
      0 < ε → 1 ≤ N → N ≤ T ^ (c - ε) → N ≤ T ^ (1 - c) →
        ∀ Z : ZeroSample T, Z.IsComplete →
          ‖firstNumerator Z N c δ - rawMain Z N c δ‖ ≤
            C * Numerator1DistanceError.negativeDistanceBudget T N c +
              E * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨C, E, hC, hE, h⟩ := norm_actual_raw_negative_distance_only hRH
  refine ⟨C, E, hC, hE, ?_⟩
  intro T c ε N δ hT hc hc1 hε hN hNε hNT Z hZ
  have hNc : N ≤ T ^ c := hNε.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ T) (by linarith : c - ε ≤ c))
  exact h T c N δ hT hc hc1.le hN hNc hNT Z hZ

end HardyNearZeros.Numerator1ErrorReduction
end
end

/-! ## HardyNearZeros.Numerator1NegativeDistance -/
section



/-! The remaining m<kn distance error in Proposition 1. The residue sum
is proved in ResidueBlocks, with its constant before all arithmetic data. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1NegativeDistance
open Numerator1Expansion Numerator1EndpointBound Numerator1Arithmetic Numerator1Ranges
open Numerator1ErrorParts Numerator1DistanceError

theorem rpow_le_pi_cutoff {T c : ℝ} (hT : 4 ≤ T) (hc1 : c ≤ 1) :
    T ^ c ≤ Real.pi * upperCutoff T c := by
  have hT0 : 0 < T := by linarith
  have he : T = Real.pi * (T / Real.pi) := by field_simp
  calc
    _ = (Real.pi * (T / Real.pi)) ^ c := congrArg (fun x : ℝ => x ^ c) he
    _ = Real.pi ^ c * upperCutoff T c := by rw [Real.mul_rpow Real.pi_pos.le (by positivity)]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by have := Real.pi_gt_three; linarith) hc1)
      (Real.rpow_nonneg (by positivity) _)

theorem negativeDistanceAtom_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c)
    (hNT : N ≤ T ^ (1 - c)) {m n k : ℕ}
    (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N)
    (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) :
    (if m < k * n then componentAtom distanceError T N c m n k else 0) ≤
      (2 * Real.log T * pairWeight N m n * (n : ℝ)) *
        (1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) := by
  have hw := pairWeight_nonneg N m n
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hdist (x : ℝ) : 0 < otherPrimePowerDistance x :=
    HardySupport.PrimePowerDistance.distance_pos x
  have hden : 0 < otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ)) :=
    hdist _
  by_cases hlt : m < k * n
  · have he : m ≠ k * n := hlt.ne
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    obtain ⟨hb, hbT⟩ := base_range hT hN hc.le hNT hm hn hk he
    have hlogb : 0 ≤ Real.log (LandauConjugate.base (ratio m n k)) := (Real.log_pos hb).le
    have hlogbT := Real.log_le_log (by linarith : 0 < LandauConjugate.base (ratio m n k)) hbT
    have hpart (A : ℝ) : distanceError A (LandauConjugate.base (ratio m n k)) ≤
        Real.log (LandauConjugate.base (ratio m n k)) *
          (LandauConjugate.base (ratio m n k) / otherPrimePowerDistance (LandauConjugate.base (ratio m n k))) :=
      mul_le_mul_of_nonneg_left (min_le_right A _) hlogb
    have halg : (coefficient N m n k / Real.sqrt (LandauConjugate.base (ratio m n k))) *
        (LandauConjugate.base (ratio m n k) / otherPrimePowerDistance (LandauConjugate.base (ratio m n k))) =
        pairWeight N m n * (n : ℝ) *
          (1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) := by
      rw [scaled_coefficient_below N hm0 hn0 hk0 hlt, base_below hm0 hn0 hk0 hlt]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
      have hdR := (hdist (((k * n : ℕ) : ℝ) / (m : ℝ))).ne'
      push_cast
      field_simp
      <;> ring
    simp only [if_pos hlt, componentAtom, if_neg he]
    calc
      _ ≤ coefficient N m n k * ((2 * Real.log (LandauConjugate.base (ratio m n k)) *
          (LandauConjugate.base (ratio m n k) / otherPrimePowerDistance (LandauConjugate.base (ratio m n k)))) /
            Real.sqrt (LandauConjugate.base (ratio m n k))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by linarith [hpart (max T (cutoffHeight c k)), hpart (2 * T)]) (Real.sqrt_nonneg _))
          (coefficient_nonneg N m n k)
      _ = 2 * Real.log (LandauConjugate.base (ratio m n k)) *
          ((coefficient N m n k / Real.sqrt (LandauConjugate.base (ratio m n k))) *
            (LandauConjugate.base (ratio m n k) / otherPrimePowerDistance (LandauConjugate.base (ratio m n k)))) := by ring
      _ = 2 * Real.log (LandauConjugate.base (ratio m n k)) * (pairWeight N m n * (n : ℝ) *
          (1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ)))) := by rw [halg]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hlogbT
          (show 0 ≤ 2 * pairWeight N m n * (n : ℝ) *
            (1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) by positivity)
        convert hh using 1 <;> ring
  · simp only [if_neg hlt]
    positivity

theorem weighted_residue_sum_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1)
    (hNc : N ≤ T ^ c) (hNT : N ≤ T ^ (1 - c)) {m n : ℕ}
    (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N) :
    (2 * Real.log T * pairWeight N m n * (n : ℝ)) *
      (∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
        1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) ≤
          (12 * (1 + Real.pi) * T * (Real.log T) ^ 2) * pairWeight N m n := by
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm0
  have hmN : (m : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2
  have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
  have hw := pairWeight_nonneg N m n
  have hlogT := LandauEndpointCorrection.log_height_ge_one hT
  have hK0 : 0 ≤ upperCutoff T c := Real.rpow_nonneg (by positivity) _
  have hmK : (m : ℝ) ≤ Real.pi * upperCutoff T c := hmN.trans (hNc.trans (rpow_le_pi_cutoff hT hc1))
  have hNleT : N ≤ T := hNT.trans (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ T) (by linarith))
  have hlogm : 1 + Real.log (m : ℝ) ≤ 2 * Real.log T := by
    have hh := Real.log_le_log (by linarith : 0 < (m : ℝ)) (hmN.trans hNleT)
    linarith
  have hres := ResidueBlocks.distance_sum_le hm0 hn0 (cutoff_one_le hT hc.le)
  have hscalar : 3 * (upperCutoff T c + (m : ℝ)) * (1 + Real.log (m : ℝ)) ≤
      6 * (1 + Real.pi) * upperCutoff T c * Real.log T := by
    have hh := mul_le_mul (show 3 * (upperCutoff T c + (m : ℝ)) ≤
        3 * ((1 + Real.pi) * upperCutoff T c) by nlinarith)
      hlogm (by have hh := Real.log_nonneg hm1; linarith)
      (show 0 ≤ 3 * ((1 + Real.pi) * upperCutoff T c) by positivity)
    convert hh using 1 <;> ring
  have hkn : upperCutoff T c * (n : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left hnN hK0).trans
      (cutoff_mul_N_le (by linarith) (by linarith) hc.le hNT)
  calc
    _ ≤ (2 * Real.log T * pairWeight N m n * (n : ℝ)) *
        (6 * (1 + Real.pi) * upperCutoff T c * Real.log T) :=
      mul_le_mul_of_nonneg_left (hres.trans hscalar) (by positivity)
    _ = (12 * (1 + Real.pi) * (Real.log T) ^ 2 * pairWeight N m n) *
        (upperCutoff T c * (n : ℝ)) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hkn
        (show 0 ≤ 12 * (1 + Real.pi) * (Real.log T) ^ 2 * pairWeight N m n by positivity)
      convert hh using 1 <;> ring

theorem negativeDistanceBudget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1)
    (hNc : N ≤ T ^ c) (hNT : N ≤ T ^ (1 - c)) : negativeDistanceBudget T N c ≤
      12 * (1 + Real.pi) * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N, (2 * Real.log T * pairWeight N m n * (n : ℝ)) *
          (1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => negativeDistanceAtom_le hT hN hc hNT hm hn hk)
    _ = ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        (2 * Real.log T * pairWeight N m n * (n : ℝ)) *
          (∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
            1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        (12 * (1 + Real.pi) * T * (Real.log T) ^ 2) * pairWeight N m n := by
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => weighted_residue_sum_le hT hN hc hc1 hNc hNT hm hn)
    _ = _ := by simp only [← Finset.mul_sum, pairWeight_sum]

/-- All three classical error components, in both frequency directions,
are now bounded in the actual raw budget of Proposition 1. -/
theorem rawErrorBudget_le {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1)
    (hNc : N ≤ T ^ c) (hNT : N ≤ T ^ (1 - c)) : Numerator1Landau.rawErrorBudget T N c ≤
      (64 + 12 * Real.pi) * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  rw [rawErrorBudget_split, distanceBudget_split]
  have hf := Numerator1FirstError.firstBudget_le hT hN hc hNT
  have hl := Numerator1LogError.logBudget_le hT hN hc hc1 hNc hNT
  have hp := positiveDistanceBudget_le hT hN hc hc1 hNc hNT
  have hn := negativeDistanceBudget_le hT hN hc hc1 hNc hNT
  nlinarith [hf, hl, hp, hn]

end HardyNearZeros.Numerator1NegativeDistance
end
end

/-! ## HardyNearZeros.Numerator1RawApproximation -/
section


/-! The actual first numerator is now approximated by explicit raw Landau
main terms in the full error scale. Reindexing those main terms into the
checked differentiable candidate remains necessary for Proposition 1. -/
noncomputable section
namespace HardyNearZeros.Numerator1RawApproximation

theorem uniform_raw_approximation (hRH : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ T c ε N δ : ℝ, 4 ≤ T → 0 < c → c < 1 → 0 < ε →
      1 ≤ N → N ≤ T ^ (c - ε) → N ≤ T ^ (1 - c) → ∀ Z : ZeroSample T, Z.IsComplete →
        ‖firstNumerator Z N c δ - Numerator1Landau.rawMain Z N c δ‖ ≤
          A * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨C, D, hC, hD, h⟩ := Numerator1Landau.norm_actual_raw_endpoint_absorbed hRH
  refine ⟨(64 + 12 * Real.pi) * C + 2 * D, by positivity, ?_⟩
  intro T c ε N δ hT hc hc1 hε hN hNε hNT Z hZ
  have hNc : N ≤ T ^ c := hNε.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ T) (by linarith : c - ε ≤ c))
  have hb := Numerator1NegativeDistance.rawErrorBudget_le hT hN hc hc1.le hNc hNT
  have hh := h T c N δ hT hc hN hNT Z hZ
  have hm := mul_le_mul_of_nonneg_left hb hC.le
  nlinarith [hh, hm]

end HardyNearZeros.Numerator1RawApproximation
end
end

/-! ## HardyNearZeros.Numerator1TaperIdentity -/
section



/-! The exact bulk/taper identity for the Landau weight after k=m'*l.
The bulk interval includes its endpoint; the taper is strictly above it. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1TaperIdentity
open Numerator1Expansion Numerator1Diagonal

theorem weight_split {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (2 * T - max T (cutoffHeight c (m * l))) / (2 * Real.pi) =
      (if (l : ℝ) ≤ Numerator1PrimeInput.cutoff T c (m : ℝ)
        then T / (2 * Real.pi) else 0) + Numerator1PositiveMainTerm.taper T c m l := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : (m * l : ℕ) ≤ bulkCutoff T c ↔
      (l : ℝ) ≤ Numerator1PrimeInput.cutoff T c (m : ℝ) := by
    simp only [Numerator1PrimeInput.cutoff, bulkCutoff, Nat.cast_mul]
    rw [le_div_iff₀ hmR, mul_comm]
  rw [cutoff_weight hT hc]
  simp only [he]
  simp only [Numerator1PositiveMainTerm.taper, Nat.cast_mul, mul_comm (m : ℝ) (l : ℝ)]
  by_cases hl : (l : ℝ) ≤ Numerator1PrimeInput.cutoff T c (m : ℝ)
  · simp [hl, not_lt_of_ge hl]
  · simp [hl, lt_of_not_ge hl]

theorem weighted_sum_split {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (F : ℕ → ℂ) :
    (∑ l ∈ positiveIntegersUpTo (Numerator1PositiveMainTerm.upperCutoff T c m),
      (((2 * T - max T (cutoffHeight c (m * l))) / (2 * Real.pi) : ℝ) : ℂ) * F l) =
      (T / (2 * Real.pi) : ℂ) *
        (∑ l ∈ positiveIntegersUpTo (Numerator1PrimeInput.cutoff T c (m : ℝ)), F l) +
      ∑ l ∈ positiveIntegersUpTo (Numerator1PositiveMainTerm.upperCutoff T c m),
        (Numerator1PositiveMainTerm.taper T c m l : ℂ) * F l := by
  classical
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hX : 0 ≤ Numerator1PrimeInput.cutoff T c (m : ℝ) := by
    unfold Numerator1PrimeInput.cutoff
    positivity
  have hXY : Numerator1PrimeInput.cutoff T c (m : ℝ) ≤
      Numerator1PositiveMainTerm.upperCutoff T c m :=
    div_le_div_of_nonneg_right (bulk_le_upper hT hc.le) hmR.le
  have hatom (l : ℕ) :
      (((2 * T - max T (cutoffHeight c (m * l))) / (2 * Real.pi) : ℝ) : ℂ) * F l =
      (T / (2 * Real.pi) : ℂ) *
        (if (l : ℝ) ≤ Numerator1PrimeInput.cutoff T c (m : ℝ) then F l else 0) +
      (Numerator1PositiveMainTerm.taper T c m l : ℂ) * F l := by
    rw [weight_split hT hc hm]
    split_ifs <;> push_cast <;> ring
  simp_rw [hatom]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    positive_indices_filter hX hXY]

theorem mainKernel_eq {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (δ : ℝ) :
    Numerator1PositiveMainTerm.mainKernel T c m n δ =
      ∑ l ∈ positiveIntegersUpTo (Numerator1PositiveMainTerm.upperCutoff T c m),
        ((-((2 * T - max T (cutoffHeight c (m * l))) / (2 * Real.pi) *
          ArithmeticFunction.vonMangoldt (l * n) / (l : ℝ)) : ℝ) : ℂ) *
          Numerator1PositiveSlice.phase (l * n) δ := by
  have h := weighted_sum_split hT hc hm (fun l =>
    ((-(ArithmeticFunction.vonMangoldt (l * n) / (l : ℝ)) : ℝ) : ℂ) *
      Numerator1PositiveSlice.phase (l * n) δ)
  simp only [Numerator1PositiveMainTerm.mainKernel, Numerator1PositiveMainTerm.weightedKernel]
  convert h.symm using 1 <;>
    (try simp only [Finset.mul_sum]) <;>
    (try congr 1) <;>
    (try apply Finset.sum_congr rfl) <;>
    (try intro l hl) <;>
    (try funext l) <;>
    (try simp only [Nat.mul_comm]) <;>
    push_cast <;> ring

end HardyNearZeros.Numerator1TaperIdentity
end
end

/-! ## HardyNearZeros.Numerator1NegativeCore -/
section





/-! Exact negative-frequency atoms for Proposition 1. The rational Mangoldt
factor vanishes outside m<kn, allowing the gcd and multiple reindexings to
retain every phase and the actual moving-cutoff Landau length. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1NegativeCore
open Numerator1Expansion Numerator1Arithmetic ResonatorExpansion

def length (T c : ℝ) (k : ℕ) : ℝ :=
  (2 * T - max T (cutoffHeight c k)) / (2 * Real.pi)

def core (T c δ : ℝ) (m n k : ℕ) : ℂ :=
  -((Real.sqrt ((m : ℝ) / (n : ℝ)) / (k : ℝ) : ℝ) : ℂ) * wave (ratio m n k) δ *
    (length T c k : ℂ)

def kernel (T c δ : ℝ) (m n : ℕ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), core T c δ m n k *
    (realVonMangoldt (((k * n : ℕ) : ℝ) / (m : ℝ)) : ℂ)

theorem mangoldt_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : realVonMangoldt x = 0 := by
  have hf : ⌊x⌋₊ ≤ 1 := by simpa only [Nat.floor_one] using Nat.floor_mono hx
  have hh : ⌊x⌋₊ = 0 ∨ ⌊x⌋₊ = 1 := by omega
  rcases hh with hh | hh <;> simp [realVonMangoldt, hh]

theorem scaled_pairWeight (N : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    pairWeight N m n * (m : ℝ) / (k : ℝ) =
      (resonatorCoeff N m * resonatorCoeff N n) *
        (Real.sqrt ((m : ℝ) / (n : ℝ)) / (k : ℝ)) := by
  rw [Real.sqrt_div (Nat.cast_nonneg m)]
  unfold pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  <;> ring_nf
  <;> simp only [Real.sq_sqrt (Nat.cast_nonneg m)]
  <;> ring

theorem atom_below (T N c δ : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    (if m < k * n then Numerator1MainSplit.offAtom T N c δ m n k else 0) =
      ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) *
        (core T c δ m n k * (realVonMangoldt (((k * n : ℕ) : ℝ) / (m : ℝ)) : ℂ)) := by
  classical
  by_cases hlt : m < k * n
  · rw [if_pos hlt]
    have hoff : Numerator1MainSplit.offAtom T N c δ m n k =
        -((coefficient N m n k /
          Real.sqrt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ) * wave (ratio m n k) δ *
          ((length T c k * realVonMangoldt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ) := by
      unfold Numerator1MainSplit.offAtom length
      push_cast
      ring
    rw [hoff, scaled_coefficient_below N hm hn hk hlt,
      scaled_pairWeight N hm hn hk, base_below hm hn hk hlt]
    unfold core
    push_cast
    ring
  · rw [if_neg hlt]
    have hx : ((k * n : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (le_of_not_gt hlt))
    rw [mangoldt_zero_of_le_one hx]
    simp

theorem kernel_common_factor (T c δ : ℝ) {d m n : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    kernel T c δ (d * m) (d * n) = kernel T c δ m n := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he1 : ((d * m : ℕ) : ℝ) / ((d * n : ℕ) : ℝ) = (m : ℝ) / (n : ℝ) := by
    push_cast
    field_simp
  unfold kernel
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have he2 : ratio (d * m) (d * n) k = ratio m n k := by
    unfold ratio
    push_cast
    field_simp
  have he3 : ((k * (d * n) : ℕ) : ℝ) / ((d * m : ℕ) : ℝ) =
      ((k * n : ℕ) : ℝ) / (m : ℝ) := by
    push_cast
    field_simp
  simp only [core, he1, he2, he3]

theorem wave_multiple {m n l : ℕ} (hm : 0 < m) (hn : 0 < n) (hl : 0 < l) (δ : ℝ) :
    wave (ratio m n (m * l)) δ = Numerator1PositiveSlice.phase (l * n) δ := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have he : ratio m n (m * l) = (((l * n : ℕ) : ℝ))⁻¹ := by
    unfold ratio
    push_cast
    field_simp
  rw [he]
  unfold wave Numerator1PositiveSlice.phase
  rw [Real.log_inv, Complex.ofReal_neg]
  congr 1
  ring

theorem core_multiple (T c δ : ℝ) {m n l : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hl : 0 < l) :
    core T c δ m n (m * l) =
      ((1 / Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        ((-(length T c (m * l) / (l : ℝ)) : ℝ) : ℂ) *
          Numerator1PositiveSlice.phase (l * n) δ := by
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : Real.sqrt ((m : ℝ) / (n : ℝ)) / ((m * l : ℕ) : ℝ) =
      (1 / Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) / (l : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg m)]
    push_cast
    field_simp
    <;> simp only [Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [core, wave_multiple hm hn hl, he]
  push_cast
  ring

theorem kernel_eq {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (δ : ℝ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    kernel T c δ m n =
      ((1 / Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Numerator1PositiveMainTerm.mainKernel T c m n δ := by
  rw [kernel, Numerator1Multiples.mangoldt_multiple_sum (by unfold upperCutoff; positivity) hm hcop,
    Numerator1TaperIdentity.mainKernel_eq hT hc hm n δ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl0 : 0 < l := by have := (Finset.mem_Icc.mp hl).1; omega
  rw [core_multiple T c δ hm hn hl0]
  dsimp only [length]
  push_cast
  ring

end HardyNearZeros.Numerator1NegativeCore
end
end

/-! ## HardyNearZeros.Numerator1BelowIdentity -/
section



/-! The exact m<kn main-term identification in Proposition 1, following
the manuscript's gcd extraction and k=m'*l support argument. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1BelowIdentity
open Numerator1Expansion Numerator1NegativeCore
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (nIndices weight)

theorem below_eq_weighted_kernel (T N c δ : ℝ) :
    Numerator1MainSplit.below T N c δ =
      ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * kernel T c δ m n := by
  classical
  unfold Numerator1MainSplit.below
  have hatom (k : ℕ) (hk : k ∈ positiveIntegersUpTo (upperCutoff T c))
      (m : ℕ) (hm : m ∈ positiveIntegersUpTo N)
      (n : ℕ) (hn : n ∈ positiveIntegersUpTo N) :=
    atom_below T N c δ (m := m) (n := n) (k := k)
      (by have := (Finset.mem_Icc.mp hm).1; omega)
      (by have := (Finset.mem_Icc.mp hn).1; omega)
      (by have := (Finset.mem_Icc.mp hk).1; omega)
  calc
    _ = ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) *
            (core T c δ m n k * (realVonMangoldt (((k * n : ℕ) : ℝ) / (m : ℝ)) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro m hm
      exact Finset.sum_congr rfl (fun n hn => hatom k hk m hm n hn)
    _ = _ := by
      simp only [kernel, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_comm]

theorem below_eq_candidate {T N c : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N)
    (hc : 0 < c) (δ : ℝ) :
    Numerator1MainSplit.below T N c δ = Numerator1PositiveMainTerm.value N T c δ := by
  rw [below_eq_weighted_kernel, Numerator1GCDWeights.weighted_sum_gcd hN]
  unfold Numerator1PositiveMainTerm.value
  simp only [Complex.ofReal_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : 0 < m := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    omega
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    omega
  have hcop : Nat.Coprime m n := (Finset.mem_filter.mp hn).2.symm
  rw [kernel_common_factor T c δ hd0 hm0 hn0, kernel_eq hT hc δ hm0 hn0 hcop]
  unfold weight
  push_cast
  ring

end HardyNearZeros.Numerator1BelowIdentity
end
end
