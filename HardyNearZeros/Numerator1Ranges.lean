import HardyNearZeros.LandauConjugate
import HardyNearZeros.Numerator1EndpointBound
import HardySupport.PrimePowerDistance
import HardyNearZeros.Numerator1Curvature

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator1Landau -/
section



/-! Apply C06 to every actual off-diagonal term in Proposition 1.
The remaining error is the explicit weighted sum of the three classical
Landau errors. Bounding that arithmetic budget and identifying this raw
main term with the checked finite candidate are still separate steps. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1Landau
open ResonatorExpansion Numerator1Expansion Numerator1EndpointBound

def mainAtom {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) (m n k : ℕ) : ℂ :=
  if m = k * n then (coefficient N m n k : ℂ) * cutoffSum Z c k 1 else
    -(coefficient N m n k : ℂ) * wave (ratio m n k) δ *
      (((2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) *
        realVonMangoldt (LandauConjugate.base (ratio m n k)) /
          Real.sqrt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ)

def errorAtom (T N c : ℝ) (m n k : ℕ) : ℝ :=
  if m = k * n then 0 else coefficient N m n k *
    ((PaperDeductions.landauError (max T (cutoffHeight c k)) (LandauConjugate.base (ratio m n k)) +
      PaperDeductions.landauError (2 * T) (LandauConjugate.base (ratio m n k))) /
        Real.sqrt (LandauConjugate.base (ratio m n k)))

def rawMain {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, mainAtom Z N c δ m n k

def rawErrorBudget (T N c : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, errorAtom T N c m n k

theorem ratio_pos {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    0 < ratio m n k := by unfold ratio; positivity

theorem ratio_eq_one {m n k : ℕ} (hn : 0 < n) (hk : 0 < k) (he : m = k * n) :
    ratio m n k = 1 := by
  simp only [ratio, he, Nat.cast_mul]
  exact div_self (by positivity)

theorem ratio_ne_one {m n k : ℕ} (hn : 0 < n) (hk : 0 < k) (he : m ≠ k * n) :
    ratio m n k ≠ 1 := by
  intro h
  have hh : (m : ℝ) = (k : ℝ) * (n : ℝ) := (div_eq_one_iff_eq (by positivity)).mp h
  exact he (by exact_mod_cast hh)

/-- The actual numerator is approximated by its explicit diagonal and
Landau main terms. All errors are displayed; the arithmetic budget is
not assumed small. Constants are chosen before T,c,N,delta and the sample. -/
theorem norm_actual_raw (hRH : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T c N δ : ℝ, 4 ≤ T → 0 < c →
      ∀ Z : ZeroSample T, Z.IsComplete →
        ‖firstNumerator Z N c δ - rawMain Z N c δ‖ ≤
          C * rawErrorBudget T N c + D * Real.log (2 * T) * coefficientMass N (upperCutoff T c) := by
  obtain ⟨C, D, hC, hD, h⟩ := LandauConjugate.cutoff_general_landau hRH
  refine ⟨C, D, hC, hD, ?_⟩
  intro T c N δ hT hc Z hZ
  have hpoint : 0 ≤ D * Real.log (2 * T) :=
    mul_nonneg hD.le (Real.log_nonneg (by linarith))
  have hb (k : ℕ) (hk : k ∈ positiveIntegersUpTo (upperCutoff T c))
      (m : ℕ) (hm : m ∈ positiveIntegersUpTo N) (n : ℕ) (hn : n ∈ positiveIntegersUpTo N) :
      ‖(coefficient N m n k : ℂ) * wave (ratio m n k) δ * cutoffSum Z c k (ratio m n k) -
        mainAtom Z N c δ m n k‖ ≤ C * errorAtom T N c m n k +
          D * Real.log (2 * T) * coefficient N m n k := by
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hw := coefficient_nonneg N m n k
    by_cases he : m = k * n
    · simp only [mainAtom, errorAtom, if_pos he, ratio_eq_one hn0 hk0 he]
      simpa [wave] using mul_nonneg hpoint hw
    · have hh := h T c (ratio m n k) hT hc (ratio_pos hm0 hn0 hk0)
        (ratio_ne_one hn0 hk0 he) k hk Z hZ
      dsimp only at hh
      have hid : (coefficient N m n k : ℂ) * wave (ratio m n k) δ * cutoffSum Z c k (ratio m n k) -
          mainAtom Z N c δ m n k =
          (coefficient N m n k : ℂ) * wave (ratio m n k) δ *
            (cutoffSum Z c k (ratio m n k) +
              (((2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) *
                realVonMangoldt (LandauConjugate.base (ratio m n k)) /
                  Real.sqrt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ)) := by
        simp only [mainAtom, if_neg he]
        ring
      rw [hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw, wave_norm, mul_one]
      have hmultip := mul_le_mul_of_nonneg_left hh hw
      simp only [errorAtom, if_neg he]
      convert hmultip using 1 <;> ring
  have hid : firstNumerator Z N c δ - rawMain Z N c δ =
      ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          ((coefficient N m n k : ℂ) * wave (ratio m n k) δ * cutoffSum Z c k (ratio m n k) -
            mainAtom Z N c δ m n k) := by
    rw [firstNumerator_expansion (by linarith) hc.le Z N δ]
    simp only [rawMain, Finset.sum_sub_distrib]
  rw [hid]
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
        ‖∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
          ((coefficient N m n k : ℂ) * wave (ratio m n k) δ * cutoffSum Z c k (ratio m n k) -
            mainAtom Z N c δ m n k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          ‖(coefficient N m n k : ℂ) * wave (ratio m n k) δ * cutoffSum Z c k (ratio m n k) -
            mainAtom Z N c δ m n k‖ := by
      apply Finset.sum_le_sum
      intro k hk
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => norm_sum_le _ _))
    _ ≤ ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo N,
          (C * errorAtom T N c m n k + D * Real.log (2 * T) * coefficient N m n k) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.sum_le_sum (fun n hn => hb k hk m hm n hn)
    _ = _ := by simp only [rawErrorBudget, coefficientMass, Finset.sum_add_distrib, Finset.mul_sum]

/-- Endpoint atoms have been fully absorbed into the proposition's scale.
The explicit remaining rawErrorBudget still needs the paper's arithmetic
estimates from manuscript lines 463--489 and 531--539. -/
theorem norm_actual_raw_endpoint_absorbed (hRH : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T c N δ : ℝ, 4 ≤ T → 0 < c → 1 ≤ N →
      N ≤ T ^ (1 - c) → ∀ Z : ZeroSample T, Z.IsComplete →
        ‖firstNumerator Z N c δ - rawMain Z N c δ‖ ≤
          C * rawErrorBudget T N c + 2 * D * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2 := by
  obtain ⟨C, D, hC, hD, h⟩ := norm_actual_raw hRH
  refine ⟨C, D, hC, hD, ?_⟩
  intro T c N δ hT hc hN hNT Z hZ
  exact (h T c N δ hT hc Z hZ).trans
    (add_le_add_left (endpoint_error_le hT hN hc.le hNT hD.le) _)

end HardyNearZeros.Numerator1Landau
end
end

/-! ## HardyNearZeros.Numerator1Arithmetic -/
section



/-! Elementary rational and square-root algebra in Proposition 1's error
estimates. All constants here are explicit and admission-free. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1Arithmetic
open Numerator1Expansion Numerator1EndpointBound

def pairWeight (N : ℝ) (m n : ℕ) : ℝ :=
  (resonatorCoeff N m / Real.sqrt (m : ℝ)) * (resonatorCoeff N n / Real.sqrt (n : ℝ))

theorem pairWeight_nonneg (N : ℝ) (m n : ℕ) : 0 ≤ pairWeight N m n := by
  exact mul_nonneg
    (div_nonneg (resonatorCoeff_nonneg N m) (Real.sqrt_nonneg _))
    (div_nonneg (resonatorCoeff_nonneg N n) (Real.sqrt_nonneg _))

theorem pairWeight_sum (N : ℝ) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, pairWeight N m n) =
      (coefficientSum N) ^ 2 := by
  unfold coefficientSum pairWeight
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]

theorem base_below {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hlt : m < k * n) :
    LandauConjugate.base (ratio m n k) = ((k * n : ℕ) : ℝ) / (m : ℝ) := by
  have hd : 0 < (k : ℝ) * (n : ℝ) := by positivity
  have hr : ratio m n k < 1 := (div_lt_one hd).mpr (by exact_mod_cast hlt)
  rw [LandauConjugate.base, if_pos hr]
  simp only [ratio, inv_div, Nat.cast_mul]

theorem base_above {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hle : k * n ≤ m) :
    LandauConjugate.base (ratio m n k) = (m : ℝ) / ((k * n : ℕ) : ℝ) := by
  have hd : 0 < (k : ℝ) * (n : ℝ) := by positivity
  have hr : 1 ≤ ratio m n k := (le_div_iff₀ hd).mpr (by
    simpa using (show (k : ℝ) * (n : ℝ) ≤ m by exact_mod_cast hle))
  rw [LandauConjugate.base, if_neg (not_lt_of_ge hr)]
  simp only [ratio, Nat.cast_mul]

theorem scaled_coefficient_below (N : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hlt : m < k * n) :
    coefficient N m n k / Real.sqrt (LandauConjugate.base (ratio m n k)) =
      pairWeight N m n * (m : ℝ) / (k : ℝ) := by
  rw [base_below hm hn hk hlt, Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  unfold coefficient pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  <;> ring_nf
  <;> simp only [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg k)]
  <;> ring

theorem scaled_coefficient_above (N : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hle : k * n ≤ m) :
    coefficient N m n k / Real.sqrt (LandauConjugate.base (ratio m n k)) =
      pairWeight N m n * (n : ℝ) := by
  rw [base_above hm hn hk hle, Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  unfold coefficient pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  field_simp
  <;> ring_nf
  <;> simp only [Real.sq_sqrt (Nat.cast_nonneg n)]
  <;> ring

theorem sqrt_coefficient_below (N : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hlt : m < k * n) :
    coefficient N m n k * Real.sqrt (LandauConjugate.base (ratio m n k)) =
      pairWeight N m n * (n : ℝ) := by
  rw [base_below hm hn hk hlt, Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  unfold coefficient pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  field_simp
  <;> ring_nf
  <;> simp only [Real.sq_sqrt (Nat.cast_nonneg n)]
  <;> ring

theorem sqrt_coefficient_above (N : ℝ) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hle : k * n ≤ m) :
    coefficient N m n k * Real.sqrt (LandauConjugate.base (ratio m n k)) =
      pairWeight N m n * (m : ℝ) / (k : ℝ) := by
  rw [base_above hm hn hk hle, Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  unfold coefficient pairWeight
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  <;> ring_nf
  <;> simp only [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg k)]
  <;> ring

theorem sqrt_coefficient_le {N : ℝ} {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hmN : (m : ℝ) ≤ N) (hnN : (n : ℝ) ≤ N) :
    coefficient N m n k * Real.sqrt (LandauConjugate.base (ratio m n k)) ≤
      N * pairWeight N m n := by
  have hw := pairWeight_nonneg N m n
  rcases lt_or_ge m (k * n) with hlt | hle
  · rw [sqrt_coefficient_below N hm hn hk hlt]
    nlinarith
  · rw [sqrt_coefficient_above N hm hn hk hle]
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hdiv : (m : ℝ) / (k : ℝ) ≤ N :=
      (div_le_self hm0 hk1).trans hmN
    have hh := mul_le_mul_of_nonneg_left hdiv hw
    convert hh using 1 <;> ring

theorem log_factor_le {N : ℝ} {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hmN : (m : ℝ) ≤ N) (hne : m ≠ k * n) :
    coefficient N m n k / Real.sqrt (LandauConjugate.base (ratio m n k)) *
      (1 / Real.log (LandauConjugate.base (ratio m n k))) ≤
        (2 * N ^ 2 / (k : ℝ)) * pairWeight N m n := by
  have hw := pairWeight_nonneg N m n
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rcases lt_or_ge m (k * n) with hlt | hle
  · have hl := HardySupport.PrimePowerDistance.inv_log_ratio_le_succ (k * n) m hm hlt
    rw [scaled_coefficient_below N hm hn hk hlt, base_below hm hn hk hlt]
    have hp : (m : ℝ) * ((m : ℝ) + 1) ≤ 2 * N ^ 2 := by nlinarith
    calc
      _ ≤ (pairWeight N m n * (m : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by
        convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hw) hk0.le using 1 <;> ring
  · have hlt : k * n < m := lt_of_le_of_ne hle (Ne.symm hne)
    have hl := HardySupport.PrimePowerDistance.inv_log_ratio_le_succ m (k * n) (by positivity) hlt
    have hd1 : 1 ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < k * n by positivity)
    have hdN : ((k * n : ℕ) : ℝ) ≤ N := (by exact_mod_cast hle : ((k * n : ℕ) : ℝ) ≤ m).trans hmN
    have hp : ((k * n : ℕ) : ℝ) * (((k * n : ℕ) : ℝ) + 1) ≤ 2 * N ^ 2 := by nlinarith
    rw [scaled_coefficient_above N hm hn hk hle, base_above hm hn hk hle]
    calc
      _ ≤ (pairWeight N m n * (n : ℝ)) * (((k * n : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by
        have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hw) hk0.le
        push_cast at hh
        convert hh using 1 <;> push_cast <;> field_simp <;> ring

end HardyNearZeros.Numerator1Arithmetic
end
end

/-! ## HardyNearZeros.Numerator1Diagonal -/
section


/-! The exact diagonal in Proposition 1. The cutoff is the genuine moving
cutoff, and the zero count is the size of the actual sample. No zero-count
asymptotic or completeness hypothesis is needed for these finite identities. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1Diagonal
open Numerator1Expansion ResonatorExpansion

def bulkCutoff (T c : ℝ) : ℝ := (T / (2 * Real.pi)) ^ c

def diagonal (N : ℝ) : ℝ :=
  ∑ k ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo (N / (k : ℝ)),
    coefficient N (k * n) n k

theorem bulk_threshold {T c ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hheight : Real.exp (c * Real.log (2 * Real.pi) / ε) ≤ T) :
    T ^ (c - ε) ≤ bulkCutoff T c := by
  have hl : c * Real.log (2 * Real.pi) / ε ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hheight
  have hm := (div_le_iff₀ hε).mp hl
  rw [bulkCutoff, Real.rpow_def_of_pos hT,
    Real.rpow_def_of_pos (div_pos hT (by positivity)),
    Real.log_div (ne_of_gt hT) (by positivity)]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem bulk_le_upper {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) :
    bulkCutoff T c ≤ upperCutoff T c := by
  apply Real.rpow_le_rpow (by positivity) _ hc
  exact div_le_div_of_nonneg_left hT Real.pi_pos (by linarith [Real.pi_pos])

theorem cutoffSum_one {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (Z : ZeroSample T) (k : ℕ) (hk : (k : ℝ) ≤ bulkCutoff T c) :
    cutoffSum Z c k 1 = (Z.size : ℂ) := by
  classical
  have hall (j : Fin Z.size) : (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c :=
    hk.trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (le_of_lt (Z.lower j)) (by positivity)) hc)
  simp [cutoffSum, hall, wave]

theorem cutoff_weight {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (k : ℕ) :
    (2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) =
      if (k : ℝ) ≤ bulkCutoff T c then T / (2 * Real.pi)
      else T / Real.pi - (k : ℝ) ^ (1 / c) := by
  classical
  by_cases hk : (k : ℝ) ≤ bulkCutoff T c
  · have hh := (cutoff_iff_height hT hc k).mp hk
    rw [if_pos hk, max_eq_left hh]
    ring
  · have hh : T ≤ cutoffHeight c k :=
      le_of_lt (lt_of_not_ge (fun h => hk ((cutoff_iff_height hT hc k).mpr h)))
    rw [if_neg hk, max_eq_right hh, cutoffHeight]
    field_simp
    <;> ring

theorem indices_product_filter {N : ℝ} (hN : 0 ≤ N) {k : ℕ} (hk : 0 < k) :
    (positiveIntegersUpTo N).filter
      (fun n : ℕ => k * n ∈ positiveIntegersUpTo N) =
        positiveIntegersUpTo (N / (k : ℝ)) := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  ext n
  simp only [positiveIntegersUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, _⟩, ⟨_, hkn⟩⟩
    refine ⟨hn, (Nat.le_floor_iff (div_nonneg hN hkR.le)).mpr ?_⟩
    rw [le_div_iff₀ hkR]
    simpa only [Nat.cast_mul, mul_comm] using (Nat.le_floor_iff hN).mp hkn
  · rintro ⟨hn, hnN⟩
    have hprod : (k : ℝ) * (n : ℝ) ≤ N := by
      have hh := (le_div_iff₀ hkR).mp
        ((Nat.le_floor_iff (div_nonneg hN hkR.le)).mp hnN)
      simpa only [mul_comm] using hh
    have hnR : (n : ℝ) ≤ N :=
      (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n] :
        (n : ℝ) ≤ (k : ℝ) * (n : ℝ)).trans hprod
    exact ⟨⟨hn, (Nat.le_floor_iff hN).mpr hnR⟩,
      ⟨by nlinarith, (Nat.le_floor_iff hN).mpr (by exact_mod_cast hprod)⟩⟩

theorem sum_diagonal_fixed {N : ℝ} (hN : 0 ≤ N) {k : ℕ} (hk : 0 < k)
    (f : ℕ → ℂ) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      if m = k * n then f n else 0) =
        ∑ n ∈ positiveIntegersUpTo (N / (k : ℝ)), f n := by
  classical
  rw [Finset.sum_comm, ← indices_product_filter hN hk, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hkn : k * n ∈ positiveIntegersUpTo N
  · rw [if_pos hkn]
    rw [Finset.sum_eq_single (k * n)]
    · simp
    · intro m hm he
      exact if_neg he
    · simp [hkn]
  · rw [if_neg hkn]
    apply Finset.sum_eq_zero
    intro m hm
    apply if_neg
    intro he
    exact hkn (he ▸ hm)

theorem sum_diagonal {N K : ℝ} (hN : 0 ≤ N) (hNK : N ≤ K)
    (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ positiveIntegersUpTo K, ∑ m ∈ positiveIntegersUpTo N,
      ∑ n ∈ positiveIntegersUpTo N, if m = k * n then f k n else 0) =
      ∑ k ∈ positiveIntegersUpTo N,
        ∑ n ∈ positiveIntegersUpTo (N / (k : ℝ)), f k n := by
  classical
  have hsub : positiveIntegersUpTo N ⊆ positiveIntegersUpTo K :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hNK)
  have hzero (k : ℕ) (hk : k ∈ positiveIntegersUpTo K)
      (hnk : k ∉ positiveIntegersUpTo N) :
      (∑ n ∈ positiveIntegersUpTo (N / (k : ℝ)), f k n) = 0 := by
    have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkN : N < (k : ℝ) := by
      by_contra hh
      exact hnk (Finset.mem_Icc.mpr
        ⟨by omega, (Nat.le_floor_iff hN).mpr (le_of_not_gt hh)⟩)
    apply Finset.sum_eq_zero
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN := (Nat.le_floor_iff (div_nonneg hN (by positivity : (0 : ℝ) ≤ k))).mp
      (Finset.mem_Icc.mp hn).2
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < k)).mp hnN
    nlinarith
  calc
    _ = ∑ k ∈ positiveIntegersUpTo K,
        ∑ n ∈ positiveIntegersUpTo (N / (k : ℝ)), f k n := by
      apply Finset.sum_congr rfl
      intro k hk
      exact sum_diagonal_fixed hN (by have := (Finset.mem_Icc.mp hk).1; omega) (f k)
    _ = _ := (Finset.sum_subset hsub hzero).symm

theorem raw_diagonal {T N c : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N) (hc : 0 ≤ c)
    (hbulk : N ≤ bulkCutoff T c) (Z : ZeroSample T) :
    (∑ k ∈ positiveIntegersUpTo (upperCutoff T c),
      ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        if m = k * n then (coefficient N m n k : ℂ) * cutoffSum Z c k 1 else 0) =
      (Z.size : ℂ) * (diagonal N : ℂ) := by
  classical
  have hatom (k m n : ℕ) (hm : m ∈ positiveIntegersUpTo N)
      (hn : n ∈ positiveIntegersUpTo N) :
      (if m = k * n then (coefficient N m n k : ℂ) * cutoffSum Z c k 1 else 0) =
        if m = k * n then (Z.size : ℂ) * (coefficient N (k * n) n k : ℂ) else 0 := by
    split_ifs with he
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hkm : k ≤ m := by rw [he]; nlinarith
      have hkN : (k : ℝ) ≤ N :=
        (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hkm).trans
          ((Nat.le_floor_iff hN).mp (Finset.mem_Icc.mp hm).2)
      rw [cutoffSum_one hT hc Z k (hkN.trans hbulk), he]
      ring
    · rfl
  simp_rw [Finset.sum_congr rfl (fun m hm =>
    Finset.sum_congr rfl (fun n hn => hatom _ m n hm hn))]
  rw [sum_diagonal hN (hbulk.trans (bulk_le_upper hT hc))]
  simp only [diagonal, Complex.ofReal_sum, Finset.mul_sum]

end HardyNearZeros.Numerator1Diagonal
end
end

/-! ## HardyNearZeros.Numerator1CandidateModel -/
section



/-! The twice differentiable finite candidate for Proposition 1, including
the exact constant diagonal. Its approximation to the actual numerator still
requires identifying the two off-diagonal raw sums with this candidate. -/
noncomputable section
namespace HardyNearZeros.Numerator1CandidateModel

theorem hasDerivAt_combined (N T c t : ℝ) :
    HasDerivAt (Numerator1Correction.combined N T c)
      (Numerator1PositiveMainTerm.first N T c t + Numerator1Correction.first N T t) t :=
  (Numerator1PositiveMainTerm.hasDerivAt_value N T c t).add
    (Numerator1Correction.hasDerivAt_value N T t)

def model {T : ℝ} (Z : ZeroSample T) (N c : ℝ) : TwiceDifferentiableModel where
  value := fun t => (Z.size : ℂ) * (Numerator1Diagonal.diagonal N : ℂ) +
    Numerator1Correction.combined N T c t
  first := fun t => Numerator1PositiveMainTerm.first N T c t + Numerator1Correction.first N T t
  second := fun t => Numerator1PositiveSecond.second N T c t + Numerator1Correction.second N T t
  derivative := fun t => (hasDerivAt_combined N T c t).const_add _
  secondDerivative := fun t => (Numerator1PositiveSecond.hasDerivAt_first N T c t).add
    (Numerator1Correction.hasDerivAt_first N T t)

theorem model_first {T : ℝ} (Z : ZeroSample T) (N c t : ℝ) :
    (model Z N c).first t = deriv (Numerator1Correction.combined N T c) t :=
  (hasDerivAt_combined N T c t).deriv.symm

theorem model_second {T : ℝ} (Z : ZeroSample T) (N c t : ℝ) :
    (model Z N c).second t = deriv (deriv (Numerator1Correction.combined N T c)) t :=
  (Numerator1Curvature.iterated_deriv_combined_eq N T c t).symm

theorem uniform_model_derivative_bounds {c ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c - ε) →
      ∀ Z : ZeroSample T,
        (ε ^ 2 / (256 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
          ((model Z N c).first 0).im ∧
        ∀ t : ℝ, ‖(model Z N c).second t‖ ≤
          185 * T * (Real.log T) ^ 3 * resonatorGain N := by
  obtain ⟨T0, hT0, hb⟩ := Numerator1Curvature.uniform_combined_derivative_bounds hc hc1 hε
  refine ⟨T0, hT0, ?_⟩
  intro T N hT hN hNT Z
  simpa only [model_first, model_second] using hb T N hT hN hNT

end HardyNearZeros.Numerator1CandidateModel
end
end

/-! ## HardyNearZeros.Numerator1GCD -/
section



/-! Finite gcd reindexing for the actual real cutoffs in Proposition 1. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1GCD

theorem mul_mem_iff {N : ℝ} (hN : 0 ≤ N) {d m : ℕ} (hd : 0 < d) :
    d * m ∈ positiveIntegersUpTo N ↔ m ∈ positiveIntegersUpTo (N / (d : ℝ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  simp only [positiveIntegersUpTo, Finset.mem_Icc]
  constructor
  · rintro ⟨hpos, hbound⟩
    refine ⟨by nlinarith, (Nat.le_floor_iff (div_nonneg hN hdR.le)).mpr ?_⟩
    rw [le_div_iff₀ hdR]
    simpa only [Nat.cast_mul, mul_comm] using (Nat.le_floor_iff hN).mp hbound
  · rintro ⟨hpos, hbound⟩
    refine ⟨by nlinarith, (Nat.le_floor_iff hN).mpr ?_⟩
    have hh := (le_div_iff₀ hdR).mp
      ((Nat.le_floor_iff (div_nonneg hN hdR.le)).mp hbound)
    simpa only [Nat.cast_mul, mul_comm] using hh

theorem sum_gcd_fiber {N : ℝ} (hN : 0 ≤ N) {d : ℕ} (hd : 0 < d)
    (F : ℕ → ℕ → ℂ) :
    (∑ p ∈ (positiveIntegersUpTo N ×ˢ positiveIntegersUpTo N).filter
      (fun p : ℕ × ℕ => Nat.gcd p.1 p.2 = d), F p.1 p.2) =
      ∑ m ∈ positiveIntegersUpTo (N / (d : ℝ)),
        ∑ n ∈ positiveIntegersUpTo (N / (d : ℝ)),
          if Nat.Coprime m n then F (d * m) (d * n) else 0 := by
  classical
  rw [← Finset.sum_product' (positiveIntegersUpTo (N / (d : ℝ)))
    (positiveIntegersUpTo (N / (d : ℝ)))
    (fun m n => if Nat.Coprime m n then F (d * m) (d * n) else 0),
    ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun p _ => (d * p.1, d * p.2))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hcop⟩
    rcases Finset.mem_product.mp hp with ⟨hm, hn⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mul_mem_iff hN hd).mpr hm, (mul_mem_iff hN hd).mpr hn⟩, ?_⟩
    simpa only [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro p hp q hq he
    apply Prod.ext
    · exact Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst he)
    · exact Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd he)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hg⟩
    have hm : d ∣ p.1 := hg ▸ Nat.gcd_dvd_left p.1 p.2
    have hn : d ∣ p.2 := hg ▸ Nat.gcd_dvd_right p.1 p.2
    have hmE : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' hm
    have hnE : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hn
    refine ⟨(p.1 / d, p.2 / d), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Finset.mem_product.mpr
      rcases Finset.mem_product.mp hp with ⟨hpm, hpn⟩
      exact ⟨(mul_mem_iff hN hd).mp (hmE.symm ▸ hpm),
        (mul_mem_iff hN hd).mp (hnE.symm ▸ hpn)⟩
    · rw [Nat.coprime_iff_gcd_eq_one]
      have hh : d * Nat.gcd (p.1 / d) (p.2 / d) = d * 1 := by
        rw [← Nat.gcd_mul_left, hmE, hnE, hg, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd hh
    · exact Prod.ext hmE hnE
  · intro p hp
    rfl

theorem sum_gcd {N : ℝ} (hN : 0 ≤ N) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N, F m n) =
      ∑ d ∈ positiveIntegersUpTo N, ∑ m ∈ positiveIntegersUpTo (N / (d : ℝ)),
        ∑ n ∈ positiveIntegersUpTo (N / (d : ℝ)),
          if Nat.Coprime m n then F (d * m) (d * n) else 0 := by
  classical
  have hpart : (∑ p ∈ positiveIntegersUpTo N ×ˢ positiveIntegersUpTo N, F p.1 p.2) =
      ∑ d ∈ positiveIntegersUpTo N,
        ∑ p ∈ (positiveIntegersUpTo N ×ˢ positiveIntegersUpTo N).filter
          (fun p : ℕ × ℕ => Nat.gcd p.1 p.2 = d), F p.1 p.2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hm, hn⟩
    have hmpos : 0 < p.1 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hmem : Nat.gcd p.1 p.2 ∈ positiveIntegersUpTo N :=
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left p.2 hmpos,
        (Nat.gcd_le_left p.2 hmpos).trans (Finset.mem_Icc.mp hm).2⟩
    symm
    rw [Finset.sum_eq_single (Nat.gcd p.1 p.2)]
    · simp
    · intro d hd he
      exact if_neg (Ne.symm he)
    · simp [hmem]
  rw [← Finset.sum_product' (positiveIntegersUpTo N) (positiveIntegersUpTo N) F, hpart]
  apply Finset.sum_congr rfl
  intro d hd
  exact sum_gcd_fiber hN (by have := (Finset.mem_Icc.mp hd).1; omega) F

end HardyNearZeros.Numerator1GCD
end
end

/-! ## HardyNearZeros.Numerator1GCDWeights -/
section


/-! The author's gcd decomposition with the actual squarefree weights and
all three coprimality conditions. No main-term identity is postulated. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1GCDWeights
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (nIndices)

theorem weighted_sum_gcd {N : ℝ} (hN : 0 ≤ N) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
      ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * F m n) =
      ∑ d ∈ positiveIntegersUpTo N, ((resonatorCoeff N d) ^ 2 : ℂ) *
        ∑ m ∈ coprimeIndices N d, ∑ n ∈ nIndices N d m,
          ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) * F (d * m) (d * n) := by
  classical
  rw [Numerator1GCD.sum_gcd hN]
  simp only [coprimeIndices, nIndices, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hdm : Nat.Coprime d m
  · simp only [if_pos hdm.symm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Numerator1Coefficient.product_common_factor_support]
    have hndiff : Nat.Coprime n d ↔ Nat.Coprime d n := Nat.coprime_comm
    have hnmiff : Nat.Coprime n m ↔ Nat.Coprime m n := Nat.coprime_comm
    simp only [hndiff, hnmiff]
    split_ifs <;> simp_all <;> push_cast <;> ring
  · have hmd : ¬Nat.Coprime m d := fun h => hdm h.symm
    rw [if_neg hmd, mul_zero]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Numerator1Coefficient.product_common_factor_support]
    simp [hdm]

end HardyNearZeros.Numerator1GCDWeights
end
end

/-! ## HardyNearZeros.Numerator1MainSplit -/
section


/-! Exact separation of the diagonal and the two frequency directions.
The off-diagonal terms below are still the raw Landau terms: no equality
with the manuscript's reindexed candidate is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1MainSplit
open Numerator1Expansion ResonatorExpansion Numerator1Diagonal

def offAtom (T N c δ : ℝ) (m n k : ℕ) : ℂ :=
  -(coefficient N m n k : ℂ) * wave (ratio m n k) δ *
    (((2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) *
      realVonMangoldt (LandauConjugate.base (ratio m n k)) /
        Real.sqrt (LandauConjugate.base (ratio m n k)) : ℝ) : ℂ)

def below (T N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, if m < k * n then offAtom T N c δ m n k else 0

def above (T N c δ : ℝ) : ℂ :=
  ∑ k ∈ positiveIntegersUpTo (upperCutoff T c), ∑ m ∈ positiveIntegersUpTo N,
    ∑ n ∈ positiveIntegersUpTo N, if k * n < m then offAtom T N c δ m n k else 0

theorem atom_split {T : ℝ} (Z : ZeroSample T) (N c δ : ℝ) (m n k : ℕ) :
    Numerator1Landau.mainAtom Z N c δ m n k =
      (if m = k * n then (coefficient N m n k : ℂ) * cutoffSum Z c k 1 else 0) +
      (if m < k * n then offAtom T N c δ m n k else 0) +
      (if k * n < m then offAtom T N c δ m n k else 0) := by
  rcases lt_trichotomy m (k * n) with h | h | h
  · simp [Numerator1Landau.mainAtom, offAtom, h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [Numerator1Landau.mainAtom, h]
  · simp [Numerator1Landau.mainAtom, offAtom, h, ne_of_gt h, not_lt_of_ge h.le]

theorem rawMain_split {T N c : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N) (hc : 0 ≤ c)
    (hbulk : N ≤ bulkCutoff T c) (Z : ZeroSample T) (δ : ℝ) :
    Numerator1Landau.rawMain Z N c δ =
      (Z.size : ℂ) * (diagonal N : ℂ) + below T N c δ + above T N c δ := by
  simp only [Numerator1Landau.rawMain, atom_split, Finset.sum_add_distrib]
  rw [raw_diagonal hT hN hc hbulk]
  rfl

end HardyNearZeros.Numerator1MainSplit
end
end

/-! ## HardyNearZeros.Numerator1Mangoldt -/
section



/-! Exact rational and squarefree support of the von Mangoldt factors in
Proposition 1. These are arithmetic identities, not analytic inputs. -/
noncomputable section
namespace HardyNearZeros.Numerator1Mangoldt

theorem natural_argument (a : ℕ) :
    realVonMangoldt (a : ℝ) = ArithmeticFunction.vonMangoldt a := by
  simp [realVonMangoldt]

theorem rational_argument (a b : ℕ) (hb : 0 < b) :
    realVonMangoldt ((a : ℝ) / (b : ℝ)) =
      if b ∣ a then ArithmeticFunction.vonMangoldt (a / b) else 0 := by
  classical
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  by_cases hd : b ∣ a
  · rw [if_pos hd, ← Nat.cast_div hd hbR, natural_argument]
  · rw [if_neg hd]
    unfold realVonMangoldt
    apply if_neg
    intro he
    have hh : (a : ℝ) = (⌊(a : ℝ) / (b : ℝ)⌋₊ : ℝ) * (b : ℝ) :=
      (div_eq_iff hbR).mp he
    apply hd
    have hn : a = ⌊(a : ℝ) / (b : ℝ)⌋₊ * b := by exact_mod_cast hh
    exact hn ▸ dvd_mul_left b _

theorem coprime_rational_argument (k m n : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m n) :
    realVonMangoldt (((k * n : ℕ) : ℝ) / (m : ℝ)) =
      if m ∣ k then ArithmeticFunction.vonMangoldt ((k / m) * n) else 0 := by
  classical
  rw [rational_argument (k * n) m hm]
  simp only [hcop.dvd_mul_right]
  split_ifs with hd
  · congr 1
    obtain ⟨l, rfl⟩ := hd
    simp only [Nat.mul_div_cancel_left _ hm, Nat.mul_assoc]
  · rfl

theorem prime_of_squarefree_mangoldt_ne_zero {a : ℕ} (hs : Squarefree a)
    (ha : ArithmeticFunction.vonMangoldt a ≠ 0) : Nat.Prime a :=
  Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hs, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ha⟩

theorem squarefree_mangoldt (a : ℕ) (hs : Squarefree a) :
    ArithmeticFunction.vonMangoldt a = if a.Prime then Real.log (a : ℝ) else 0 := by
  classical
  by_cases hp : a.Prime
  · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [if_neg hp]
    by_contra hn
    exact hp (prime_of_squarefree_mangoldt_ne_zero hs hn)

end HardyNearZeros.Numerator1Mangoldt
end
end

/-! ## HardyNearZeros.Numerator1Multiples -/
section



/-! Exact k=m'*l reindexing of the rational Mangoldt factor in Proposition 1.
The multiplier F is arbitrary, so phases and taper weights are retained. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1Multiples

theorem sum_multiples {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 0 < m) (F : ℕ → ℂ) :
    (∑ k ∈ positiveIntegersUpTo K, if m ∣ k then F k else 0) =
      ∑ l ∈ positiveIntegersUpTo (K / (m : ℝ)), F (m * l) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun l _ => m * l)
  · intro l hl
    exact Finset.mem_filter.mpr
      ⟨(Numerator1GCD.mul_mem_iff hK hm).mpr hl, dvd_mul_right m l⟩
  · intro l hl j hj he
    exact Nat.eq_of_mul_eq_mul_left hm he
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk, hmk⟩
    have he : m * (k / m) = k := Nat.mul_div_cancel' hmk
    exact ⟨k / m, (Numerator1GCD.mul_mem_iff hK hm).mp (he.symm ▸ hk), he⟩
  · intro l hl
    rfl

theorem mangoldt_multiple_sum {K : ℝ} (hK : 0 ≤ K) {m n : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime m n) (F : ℕ → ℂ) :
    (∑ k ∈ positiveIntegersUpTo K,
      F k * (realVonMangoldt (((k * n : ℕ) : ℝ) / (m : ℝ)) : ℂ)) =
      ∑ l ∈ positiveIntegersUpTo (K / (m : ℝ)),
        F (m * l) * (ArithmeticFunction.vonMangoldt (l * n) : ℂ) := by
  classical
  have he (k : ℕ) :
      F k * (realVonMangoldt (((k * n : ℕ) : ℝ) / (m : ℝ)) : ℂ) =
        if m ∣ k then F k * (ArithmeticFunction.vonMangoldt ((k / m) * n) : ℂ) else 0 := by
    rw [Numerator1Mangoldt.coprime_rational_argument k m n hm hcop]
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_multiples hK hm]
  simp only [Nat.mul_div_cancel_left _ hm]

end HardyNearZeros.Numerator1Multiples
end
end

/-! ## HardyNearZeros.Numerator1Ranges -/
section


/-! Uniform cutoff, rational-base and harmonic ranges for Proposition 1.
These are finite and real-variable deductions from the paper's ranges. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator1Ranges
open Numerator1Expansion Numerator1EndpointBound Numerator1Arithmetic

theorem cutoff_one_le {T c : ℝ} (hT : 4 ≤ T) (hc : 0 ≤ c) : 1 ≤ upperCutoff T c := by
  apply Real.one_le_rpow _ hc
  exact (one_le_div Real.pi_pos).mpr (Real.pi_lt_four.le.trans hT)

theorem cutoff_le_T {T c : ℝ} (hT : 4 ≤ T) (hc : 0 ≤ c) (hc1 : c ≤ 1) : upperCutoff T c ≤ T := by
  have hh := cutoff_mul_N_le (by linarith : 1 ≤ T) (by norm_num : (0 : ℝ) ≤ 1) hc
    (Real.one_le_rpow (by linarith : 1 ≤ T) (by linarith : 0 ≤ 1 - c))
  simpa using hh

theorem N_sq_le_T {T N c : ℝ} (hT : 1 ≤ T) (hN : 0 ≤ N)
    (hNc : N ≤ T ^ c) (hN1c : N ≤ T ^ (1 - c)) : N ^ 2 ≤ T := by
  calc
    _ = N * N := pow_two N
    _ ≤ T ^ c * T ^ (1 - c) := mul_le_mul hNc hN1c hN (Real.rpow_nonneg (by linarith) _)
    _ = T := by rw [← Real.rpow_add (by linarith : 0 < T), show c + (1 - c) = 1 by ring, Real.rpow_one]

theorem cutoff_height_le {T c : ℝ} (hT : 4 ≤ T) (hc : 0 < c)
    {k : ℕ} (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) : cutoffHeight c k ≤ 2 * T := by
  apply (cutoff_iff_height (by linarith : 0 ≤ 2 * T) hc k).mp
  have he : 2 * T / (2 * Real.pi) = T / Real.pi := by field_simp
  rw [he]
  exact (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) c)).mp (Finset.mem_Icc.mp hk).2

theorem base_range {T N c : ℝ} (hT : 4 ≤ T) (hN : 1 ≤ N) (hc : 0 ≤ c)
    (hNT : N ≤ T ^ (1 - c)) {m n k : ℕ}
    (hm : m ∈ positiveIntegersUpTo N) (hn : n ∈ positiveIntegersUpTo N)
    (hk : k ∈ positiveIntegersUpTo (upperCutoff T c)) (hne : m ≠ k * n) :
    1 < LandauConjugate.base (ratio m n k) ∧ LandauConjugate.base (ratio m n k) ≤ T := by
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm0
  have hkn1 : 1 ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < k * n by positivity)
  have hmN : (m : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hm).2
  have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (Finset.mem_Icc.mp hn).2
  have hK0 : 0 ≤ upperCutoff T c := Real.rpow_nonneg (by positivity) _
  have hkK : (k : ℝ) ≤ upperCutoff T c := (Nat.le_floor_iff hK0).mp (Finset.mem_Icc.mp hk).2
  have hmT : (m : ℝ) ≤ T := hmN.trans (hNT.trans
    (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ T) (by linarith : 1 - c ≤ 1)))
  have hknT : ((k * n : ℕ) : ℝ) ≤ T := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hkK hnN (Nat.cast_nonneg n) hK0).trans
      (cutoff_mul_N_le (by linarith) (by linarith) hc hNT)
  rcases lt_or_ge m (k * n) with hlt | hle
  · rw [base_below hm0 hn0 hk0 hlt]
    exact ⟨(lt_div_iff₀ (by linarith : 0 < (m : ℝ))).mpr (by
        simpa using (show (m : ℝ) < ((k * n : ℕ) : ℝ) by exact_mod_cast hlt)),
      (div_le_self (Nat.cast_nonneg _) hm1).trans hknT⟩
  · rw [base_above hm0 hn0 hk0 hle]
    have hlt : k * n < m := lt_of_le_of_ne hle (Ne.symm hne)
    exact ⟨(lt_div_iff₀ (by linarith : 0 < ((k * n : ℕ) : ℝ))).mpr (by
        simpa using (show ((k * n : ℕ) : ℝ) < (m : ℝ) by exact_mod_cast hlt)),
      (div_le_self (Nat.cast_nonneg _) hkn1).trans hmT⟩

theorem harmonic_cutoff_le {T K : ℝ} (hT : 4 ≤ T) (hK : 1 ≤ K) (hKT : K ≤ T) :
    (∑ k ∈ positiveIntegersUpTo K, 1 / (k : ℝ)) ≤ 2 * Real.log T := by
  have he : (∑ k ∈ positiveIntegersUpTo K, 1 / (k : ℝ)) = (harmonic ⌊K⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [positiveIntegersUpTo, one_div]
  rw [he]
  have hh := harmonic_floor_le_one_add_log K hK
  have hlogK := Real.log_le_log (by linarith : 0 < K) hKT
  have hlogT := LandauEndpointCorrection.log_height_ge_one hT
  linarith

theorem height_log_le {T A : ℝ} (hT : 4 ≤ T) (hA0 : 0 < A) (hAT : A ≤ 2 * T) :
    Real.log (2 * A) ≤ 3 * Real.log T := by
  have hh := Real.log_le_log (by positivity : 0 < 2 * A) (by linarith : 2 * A ≤ 4 * T)
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : T ≠ 0)] at hh
  have hlog4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hT
  have hlogT := LandauEndpointCorrection.log_height_ge_one hT
  linarith

end HardyNearZeros.Numerator1Ranges
end
end
