import HardySupport.PntBrunTitchmarsh
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.PrimeIntervalBound -/
section


/-! Uniform interval consequence of the PNT+ Selberg sieve.

The threshold depends only on the interval length, not on its location.
This is a supporting arithmetic estimate for the regular Landau near sum.
-/
noncomputable section

namespace HardySupport.PrimeIntervalBound
open Filter

theorem sqrt_remainder_le {y : ℝ} (hy : 0 ≤ y)
    (hl : 1 ≤ Real.log y) (hp : 48 * Real.log y ^ 4 ≤ Real.sqrt y) :
    6 * Real.sqrt y * (1 + Real.log (Real.sqrt y)) ^ 3 ≤ y / Real.log y := by
  have hl0 : 0 < Real.log y := by linarith
  rw [le_div_iff₀ hl0, Real.log_sqrt hy]
  calc
    _ ≤ 6 * Real.sqrt y * (2 * Real.log y) ^ 3 * Real.log y := by
      gcongr
      linarith
    _ = Real.sqrt y * (48 * Real.log y ^ 4) := by ring
    _ ≤ Real.sqrt y * Real.sqrt y :=
      mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg y)
    _ = y := Real.mul_self_sqrt hy

theorem eventually_sqrt_remainder_le :
    ∀ᶠ y : ℝ in atTop, 1 < y ∧ 1 ≤ Real.log y ∧
      6 * Real.sqrt y * (1 + Real.log (Real.sqrt y)) ^ 3 ≤ y / Real.log y ∧
      Real.sqrt y ≤ y / Real.log y := by
  have hp := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (s := (1 / 2 : ℝ)) (by norm_num)).bound (show (0 : ℝ) < 1 / 48 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (Real.exp 1)] with y hp hy
  have hy0 : 0 < y := (Real.exp_pos 1).trans_le hy
  have hl : 1 ≤ Real.log y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy
  have hy1 : 1 < y := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hy
  have hpow : 48 * Real.log y ^ 4 ≤ Real.sqrt y := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log y) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow] at hp
    linarith
  refine ⟨hy1, hl, sqrt_remainder_le hy0.le hl hpow, ?_⟩
  rw [le_div_iff₀ (by linarith : 0 < Real.log y)]
  have hlpow : Real.log y ≤ Real.log y ^ 4 := by
    simpa using pow_le_pow_right₀ hl (by norm_num : (1 : ℕ) ≤ 4)
  have hls : Real.log y ≤ Real.sqrt y := by nlinarith
  calc
    _ ≤ Real.sqrt y * Real.sqrt y := mul_le_mul_of_nonneg_left hls (Real.sqrt_nonneg y)
    _ = y := Real.mul_self_sqrt hy0.le

/-- The short-interval prime bound is uniform in the left endpoint. -/
theorem eventually_primesBetween_le :
    ∀ᶠ y : ℝ in atTop, ∀ a : ℝ, 0 < a →
      (BrunTitchmarsh.primesBetween a (a + y) : ℝ) ≤ 5 * y / Real.log y := by
  filter_upwards [eventually_sqrt_remainder_le] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hz : 1 < Real.sqrt y := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hy.1
  intro a ha
  have h := BrunTitchmarsh.primesBetween_le a y (Real.sqrt y) ha hy0 hz
  have he := hy.2.2.1
  have hmain : 2 * y / Real.log (Real.sqrt y) = 4 * y / Real.log y := by
    rw [Real.log_sqrt hy0.le]
    field_simp
    <;> ring
  rw [hmain] at h
  calc
    _ ≤ 4 * y / Real.log y + y / Real.log y := h.trans (add_le_add_left he _)
    _ = _ := by ring

theorem eventually_siftedSum_le : ∀ᶠ y : ℝ in atTop, ∀ a : ℝ, 0 < a →
    ∀ hz : 1 ≤ Real.sqrt y,
      BoundingSieve.siftedSum
        (s := (BrunTitchmarsh.primeInterSieve a y (Real.sqrt y) hz).toBoundingSieve) ≤
        5 * y / Real.log y := by
  filter_upwards [eventually_sqrt_remainder_le] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hz' : 1 < Real.sqrt y := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hy.1
  intro a ha hz
  have h := BrunTitchmarsh.siftedSum_le a y (Real.sqrt y) ha hy0 hz'
  have he := hy.2.2.1
  have hmain : 2 * y / Real.log (Real.sqrt y) = 4 * y / Real.log y := by
    rw [Real.log_sqrt hy0.le]
    field_simp
    <;> ring
  have hrem : 5 * Real.sqrt y * (1 + Real.log (Real.sqrt y)) ^ 3 ≤
      6 * Real.sqrt y * (1 + Real.log (Real.sqrt y)) ^ 3 := by
    have hlog := Real.log_nonneg (le_of_lt hz')
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 6) (Real.sqrt_nonneg y))
      (pow_nonneg (by linarith) 3)
  rw [hmain] at h
  calc
    _ ≤ 4 * y / Real.log y + y / Real.log y :=
      h.trans (add_le_add_left (hrem.trans he) _)
    _ = _ := by ring

theorem exists_uniform_threshold : ∃ Y : ℝ, 1 < Y ∧ ∀ y : ℝ, Y ≤ y →
    ∀ a : ℝ, 0 < a →
      (BrunTitchmarsh.primesBetween a (a + y) : ℝ) ≤ 5 * y / Real.log y := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 eventually_primesBetween_le
  refine ⟨max Y 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro y hy
  exact hY y ((le_max_left _ _).trans hy)

end HardySupport.PrimeIntervalBound
end
end

/-! ## HardySupport.PrimePowerDistance -/
section


/-!
# Arithmetic separation in the Landau--Gonek error terms

The set below is exactly the set in PaperStatements.otherPrimePowerDistance.
The prime power x itself is excluded, as in Gonek's formula and the manuscript.
These elementary bounds are also the ones used in Proposition 1's error sums.
-/
noncomputable section
namespace HardySupport.PrimePowerDistance

def otherPrimePowers (x : ℝ) : Set ℝ :=
  {y | ∃ (p k : ℕ), p.Prime ∧ 1 ≤ k ∧ y = (p : ℝ) ^ k ∧ y ≠ x}

theorem otherPrimePowers_nonempty (x : ℝ) : (otherPrimePowers x).Nonempty := by
  by_cases hx : (2 : ℝ) = x
  · refine ⟨4, 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← hx]
    norm_num
  · exact ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, hx⟩

theorem otherPrimePowers_isClosed (x : ℝ) : IsClosed (otherPrimePowers x) := by
  have himage : otherPrimePowers x =
      (fun n : ℕ => (n : ℝ)) '' {n : ℕ | (n : ℝ) ∈ otherPrimePowers x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, k, hp, hk, he, hne⟩ := hy
      refine ⟨p ^ k, ?_, ?_⟩
      · refine ⟨p, k, hp, hk, by simp only [Nat.cast_pow], ?_⟩
        simpa only [Nat.cast_pow, ← he] using hne
      · simpa only [Nat.cast_pow] using he.symm
    · rintro ⟨n, hn, rfl⟩
      exact hn
  rw [himage]
  exact Nat.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)

theorem distance_pos (x : ℝ) : 0 < Metric.infDist x (otherPrimePowers x) := by
  apply ((otherPrimePowers_isClosed x).notMem_iff_infDist_pos (otherPrimePowers_nonempty x)).1
  rintro ⟨p, k, hp, hk, he, hne⟩
  exact hne rfl

theorem rational_integer_separation (a d k : ℕ) (hd : 0 < d)
    (hne : (a : ℝ) / (d : ℝ) ≠ (k : ℝ)) :
    1 / (d : ℝ) ≤ dist ((a : ℝ) / (d : ℝ)) (k : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : a ≠ d * k := by
    intro he
    apply hne
    rw [he, Nat.cast_mul]
    field_simp
  have habs : (1 : ℝ) ≤ |(a : ℝ) - (d : ℝ) * (k : ℝ)| := by
    rcases lt_or_gt_of_ne hn with h | h
    · have hh : (a : ℝ) + 1 ≤ (d : ℝ) * (k : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (d : ℝ) * (k : ℝ) + 1 ≤ (a : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hid : (a : ℝ) / (d : ℝ) - (k : ℝ) =
      ((a : ℝ) - (d : ℝ) * (k : ℝ)) / (d : ℝ) := by
    field_simp
  rw [Real.dist_eq, hid, abs_div, abs_of_pos hd0]
  exact div_le_div_of_nonneg_right habs hd0.le

theorem rational_distance_lower (a d : ℕ) (hd : 0 < d) :
    1 / (d : ℝ) ≤ Metric.infDist ((a : ℝ) / (d : ℝ))
      (otherPrimePowers ((a : ℝ) / (d : ℝ))) := by
  apply (Metric.le_infDist (otherPrimePowers_nonempty _)).2
  rintro y ⟨p, k, hp, hk, rfl, hne⟩
  have hh := rational_integer_separation a d (p ^ k) hd
    (by simpa only [Nat.cast_pow] using Ne.symm hne)
  simpa only [Nat.cast_pow] using hh

theorem rational_distance_pos (a d : ℕ) (hd : 0 < d) :
    0 < Metric.infDist ((a : ℝ) / (d : ℝ))
      (otherPrimePowers ((a : ℝ) / (d : ℝ))) :=
  (one_div_pos.mpr (by exact_mod_cast hd)).trans_le (rational_distance_lower a d hd)

theorem integer_distance_lower (a : ℕ) :
    1 ≤ Metric.infDist (a : ℝ) (otherPrimePowers (a : ℝ)) := by
  simpa using rational_distance_lower a 1 (by norm_num)

theorem inv_rational_distance_le (a d : ℕ) (hd : 0 < d) :
    1 / Metric.infDist ((a : ℝ) / (d : ℝ))
      (otherPrimePowers ((a : ℝ) / (d : ℝ))) ≤ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hh := one_div_le_one_div_of_le (one_div_pos.mpr hd0) (rational_distance_lower a d hd)
  simpa using hh

theorem ratio_over_distance_le (a d : ℕ) (hd : 0 < d) :
    ((a : ℝ) / (d : ℝ)) / Metric.infDist ((a : ℝ) / (d : ℝ))
      (otherPrimePowers ((a : ℝ) / (d : ℝ))) ≤ a := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_left (inv_rational_distance_le a d hd)
    (div_nonneg (Nat.cast_nonneg a) hd0.le)
  simpa only [← div_eq_mul_one_div, div_mul_cancel₀ _ hd0.ne'] using hh

/-- The manuscript's `1 / log(a/d) <= d+1` bound for its third error term. -/
theorem inv_log_ratio_le_succ (a d : ℕ) (hd : 0 < d) (hda : d < a) :
    1 / Real.log ((a : ℝ) / (d : ℝ)) ≤ (d : ℝ) + 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsucc : (d : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hda
  have hx : 0 < ((d : ℝ) + 1) / (d : ℝ) := div_pos (by positivity) hd0
  have hlog := Real.log_le_log hx (div_le_div_of_nonneg_right hsucc hd0.le)
  have hsmall := Real.one_sub_inv_le_log_of_pos hx
  have hid : 1 - (((d : ℝ) + 1) / (d : ℝ))⁻¹ = 1 / ((d : ℝ) + 1) := by
    field_simp
    ring
  rw [hid] at hsmall
  have hh := one_div_le_one_div_of_le (one_div_pos.mpr (by positivity : 0 < (d : ℝ) + 1))
    (hsmall.trans hlog)
  simpa using hh

end HardySupport.PrimePowerDistance
end
end
