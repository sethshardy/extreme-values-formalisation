import HardySupport.RegularizedReciprocal
import HardyNearZeros.LandauRegularMass

/-! Weighted endpoint kernels: a finite harmonic near sum and convergent
Mangoldt tails. All coefficients are the actual von Mangoldt coefficients. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.TwistedZerosEndpointSum
open DirichletInterchange

def weight (σ : ℝ) (n : ℕ) : ℝ := LandauCoefficientMass.amplitude σ 1 n

theorem weight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n := norm_nonneg _

theorem weight_zero (σ : ℝ) : weight σ 0 = 0 := LandauCoefficientMass.amplitude_zero σ 1

theorem weight_closed (σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    weight σ n = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  simpa only [weight, Real.one_rpow, one_mul] using LandauCoefficientMass.amplitude_eq (by norm_num : (0 : ℝ) < 1) σ hn

theorem weight_norm (σ δ : ℝ) (n : ℕ) :
    ‖LSeries.term mangoldtCoefficient (verticalPoint σ δ) n‖ = weight σ n := by
  rw [verticalTerm_norm]
  simp only [weight, LandauCoefficientMass.amplitude, Complex.one_cpow, one_mul, Complex.ofReal_one]

theorem weight_summable {σ : ℝ} (hσ : 1 < σ) : Summable (weight σ) :=
  LandauCoefficientMass.summable_amplitude hσ (by norm_num)

theorem weight_sum {σ : ℝ} (hσ : 1 < σ) : (∑' n, weight σ n) = mangoldtDirichletMass σ := by
  simpa only [weight, Real.one_rpow, one_mul] using LandauCoefficientMass.tsum_amplitude hσ (by norm_num : (0 : ℝ) < 1)

def nearIndices (a : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun n => a / 2 ≤ (n : ℝ))

theorem mem_near {a : ℝ} (ha : 0 < a) (n : ℕ) :
    n ∈ nearIndices a ↔ a / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * a := by
  constructor
  · intro hn
    exact ⟨(Finset.mem_filter.mp hn).2,
      (Nat.le_floor_iff (by positivity : 0 ≤ 2 * a)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
  · intro hn
    have hn0 : 0 < n := by exact_mod_cast (half_pos ha).trans_le hn.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hn.2⟩, hn.1⟩

theorem local_weight_le {σ a : ℝ} (hσ : 1 ≤ σ) (ha : 1 ≤ a) {n : ℕ}
    (hn : n ∈ nearIndices a) : weight σ n ≤ (2 / a) * Real.log (2 * a) := by
  obtain ⟨hlo, hhi⟩ := (mem_near (by linarith : 0 < a) n).mp hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have ha0 : 0 < a := by linarith
  have hlog : 0 ≤ Real.log (2 * a) := Real.log_nonneg (by linarith)
  have hp : (n : ℝ) ≤ (n : ℝ) ^ σ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hσ
  have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
  have hl := Real.log_le_log hn0 hhi
  rw [weight_closed σ (by omega)]
  calc
    _ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
      div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hn0 hp
    _ ≤ Real.log (2 * a) / (n : ℝ) := div_le_div_of_nonneg_right (hΛ.trans hl) hn0.le
    _ ≤ _ := by
      have hi : 1 / (n : ℝ) ≤ 2 / a := (div_le_div_iff₀ hn0 ha0).mpr (by linarith)
      convert mul_le_mul_of_nonneg_left hi hlog using 1 <;> ring

def kernelTerm (σ a d h : ℝ) (n : ℕ) : ℝ := weight σ n / (|d * a - d * (n : ℝ)| + h)

theorem kernel_summable {σ h : ℝ} (hσ : 1 < σ) (hh : 0 < h) (a d : ℝ) :
    Summable (kernelTerm σ a d h) := by
  have hs := (weight_summable hσ).div_const h
  apply hs.of_nonneg_of_le
  · intro n
    exact div_nonneg (weight_nonneg σ n) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_left (weight_nonneg σ n) hh (le_add_of_nonneg_left (abs_nonneg _))

theorem far_denominator {a d h : ℝ} (ha : 0 < a) (hd : 0 < d) (hh : 0 < h)
    {n : ℕ} (hn : n ∉ nearIndices a) : d * a / 2 ≤ |d * a - d * (n : ℝ)| + h := by
  have hnot := (mem_near ha n).not.mp hn
  by_cases hlo : a / 2 ≤ (n : ℝ)
  · have hhi : 2 * a < (n : ℝ) := lt_of_not_ge (fun he => hnot ⟨hlo, he⟩)
    have hm := mul_le_mul_of_nonneg_left hhi.le hd.le
    nlinarith only [hm, neg_le_abs (d * a - d * (n : ℝ)), mul_pos hd ha, hh]
  · have hm := mul_le_mul_of_nonneg_left (le_of_not_ge hlo) hd.le
    nlinarith only [hm, le_abs_self (d * a - d * (n : ℝ)), hh]

theorem kernel_sum_le {σ a d h : ℝ} (hσ : 1 < σ) (ha : 1 ≤ a) (hd : 0 < d) (hh : 0 < h) :
    (∑' n, kernelTerm σ a d h n) ≤ (2 / (d * a)) * mangoldtDirichletMass σ +
      ((2 / a) * Real.log (2 * a)) * (2 / h + (2 / d) * (1 + Real.log (2 * a))) := by
  classical
  have ha0 : 0 < a := by linarith
  let C : ℝ := (2 / a) * Real.log (2 * a)
  let f : ℕ → ℝ := fun n => if n ∈ nearIndices a then C / (|d * a - d * (n : ℝ)| + h) else 0
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hf : Summable f := summable_of_ne_finset_zero (s := nearIndices a) (fun n hn => if_neg hn)
  have hg := (weight_summable hσ).mul_left (2 / (d * a))
  have hp (n : ℕ) : kernelTerm σ a d h n ≤ f n + (2 / (d * a)) * weight σ n := by
    by_cases hn : n ∈ nearIndices a
    · have hb := div_le_div_of_nonneg_right (local_weight_le hσ.le ha hn)
        (show 0 ≤ |d * a - d * (n : ℝ)| + h by positivity)
      change kernelTerm σ a d h n ≤ C / (|d * a - d * (n : ℝ)| + h) at hb
      rw [show f n = C / (|d * a - d * (n : ℝ)| + h) from if_pos hn]
      exact hb.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_nonneg σ n)))
    · rw [show f n = 0 from if_neg hn, zero_add]
      have hb := div_le_div_of_nonneg_left (weight_nonneg σ n)
        (show 0 < d * a / 2 by positivity) (far_denominator ha0 hd hh hn)
      convert hb using 1 <;> dsimp [kernelTerm] <;> ring
  have hsum := (kernel_summable hσ hh a d).tsum_le_tsum hp (hf.add hg)
  rw [hf.tsum_add hg, tsum_mul_left, weight_sum hσ] at hsum
  have he : (∑' n, f n) = C * ∑ n ∈ nearIndices a, 1 / (|d * a - d * (n : ℝ)| + h) := by
    rw [tsum_eq_sum (s := nearIndices a) (fun n hn => if_neg hn), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos hn]
    ring
  rw [he] at hsum
  have hl := HardySupport.RegularizedReciprocal.scaled_lattice_sum_le
    (U := 2 * a) (A := d * a) (by linarith) (by positivity) hd (by field_simp; linarith) hh
    (nearIndices a) (fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
  have hm := mul_le_mul_of_nonneg_left hl hC
  dsimp only [C] at hsum hm
  linarith only [hsum, hm]

end HardyNearZeros.TwistedZerosEndpointSum
