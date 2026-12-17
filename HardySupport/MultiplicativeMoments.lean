import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.MangoldtPrimeMultiples -/
section


/-!
# Prime support and geometric estimates for Lambda(l*n)/l

These are the elementary arithmetic steps used in the manuscript's positive
second-derivative estimate. No assertion about sums over zeta zeros is made.
-/
noncomputable section
namespace HardySupport.MangoldtPrimeMultiples

theorem one_or_prime_of_squarefree {l n : ℕ} (hn : Squarefree n)
    (hL : ArithmeticFunction.vonMangoldt (l * n) ≠ 0) : n = 1 ∨ n.Prime := by
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff (l * n)).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL)
  have hd : n ∣ p ^ k := by rw [he]; exact dvd_mul_left n l
  obtain ⟨j, hj, hnj⟩ := (Nat.dvd_prime_pow hp).mp hd
  rcases eq_or_ne j 0 with h0 | hj0
  · left
    simpa only [h0, pow_zero] using hnj
  · right
    have hsf : Squarefree (p ^ j) := hnj ▸ hn
    have hj1 := ((Nat.squarefree_pow_iff hp.ne_one hj0).mp hsf).2
    simpa only [hnj, hj1, pow_one] using hp

theorem exists_power_of_nonzero {p l : ℕ} (hp : p.Prime)
    (hL : ArithmeticFunction.vonMangoldt (l * p) ≠ 0) : ∃ j : ℕ, l = p ^ j := by
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff (l * p)).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL)
  have hpq : p = q := Nat.prime_eq_prime_of_dvd_pow hp hq (by rw [he]; exact dvd_mul_left p l)
  subst q
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨j, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
  simpa only [pow_succ] using he.symm

theorem hasSum_prime_multiples {p : ℕ} (hp : p.Prime) :
    HasSum (fun l : ℕ => ArithmeticFunction.vonMangoldt (l * p) / (l : ℝ))
      (Real.log (p : ℝ) * (1 - 1 / (p : ℝ))⁻¹) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hratio : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).2 hpR
  have hg := (hasSum_geometric_of_abs_lt_one hratio).mul_left (Real.log (p : ℝ))
  have hcomp : (fun j : ℕ => ArithmeticFunction.vonMangoldt (p ^ j * p) / ((p ^ j : ℕ) : ℝ)) =
      (fun j : ℕ => Real.log (p : ℝ) * (1 / (p : ℝ)) ^ j) := by
    funext j
    rw [← pow_succ, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
    simp only [div_eq_mul_inv, one_mul, inv_pow]
  have hout : ∀ l : ℕ, l ∉ Set.range (fun j : ℕ => p ^ j) →
      ArithmeticFunction.vonMangoldt (l * p) / (l : ℝ) = 0 := by
    intro l hl
    have hz : ArithmeticFunction.vonMangoldt (l * p) = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := exists_power_of_nonzero hp hne
      exact hl ⟨j, hj.symm⟩
    rw [hz, zero_div]
  apply ((Nat.pow_right_injective hp.two_le).hasSum_iff hout).mp
  simpa only [Function.comp_def, hcomp] using hg

theorem prime_multiples_sum_le {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    s.sum (fun l => ArithmeticFunction.vonMangoldt (l * p) / (l : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
  have hs := (hasSum_prime_multiples hp).summable.sum_le_tsum s
    (fun l _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg l))
  rw [(hasSum_prime_multiples hp).tsum_eq] at hs
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
  have hd : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
  have hb : (1 - 1 / (p : ℝ))⁻¹ ≤ (2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hd).2
    linarith
  exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hb (Real.log_natCast_nonneg p)])

end HardySupport.MangoldtPrimeMultiples
end
end

/-! ## HardySupport.MultiplicativeMoments -/
section


/-! Nonnegative power-weighted norms of multiplicative arithmetic functions,
and exact squarefree convolution products. -/
noncomputable section
open scoped BigOperators
namespace HardySupport

def normTwist (f : ArithmeticFunction ℂ) (σ : ℝ) : ArithmeticFunction ℝ where
  toFun n := ‖f n‖ * (n : ℝ) ^ σ
  map_zero' := by simp

theorem normTwist_apply (f : ArithmeticFunction ℂ) (σ : ℝ) (n : ℕ) :
    normTwist f σ n = ‖f n‖ * (n : ℝ) ^ σ := rfl

theorem normTwist_nonneg (f : ArithmeticFunction ℂ) (σ : ℝ) (n : ℕ) :
    0 ≤ normTwist f σ n := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem normTwist_multiplicative {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (σ : ℝ) :
    (normTwist f σ).IsMultiplicative := by
  constructor
  · simp [normTwist_apply, hf.1]
  · intro m n hcop
    simp only [normTwist_apply, hf.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

theorem multiplicative_convolution_prime {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) : (f * g) p = f p + g p := by
  have hh := hf.prodPrimeFactors_add_of_squarefree hg hp.squarefree
  simpa only [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    ArithmeticFunction.add_apply, hp.primeFactors, Finset.prod_singleton] using hh.symm

theorem multiplicative_pair_product {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    {D : ℕ} (hD : Squarefree D) :
    (∏ p ∈ D.primeFactors, (1 + f p + g p)) =
      ∑ a ∈ D.divisors, ∑ b ∈ (D / a).divisors, f a * g b := by
  have hh := (hf.mul hg).prodPrimeFactors_one_add_of_squarefree hD
  have hprod : (∏ p ∈ D.primeFactors, (1 + f p + g p)) =
      ∏ p ∈ D.primeFactors, (1 + (f * g) p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [multiplicative_convolution_prime hf hg (Nat.prime_of_mem_primeFactors hp)]
    ring
  rw [hprod, hh, ← ArithmeticFunction.coe_zeta_mul_apply]
  have he : ((ArithmeticFunction.zeta : ArithmeticFunction R) * (f * g)) =
      f * ((ArithmeticFunction.zeta : ArithmeticFunction R) * g) := by ac_rfl
  rw [he, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => f a * ((ArithmeticFunction.zeta : ArithmeticFunction R) * g) b)]
  simp only [ArithmeticFunction.coe_zeta_mul_apply, Finset.mul_sum]

theorem sum_convolution_divisors {R : Type*} [CommSemiring R]
    (f g : ArithmeticFunction R) (D : ℕ) :
    (∑ n ∈ D.divisors, (f * g) n) =
      ∑ a ∈ D.divisors, f a * ∑ b ∈ (D / a).divisors, g b := by
  rw [← ArithmeticFunction.coe_zeta_mul_apply]
  have he : ((ArithmeticFunction.zeta : ArithmeticFunction R) * (f * g)) =
      f * ((ArithmeticFunction.zeta : ArithmeticFunction R) * g) := by ac_rfl
  rw [he, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => f a * ((ArithmeticFunction.zeta : ArithmeticFunction R) * g) b)]
  simp only [ArithmeticFunction.coe_zeta_mul_apply]

theorem multiplicative_quad_product {R : Type*} [CommSemiring R]
    {f g h j : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hh : h.IsMultiplicative) (hj : j.IsMultiplicative) {D : ℕ} (hD : Squarefree D) :
    (∏ p ∈ D.primeFactors, (1 + f p + g p + h p + j p)) =
      ∑ d ∈ D.divisors, f d * ∑ e ∈ (D / d).divisors, g e *
        ∑ a ∈ (D / d / e).divisors, h a * ∑ b ∈ (D / d / e / a).divisors, j b := by
  have hp := (hf.mul (hg.mul (hh.mul hj))).prodPrimeFactors_one_add_of_squarefree hD
  have he : (∏ p ∈ D.primeFactors, (1 + f p + g p + h p + j p)) =
      ∏ p ∈ D.primeFactors, (1 + (f * (g * (h * j))) p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [multiplicative_convolution_prime hf (hg.mul (hh.mul hj)) hpr,
      multiplicative_convolution_prime hg (hh.mul hj) hpr,
      multiplicative_convolution_prime hh hj hpr]
    ring
  rw [he, hp, sum_convolution_divisors]
  simp_rw [sum_convolution_divisors]

end HardySupport
end
end
