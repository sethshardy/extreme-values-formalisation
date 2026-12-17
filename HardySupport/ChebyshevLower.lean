import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Factorization

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.Chebyshev -/
section
/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde

Adapted from Mathlib v4.27.0 NumberTheory/Chebyshev.lean for the
Lean/Mathlib v4.24.0 pin. See docs/CHEBYSHEV_PORT.md for provenance.
-/







open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log

namespace Chebyshev

/-- The sum of `ArithmeticFunction.vonMangoldt` over integers `n ≤ x`. -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n

@[inherit_doc]
scoped notation "ψ" => Chebyshev.psi

/-- The sum of `log p` over primes `p ≤ x`. -/
noncomputable def theta (x : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p

@[inherit_doc]
scoped notation "θ" => Chebyshev.theta

theorem psi_nonneg (x : ℝ) : 0 ≤ ψ x :=
  sum_nonneg fun _ _ ↦ (by simp)

theorem theta_nonneg (x : ℝ) : 0 ≤ θ x :=
  sum_nonneg fun n hn ↦ log_nonneg (by aesop)

theorem theta_pos {x : ℝ} (hy : 2 ≤ x) : 0 < θ x := by
  refine sum_pos (fun n hn ↦ log_pos ?_) ⟨2, ?_⟩
  · simp only [mem_filter] at hn; exact_mod_cast hn.2.one_lt
  · simpa using ⟨(le_floor_iff (by grind : 0 ≤ x)).2 hy, Nat.prime_two⟩

theorem psi_eq_sum_Icc (x : ℝ) :
    ψ x = ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n := by
  rw [psi, ← add_sum_Ioc_eq_sum_Icc] <;> simp

theorem theta_eq_sum_Icc (x : ℝ) :
    θ x = ∑ p ∈ Icc 0 ⌊x⌋₊ with p.Prime, log p := by
  rw [theta, sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp

theorem psi_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : ψ x = 0 := by
  apply sum_eq_zero fun n hn ↦ ?_
  simp only [mem_Ioc] at hn
  convert vonMangoldt_apply_one
  have := lt_of_le_of_lt (le_floor_iff' hn.1.ne.symm |>.mp hn.2) hx
  norm_cast at this
  linarith

theorem theta_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : θ x = 0 := by
  apply sum_eq_zero fun n hn ↦ ?_
  convert log_one
  simp only [mem_filter, mem_Ioc] at hn
  have := lt_of_le_of_lt (le_floor_iff' hn.1.1.ne.symm |>.mp hn.1.2) hx
  norm_cast at ⊢ this
  linarith

theorem psi_eq_psi_coe_floor (x : ℝ) : ψ x = ψ ⌊x⌋₊ := by
  unfold psi
  rw [floor_natCast]

theorem theta_eq_theta_coe_floor (x : ℝ) : θ x = θ ⌊x⌋₊ := by
  unfold theta
  rw [floor_natCast]

theorem psi_mono : Monotone ψ := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ioc_subset_Ioc (by rfl) <| floor_le_floor hxy
  · simp

theorem theta_mono : Monotone θ := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ <| Ioc_subset_Ioc_right <| floor_mono hxy
  · simp only [mem_filter]
    exact fun p hp _ ↦ log_nonneg (mod_cast hp.2.one_le)

/-- `θ x` is the log of the product of the primes up to `x`. -/
theorem theta_eq_log_primorial (x : ℝ) : θ x = log (primorial ⌊x⌋₊) := by
  rw [theta_eq_sum_Icc]
  unfold primorial
  rw [cast_prod, log_prod _ _ (fun p hp ↦ by
    exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
  congr 1
  rw [← Nat.range_succ_eq_Icc_zero]

/-- Chebyshev's upper bound: `θ x ≤ c x` with the constant `c = log 4`. -/
theorem theta_le_log4_mul_x {x : ℝ} (hx : 0 ≤ x) : θ x ≤ log 4 * x := by
  rw [theta_eq_log_primorial]
  trans log (4 ^ ⌊x⌋₊)
  · apply log_le_log <;> norm_cast
    exacts [primorial_pos _, primorial_le_4_pow _]
  rw [Real.log_pow, mul_comm]
  gcongr
  exact floor_le hx

/-!
## Relating `ψ` and `θ`

We isolate the contributions of different prime powers to `ψ` and use this to show that `ψ` and `θ`
are close.
-/

/-- A sum over prime powers may be written as a double sum over exponents and then primes. -/
theorem sum_PrimePow_eq_sum_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, f n
      = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, f (p ^ k) := by
  trans ∑ ⟨k, p⟩ ∈ Icc 1 ⌊log x / log 2⌋₊ ×ˢ (Ioc 0 ⌊x⌋₊).filter Nat.Prime
    with p ≤ ⌊x ^ (k : ℝ)⁻¹⌋₊, f (p ^ k)
  · refine (sum_bij (i := fun ⟨k, p⟩ _ ↦ p ^ k) ?_ ?_ ?_ ?_).symm
    · simp +contextual [hx, rpow_nonneg, le_floor_iff, ← Nat.pos_iff_ne_zero, Prime.isPrimePow,
        one_le_iff_ne_zero, le_rpow_inv_iff_of_pos, isPrimePow_pow_iff, Nat.prime_iff]
    · simp +contextual only [hx, rpow_nonneg, le_floor_iff, mem_filter, mem_product, mem_Icc,
        one_le_iff_ne_zero, Nat.pos_iff_ne_zero, mem_Ioc, and_imp, Prod.forall, Prod.mk.injEq]
      intro k₁ p₁ hk₁ _ _ _ hp₁ _ k₂ p₂ hk₂ _ _ _ hp₂ _ H
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₁
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₂
      obtain ⟨rfl, hab⟩ := hp₁.pow_inj hp₂ H
      exact ⟨congrArg Nat.succ hab, rfl⟩
    · simp +contextual only [mem_filter, mem_Ioc, hx, le_floor_iff, and_assoc, rpow_nonneg,
        mem_product, mem_Icc, succ_le_iff, exists_prop, Prod.exists, exists_and_left, and_imp]
      rintro b hb₀ hbx ⟨p, k, hp, hk₀, rfl⟩
      rw [cast_pow] at hbx
      refine ⟨k, hk₀, le_floor ?_, p, hp.nat_prime.pos, ?_, hp.nat_prime, ?_, rfl⟩
      · rw [le_div_iff₀ (log_pos (by norm_num)), ← Real.log_pow]
        refine Real.log_le_log (by simp) (.trans ?_ hbx)
        exact pow_le_pow_left₀ (by norm_num) (mod_cast hp.nat_prime.two_le) _
      · exact (le_self_pow₀ (mod_cast hp.nat_prime.one_le) hk₀.ne').trans hbx
      · simp_all [le_rpow_inv_iff_of_pos]
    · simp
  · rw [sum_filter, sum_product]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [sum_ite, not_le, sum_const_zero, add_zero]
    congr 1
    ext p
    simp only [mem_filter, mem_Ioc]
    refine ⟨fun _ ↦ (by simp_all), fun h ↦ ?_⟩
    simp_all only [mem_Icc, one_div, true_and, and_true]
    grw [h.1.2, floor_le_floor]
    apply rpow_le_self_of_one_le _ (by bound)
    have := one_le_floor_iff _ |>.mp <| le_trans (one_le_cast.mp h.2.one_le) h.1.2
    contrapose! this
    apply rpow_lt_one hx this (by bound)

theorem psi_eq_sum_theta {x : ℝ} (hx : 0 ≤ x) :
    ψ x = ∑ n ∈ Icc 1 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n)) := by
  simp_rw [psi, vonMangoldt_apply, ← sum_filter, sum_PrimePow_eq_sum_sum _ hx]
  apply sum_congr rfl fun _ hk ↦ sum_congr rfl fun _ _ ↦ ?_
  rw [Nat.Prime.pow_minFac _ (by linarith [mem_Icc.mp hk])]
  simp_all

theorem psi_eq_theta_add_sum_theta {x : ℝ} (hx : 2 ≤ x) :
    ψ x = θ x + ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n)) := by
  rw [psi_eq_sum_theta (by linarith), ← add_sum_Ioc_eq_sum_Icc]
  · congr
    simp
  · rw [le_floor_iff' one_ne_zero, le_div_iff₀ (by positivity), cast_one, one_mul]
    gcongr

theorem theta_le_psi (x : ℝ) : θ x ≤ ψ x := by
  by_cases h : x < 2
  · rw [theta_eq_zero_of_lt_two h, psi_eq_zero_of_lt_two h]
  have h : 2 ≤ x := le_of_not_gt h
  rw [psi_eq_theta_add_sum_theta h]
  simp only [le_add_iff_nonneg_right]
  exact sum_nonneg fun _ _ ↦ theta_nonneg _

--Note that a more careful argument could remove the log x in the following with a worse constant.
/-- `|ψ x - θ x| ≤ c √ x log x` with an explicit constant c. -/
theorem abs_psi_sub_theta_le_sqrt_mul_log {x : ℝ} (hx : 1 ≤ x) :
    |ψ x - θ x| ≤ 2 * x.sqrt * x.log := by
  by_cases hsmall : x < 2
  · rw [psi_eq_zero_of_lt_two hsmall, theta_eq_zero_of_lt_two hsmall, sub_zero, abs_zero]
    bound
  have hx : 2 ≤ x := le_of_not_gt hsmall
  rw [psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]
  apply le_trans <| abs_sum_le_sum_abs ..
  simp_rw [abs_of_nonneg <| theta_nonneg _]
  trans ∑ i ∈ Icc 2 ⌊log x / log 2⌋₊, log 4 * x.sqrt
  · apply sum_le_sum fun i hi ↦ ?_
    apply le_trans (theta_le_log4_mul_x (rpow_nonneg (by linarith) _))
    rw [sqrt_eq_rpow]
    gcongr <;> simp_all
  simp only [sum_const, card_Icc, reduceSubDiff, nsmul_eq_mul]
  calc
  _ ≤ (log x / log 2) * (log 4 * √x) := by
    gcongr
    rw [cast_sub]
    · trans ↑⌊log x / log 2⌋₊
      · linarith
      · exact floor_le (by bound)
    apply le_floor
    norm_cast
    apply one_le_div _ |>.mpr <;> bound
  _ = (log 4 / log 2) * x.sqrt * x.log := by ring
  _ = _ := by
    congr
    rw [(by norm_num : (4 : ℝ) = 2 ^ 2), Real.log_pow]
    have hlog : log (2 : ℝ) ≠ 0 := ne_of_gt (log_pos (by norm_num))
    norm_num [hlog]

/-- Explicit upper bound on `ψ`. -/
theorem psi_le {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ log 4 * x + 2 * x.sqrt * x.log := by
  calc
  _ = ψ x - θ x + θ x := by ring
  _ ≤ 2 * x.sqrt * x.log + log 4 * x := by
    gcongr
    · exact le_trans (le_abs_self _) (abs_psi_sub_theta_le_sqrt_mul_log hx)
    · exact theta_le_log4_mul_x (by linarith)
  _ = _ := by ring

/-- Chebyshev's bound `ψ x ≤ c x` with an explicit constant.
Note that `Chebyshev.psi_le` gives a sharper bound with a better main term. -/
theorem psi_le_const_mul_self {x : ℝ} (hx : 0 ≤ x) :
    ψ x ≤ (log 4 + 4) * x := by
  by_cases hsmall : x < 1
  · rw [psi_eq_zero_of_lt_two (by linarith)]
    bound
  have hx : 1 ≤ x := le_of_not_gt hsmall
  apply le_trans (psi_le hx)
  rw [add_mul]
  gcongr 1
  grw [sqrt_eq_rpow, log_le_rpow_div (ε := 1 / 2) (by linarith) (by linarith), ← mul_div_assoc,
    ← mul_one_div]
  nth_rw 2 [mul_assoc]
  rw [← rpow_add (by linarith)]
  norm_num
  linarith


end Chebyshev
end

/-! ## HardySupport.ChebyshevLower -/
section
/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in third_party/mathlib-LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde

The prime-power reindexing and binomial argument adapt the newer upstream
Chebyshev development; the product formulation is local to this port.
-/



/-!
An elementary lower bound for the genuine von Mangoldt sum on Mathlib 4.24.
The prime-power product below is a common multiple of all binomial coefficients
in row n. Its logarithm is exactly psi(n). This is the standard lcm argument,
using the prime product directly to avoid an unnecessary finite-lcm API port.
-/

noncomputable section
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log

namespace Chebyshev

def primePowerProduct (n : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 n).filter Nat.Prime, p ^ (Nat.log p n)

theorem primePowerProduct_pos (n : ℕ) : 0 < primePowerProduct n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

theorem choose_dvd_primePowerProduct {n k : ℕ} (hkn : k ≤ n) :
    n.choose k ∣ primePowerProduct n := by
  rw [← Nat.factorization_prod_pow_eq_self (Nat.choose_ne_zero hkn)]
  change (∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p) ∣ _
  apply dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ =>
    pow_dvd_pow p Nat.factorization_choose_le_log))
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpprime.one_le, ?_⟩, hpprime⟩
  by_contra hpn
  have hz := Nat.factorization_choose_eq_zero_of_lt (k := k) (lt_of_not_ge hpn)
  exact (Finsupp.mem_support_iff.mp hp) hz

theorem two_pow_le_mul_primePowerProduct (n : ℕ) :
    2 ^ n ≤ (n + 1) * primePowerProduct n := by
  calc
    _ = ∑ k ∈ range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ ∑ k ∈ range (n + 1), primePowerProduct n := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.le_of_dvd (primePowerProduct_pos n)
        (choose_dvd_primePowerProduct (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = _ := by simp

theorem psi_eq_sum_mul_log_prime (n : ℕ) :
    ψ n = ∑ p ∈ (Icc 1 n).filter Nat.Prime, (Nat.log p n : ℝ) * log p := by
  calc
    _ = ∑ m ∈ Icc 1 n, Λ m := by
      simp only [psi, Nat.floor_natCast]
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      · intros; rfl
    _ = ∑ m ∈ ((Icc 1 n).filter Nat.Prime).biUnion
        (fun p => (Icc 1 (Nat.log p n)).image (p ^ ·)), Λ m := by
      refine (sum_subset (fun q hq => ?_) (fun x hx hnot => ?_)).symm
      · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
        obtain ⟨p, ⟨⟨_, _⟩, hp⟩, k, ⟨hk, hkn⟩, rfl⟩ := hq
        exact ⟨Nat.one_le_pow _ _ hp.one_le, Nat.pow_le_of_le_log (by omega) hkn⟩
      · apply vonMangoldt_eq_zero_iff.mpr
        intro hpow
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp hpow
        apply hnot
        have hpn : p ≤ n := (Nat.le_of_dvd (pow_pos hp.pos k)
          (dvd_pow_self p (by omega))).trans (mem_Icc.mp hx).2
        exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpn⟩, hp⟩,
          mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt
            (mem_Icc.mp hx).2⟩, rfl⟩⟩
    _ = ∑ p ∈ (Icc 1 n).filter Nat.Prime,
        ∑ q ∈ (Icc 1 (Nat.log p n)).image (p ^ ·), Λ q := by
      apply Finset.sum_biUnion
      intro p hp q hq hpq
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, hzb⟩ := Finset.mem_image.mp hz'
      have hpp := (mem_filter.mp hp).2
      have hqp := (mem_filter.mp hq).2
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (mem_Icc.mp ha).1)
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (mem_Icc.mp hb).1)
      exact hpq (hpp.pow_inj hqp (hza.trans hzb.symm)).1
    _ = ∑ p ∈ (Icc 1 n).filter Nat.Prime,
        ∑ k ∈ Icc 1 (Nat.log p n), Λ (p ^ k) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_image
      intro a ha b hb hab
      exact Nat.pow_right_injective (mem_filter.mp hp).2.two_le hab
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpp := (mem_filter.mp hp).2
      rw [Finset.sum_congr rfl (fun k hk =>
        (vonMangoldt_apply_pow (Nat.ne_of_gt (mem_Icc.mp hk).1)).trans
          (vonMangoldt_apply_prime hpp))]
      simp

theorem psi_eq_log_primePowerProduct (n : ℕ) :
    ψ n = log (primePowerProduct n) := by
  rw [psi_eq_sum_mul_log_prime]
  unfold primePowerProduct
  rw [Nat.cast_prod, Real.log_prod _ _ (fun p hp => by
    exact_mod_cast pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)]
  simp [Nat.cast_pow, Real.log_pow]

theorem psi_ge (n : ℕ) : (n : ℝ) * log 2 - log ((n : ℝ) + 1) ≤ ψ n := by
  have h := two_pow_le_mul_primePowerProduct n
  have hr : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (primePowerProduct n : ℝ) := by
    exact_mod_cast h
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n) hr
  rw [Real.log_pow, Real.log_mul (by positivity)
    (by exact_mod_cast (primePowerProduct_pos n).ne')] at hl
  rw [psi_eq_log_primePowerProduct]
  linarith

end Chebyshev
end
end
