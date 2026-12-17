import HardySupport.AbelLower
import HardySupport.ChebyshevLower
import Mathlib.NumberTheory.LSeries.RiemannZeta
import HardySupport.PrimePowerDistance
import HardySupport.Rankin
import HardySupport.LogarithmicWeights
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.MangoldtDirichletBound -/
section




/-!
# The positive Mangoldt Dirichlet series near s = 1

Revision 8 draft, repaired for the Lean/Mathlib 4.24.0 pin. This proof uses the elementary Chebyshev
upper bound and its proved residue of zeta at 1. It does not assume RH, GRH,
a prime-number theorem, or the estimate for zeta'/zeta that it supplies.

The n+1 indexing avoids any convention for a zeroth Dirichlet-series term.
See scripts/verify_landau_numerator.py and its saved compiler/axiom evidence.
-/

noncomputable section
open scoped BigOperators Topology
open Filter
namespace HardyNearZeros

/-- The elementary constant in Mathlib's Chebyshev upper bound. -/
def mangoldtChebyshevConstant : Real := Real.log 4 + 4

/-- Positive ordinary Dirichlet weight, indexed by n+1. -/
def positiveDirichletWeight (s : Real) (n : Nat) : Real :=
  1 / ((n + 1 : Nat) : Real) ^ s

/-- Actual von Mangoldt coefficients, not an abstract positive sequence. -/
def mangoldtDirichletWeight (s : Real) (n : Nat) : Real :=
  ArithmeticFunction.vonMangoldt (n + 1) * positiveDirichletWeight s n

def mangoldtDirichletMass (s : Real) : Real :=
  ∑' n, mangoldtDirichletWeight s n

theorem mangoldtChebyshevConstant_pos : 0 < mangoldtChebyshevConstant := by
  have h := Real.log_nonneg (by norm_num : (1 : Real) <= 4)
  unfold mangoldtChebyshevConstant
  linarith

theorem positiveDirichletWeight_nonneg (s : Real) (n : Nat) :
    0 <= positiveDirichletWeight s n := by
  unfold positiveDirichletWeight
  positivity

theorem mangoldtDirichletWeight_nonneg (s : Real) (n : Nat) :
    0 <= mangoldtDirichletWeight s n := by
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (positiveDirichletWeight_nonneg s n)

theorem positiveDirichletWeight_antitone {s : Real} (hs : 0 <= s) :
    Antitone (positiveDirichletWeight s) := by
  intro m n hmn
  unfold positiveDirichletWeight
  apply one_div_le_one_div_of_le
  · positivity
  · exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1) hs

theorem positiveDirichletWeight_summable {s : Real} (hs : 1 < s) :
    Summable (positiveDirichletWeight s) := by
  simpa only [positiveDirichletWeight] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)

theorem mangoldt_prefix_eq_psi (n : Nat) :
    HardySupport.AbelUpper.prefix
      (fun k => ArithmeticFunction.vonMangoldt (k + 1)) n =
      Chebyshev.psi (n : Real) := by
  classical
  unfold HardySupport.AbelUpper.prefix Chebyshev.psi
  simp only [Nat.floor_natCast]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,
      Finset.sum_Ioc_succ_top (show 0 <= n from Nat.zero_le n), ih]

theorem mangoldt_prefix_le (n : Nat) :
    HardySupport.AbelUpper.prefix
      (fun k => ArithmeticFunction.vonMangoldt (k + 1)) n <=
      mangoldtChebyshevConstant * (n : Real) := by
  rw [mangoldt_prefix_eq_psi]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

/-- Quantitative comparison for every real s > 1, with convergence included. -/
theorem mangoldt_mass_comparison {s : Real} (hs : 1 < s) :
    Summable (mangoldtDirichletWeight s) ∧
      mangoldtDirichletMass s <= mangoldtChebyshevConstant *
        ∑' n, positiveDirichletWeight s n := by
  exact HardySupport.AbelUpper.summable_and_tsum_le
    (fun n => ArithmeticFunction.vonMangoldt (n + 1))
    (positiveDirichletWeight s) mangoldtChebyshevConstant
    mangoldtChebyshevConstant_pos.le
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg) mangoldt_prefix_le
    (positiveDirichletWeight_nonneg s)
    (positiveDirichletWeight_antitone (by linarith))
    (positiveDirichletWeight_summable hs)

/-- Removing the harmless n=0 term from the ordinary zeta series. -/
theorem positiveDirichletWeight_tsum_eq {s : Real} (hs : 1 < s) :
    (∑' n, positiveDirichletWeight s n) =
      ∑' n : Nat, 1 / (n : Real) ^ s := by
  have h := (Real.summable_one_div_nat_rpow.mpr hs).tsum_eq_zero_add
  have hs0 : s ≠ 0 := by linarith
  simpa [positiveDirichletWeight, Real.zero_rpow hs0] using h.symm

/-- The scalar zeta residue supplied by Mathlib, with the positive indexing. -/
theorem tendsto_normalized_positiveDirichletMass :
    Tendsto (fun s : Real => (s - 1) *
      ∑' n, positiveDirichletWeight s n)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  apply tendsto_sub_mul_tsum_nat_rpow.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [positiveDirichletWeight_tsum_eq hs]

/-- s(T)=1+1/log T approaches 1 from the right, not through the pole. -/
theorem tendsto_rightContourAbscissa :
    Tendsto (fun T : Real => 1 + 1 / Real.log T) atTop
      (nhdsWithin 1 (Set.Ioi 1)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hi : Tendsto (fun T : Real => 1 / Real.log T) atTop (nhds 0) := by
      simpa only [one_div] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    simpa using tendsto_const_nhds.add hi
  · filter_upwards [eventually_gt_atTop (2 : Real)] with T hT
    have hp : 0 < Real.log T := Real.log_pos (by linarith)
    change 1 < 1 + 1 / Real.log T
    linarith [one_div_pos.mpr hp]

/-- The scalar estimate needed in the right-contour sum. Its threshold depends
on no endpoint, shift, prime, or resonator parameter. -/
theorem eventually_mangoldtDirichletMass_le_log :
    ∀ᶠ T : Real in atTop,
      Summable (mangoldtDirichletWeight (1 + 1 / Real.log T)) ∧
      mangoldtDirichletMass (1 + 1 / Real.log T) <=
        (2 * mangoldtChebyshevConstant) * Real.log T := by
  have hlim := tendsto_normalized_positiveDirichletMass.comp
    tendsto_rightContourAbscissa
  have htwo := hlim.eventually (gt_mem_nhds (by norm_num : (1 : Real) < 2))
  filter_upwards [htwo, eventually_gt_atTop (2 : Real)] with T hb hT
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hs : 1 < 1 + 1 / Real.log T := by linarith [one_div_pos.mpr hlog]
  obtain ⟨hsum, hmass⟩ := mangoldt_mass_comparison hs
  have hb' : (1 / Real.log T) *
      (∑' n, positiveDirichletWeight (1 + 1 / Real.log T) n) < 2 := by
    simpa only [Function.comp_apply, add_sub_cancel_left] using hb
  have hpser : (∑' n, positiveDirichletWeight (1 + 1 / Real.log T) n) <=
      2 * Real.log T := by
    have hdiv : (∑' n, positiveDirichletWeight (1 + 1 / Real.log T) n) /
        Real.log T < 2 := by simpa [div_eq_mul_inv, mul_comm] using hb'
    exact ((div_lt_iff₀ hlog).1 hdiv).le
  refine ⟨hsum, hmass.trans ?_⟩
  calc
    _ <= mangoldtChebyshevConstant * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hpser mangoldtChebyshevConstant_pos.le
    _ = _ := by ring

end HardyNearZeros
end
end

/-! ## HardyNearZeros.MangoldtIntervalSieve -/
section



/-! The Selberg interval sieve applied to the genuine von Mangoldt function.

Small prime bases are controlled by prime-power sparsity on [x/2,2x].
Large prime bases survive sifting and are bounded by the imported sieve.
-/
noncomputable section

namespace HardyNearZeros.MangoldtIntervalSieve
open HardySupport

theorem primePower_survives_sieve {n : ℕ} (hn : IsPrimePow n) {z : ℝ}
    (hz : z < (n.minFac : ℝ)) :
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n := by
  intro p hp hpz hpn
  rw [← hn.minFac_pow_factorization_eq] at hpn
  have hpb : p ∣ n.minFac := hp.dvd_of_dvd_pow hpn
  have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.minFac_prime hn.ne_one)).1 hpb
  rw [← he] at hz
  linarith

theorem large_base_weight_le {a y z x : ℝ} (hz : 1 ≤ z)
    (hx : 1 ≤ x) (S : Finset ℕ)
    (hI : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + y)
    (hX : ∀ n ∈ S, (n : ℝ) ≤ 2 * x) :
    ∑ n ∈ S with IsPrimePow n ∧ z < (n.minFac : ℝ),
      ArithmeticFunction.vonMangoldt n ≤
      Real.log (2 * x) * BoundingSieve.siftedSum
        (s := (BrunTitchmarsh.primeInterSieve a y z hz).toBoundingSieve) := by
  classical
  let A := S.filter (fun n => IsPrimePow n ∧ z < (n.minFac : ℝ))
  let Q := (Finset.Icc (Nat.ceil a) (Nat.floor (a + y))).filter
    (fun n => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n)
  have hsub : A ⊆ Q := by
    intro n hn
    obtain ⟨hnS, hn, hnb⟩ := Finset.mem_filter.1 hn
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hI n hnS).1, Nat.le_floor (hI n hnS).2⟩, ?_⟩
    exact primePower_survives_sieve hn hnb
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ A, ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * x) := by
    intro n hn
    obtain ⟨hnS, hnp, _⟩ := Finset.mem_filter.1 hn
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hnp.pos) (hX n hnS))
  change ∑ n ∈ A, ArithmeticFunction.vonMangoldt n ≤ _
  calc
    _ ≤ ∑ _n ∈ A, Real.log (2 * x) := Finset.sum_le_sum hterm
    _ = Real.log (2 * x) * (A.card : ℝ) := by simp [mul_comm]
    _ ≤ Real.log (2 * x) * (Q.card : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) hlog
    _ = _ := by
      congr 1
      exact (BrunTitchmarsh.siftedSum_eq_card a y z hz).symm

/-- A single length threshold works for all locations and all finite subsets. -/
theorem eventually_mangoldt_interval_le : ∀ᶠ y : ℝ in Filter.atTop,
    ∀ x a : ℝ, 2 ≤ x → 0 < a → ∀ S : Finset ℕ,
      (∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + y) →
      (∀ n ∈ S, x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
        8 * y * Real.log (2 * x) / Real.log y := by
  filter_upwards [PrimeIntervalBound.eventually_siftedSum_le,
    PrimeIntervalBound.eventually_sqrt_remainder_le] with y hs hy
  intro x a hx ha S hI hX
  have hy0 : 0 < y := by linarith [hy.1]
  have hz : 1 ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hy0.le).2
    simpa using hy.1.le
  have hlx : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hsmall := PrimePowerInterval.small_base_weight_le (by linarith : 0 < x)
    (Real.sqrt_nonneg y) S hX
  have htheta := Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg y)
  have hlarge := large_base_weight_le hz (by linarith : 1 ≤ x) S hI (fun n hn => (hX n hn).2)
  have hlarge' := hlarge.trans (mul_le_mul_of_nonneg_left (hs a ha hz) hlx)
  have hlog4 : Real.log 4 ≤ Real.log (2 * x) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hsmall' : ∑ n ∈ S with IsPrimePow n ∧ (n.minFac : ℝ) ≤ Real.sqrt y,
      ArithmeticFunction.vonMangoldt n ≤ 3 * Real.log (2 * x) * (y / Real.log y) := by
    calc
      _ ≤ 3 * (Real.log 4 * Real.sqrt y) := hsmall.trans (by linarith)
      _ ≤ 3 * Real.log (2 * x) * (y / Real.log y) := by
        calc
          _ = (3 * Real.sqrt y) * Real.log 4 := by ring
          _ ≤ (3 * Real.sqrt y) * Real.log (2 * x) :=
            mul_le_mul_of_nonneg_left hlog4 (by positivity)
          _ = 3 * Real.log (2 * x) * Real.sqrt y := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hy.2.2.2 (by positivity)
  have hsplit : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ S with IsPrimePow n ∧ (n.minFac : ℝ) ≤ Real.sqrt y,
        ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ S with IsPrimePow n ∧ Real.sqrt y < (n.minFac : ℝ),
        ArithmeticFunction.vonMangoldt n) := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hpp : IsPrimePow n
    · by_cases hnb : (n.minFac : ℝ) ≤ Real.sqrt y
      · simp [hpp, hnb, not_lt_of_ge hnb]
      · simp [hpp, hnb, lt_of_not_ge hnb]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]
  rw [hsplit]
  calc
    _ ≤ 3 * Real.log (2 * x) * (y / Real.log y) +
      Real.log (2 * x) * (5 * y / Real.log y) := add_le_add hsmall' hlarge'
    _ = _ := by ring

theorem exists_uniform_mangoldt_threshold : ∃ Y : ℝ, 1 < Y ∧
    ∀ y : ℝ, Y ≤ y → ∀ x a : ℝ, 2 ≤ x → 0 < a → ∀ S : Finset ℕ,
      (∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + y) →
      (∀ n ∈ S, x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
        8 * y * Real.log (2 * x) / Real.log y := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 eventually_mangoldt_interval_le
  refine ⟨max Y 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro y hy
  exact hY y ((le_max_left _ _).trans hy)

end HardyNearZeros.MangoldtIntervalSieve
end
end

/-! ## HardyNearZeros.MangoldtIntervalUniform -/
section


/-! Remove the length threshold from the Mangoldt interval sieve estimate. -/
noncomputable section

namespace HardyNearZeros.MangoldtIntervalUniform

theorem card_interval_le {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    (S : Finset ℕ) (hI : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + y) :
    (S.card : ℝ) ≤ y + 1 := by
  have hsub : S ⊆ Finset.Icc (Nat.ceil a) (Nat.floor (a + y)) := by
    intro n hn
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hI n hn).1, Nat.le_floor (hI n hn).2⟩
  have hc : (S.card : ℝ) ≤ ((Finset.Icc (Nat.ceil a) (Nat.floor (a + y))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hc.trans ?_
  rw [Nat.card_Icc]
  by_cases hh : Nat.ceil a ≤ Nat.floor (a + y) + 1
  · rw [Nat.cast_sub hh, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ a + y by linarith), Nat.le_ceil a]
  · rw [Nat.sub_eq_zero_of_le (by omega : Nat.floor (a + y) + 1 ≤ Nat.ceil a)]
    norm_num
    linarith

theorem crude_weight_le {a y x : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hx : 1 ≤ x)
    (S : Finset ℕ) (hI : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + y)
    (hX : ∀ n ∈ S, (n : ℝ) ≤ 2 * x) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ (y + 1) * Real.log (2 * x) := by
  calc
    _ ≤ ∑ _n ∈ S, Real.log (2 * x) := by
      apply Finset.sum_le_sum
      intro n hn
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (ha.trans_le (hI n hn).1) (hX n hn))
    _ = (S.card : ℝ) * Real.log (2 * x) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_interval_le ha hy S hI)
      (Real.log_nonneg (by linarith))

/-- An absolute constant works for all interval lengths y≥2 and locations. -/
theorem exists_uniform_constant : ∃ C : ℝ, 0 < C ∧
    ∀ x a y : ℝ, 2 ≤ x → 0 < a → 2 ≤ y → ∀ S : Finset ℕ,
      (∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + y) →
      (∀ n ∈ S, x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
        C * y * Real.log (2 * x) / Real.log (2 * y) := by
  obtain ⟨Y, hY1, hY⟩ := MangoldtIntervalSieve.exists_uniform_mangoldt_threshold
  let C := 16 + 2 * Real.log (2 * Y)
  have hYlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro x a y hx ha hy S hI hX
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  have hlx : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ y * Real.log (2 * x) := mul_nonneg hy0.le hlx
  by_cases hyy : Y ≤ y
  · refine (hY y hyy x a hx ha S hI hX).trans ?_
    have hlog : Real.log (2 * y) ≤ 2 * Real.log y := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy0.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy]
    have hratio : 8 / Real.log y ≤ C / Real.log (2 * y) := by
      apply (div_le_div_iff₀ hl hl2).2
      have hC16 : 16 ≤ C := by dsimp [C]; linarith
      nlinarith
    have hh := mul_le_mul_of_nonneg_right hratio hL
    convert hh using 1 <;> ring
  · have hcrude := crude_weight_le ha hy0.le (by linarith : 1 ≤ x) S hI (fun n hn => (hX n hn).2)
    have hlog : Real.log (2 * y) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by positivity) (by linarith)
    have hratio : 2 ≤ C / Real.log (2 * y) := by
      rw [le_div_iff₀ hl2]
      dsimp [C]
      linarith
    have hh := mul_le_mul_of_nonneg_right hratio hL
    calc
      _ ≤ (y + 1) * Real.log (2 * x) := hcrude
      _ ≤ 2 * (y * Real.log (2 * x)) := by nlinarith
      _ ≤ _ := by convert hh using 1 <;> ring

end HardyNearZeros.MangoldtIntervalUniform
end
end

/-! ## HardyNearZeros.MangoldtLogMoment -/
section





/-!
# Explicit finite von Mangoldt log moments

Revision 11 source, repaired on Lean/Mathlib 4.24.0 in the local continuation.
See scripts/verify_prime_input.ps1 and validation/local-prime-core-status.json.
The genuine Mathlib von Mangoldt function is used. The lower estimate uses
the locally checked Chebyshev port, without a prime-bound hypothesis or PNT.

Main target: for x > 0 with log x >= 128,
  (log x)^2/16 <= sum_{1 <= n <= x} Lambda(n)*log(n)/n.
The deliberately large explicit threshold is harmless in the paper's
fixed-epsilon asymptotic argument.
-/
noncomputable section
namespace HardyNearZeros
namespace MangoldtLogMoment
open HardySupport HardySupport.AbelUpper HardySupport.LogarithmicWeights

def coefficient (k : Nat) : Real := ArithmeticFunction.vonMangoldt (k + 1)

def reciprocalMass (n : Nat) : Real :=
  (Finset.range n).sum (fun k => coefficient k / ((k : Real) + 1))

def logMass (n : Nat) : Real :=
  (Finset.range n).sum (fun k =>
    coefficient k * Real.log ((k : Real) + 1) / ((k : Real) + 1))

/-- Positive integer indices, with the real cutoff left unchanged. -/
def moment (x : Real) : Real :=
  (Finset.Icc 1 (Nat.floor x)).sum (fun n =>
    ArithmeticFunction.vonMangoldt n * Real.log (n : Real) / (n : Real))

theorem prefix_eq_psi (n : Nat) :
    «prefix» coefficient n = Chebyshev.psi (n : Real) := by
  unfold «prefix» coefficient Chebyshev.psi
  simp only [Nat.floor_natCast]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,
      Finset.sum_Ioc_succ_top (show 0 <= n from Nat.zero_le n), ih]

theorem log_four_le_three : Real.log 4 <= 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 4)
  norm_num at h
  exact h

theorem half_le_log_two : (1 / 2 : Real) <= Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : Real) < 2)
  norm_num at h
  linarith

/-- A coarse global elementary estimate, valid even at n=0. -/
theorem log_succ_le_quarter_add_three (n : Nat) :
    Real.log ((n : Real) + 1) <= (n : Real) / 4 + 3 := by
  have hp : 0 < ((n : Real) + 1) / 4 := by positivity
  have h := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (by positivity) (by norm_num)] at h
  linarith [log_four_le_three]

/-- No asymptotic assumption: these prefix bounds hold for every n. -/
theorem prefix_bounds (n : Nat) :
    (n : Real) / 4 - 3 <= «prefix» coefficient n ∧
      «prefix» coefficient n <= 7 * (n : Real) := by
  rw [prefix_eq_psi]
  constructor
  · have h := Chebyshev.psi_ge n
    have hl := log_succ_le_quarter_add_three n
    have hc := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg n)
    nlinarith
  · have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
    have hc := mul_le_mul_of_nonneg_right log_four_le_three (Nat.cast_nonneg n)
    nlinarith

theorem coefficient_nonneg (k : Nat) : 0 <= coefficient k := by
  exact ArithmeticFunction.vonMangoldt_nonneg

theorem reciprocal_antitone : Antitone (fun k : Nat => 1 / ((k : Real) + 1)) := by
  intro m n hmn
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

theorem reciprocalMass_upper (n : Nat) :
    reciprocalMass n <= 7 * (1 + Real.log ((n : Real) + 1)) := by
  have h := weighted_prefix_le_const coefficient
    (fun k => 1 / ((k : Real) + 1)) 7
    (fun m => (prefix_bounds m).2) (fun _ => by positivity)
    reciprocal_antitone n
  have hs := mul_le_mul_of_nonneg_left (reciprocal_sum_le n) (by norm_num : (0 : Real) <= 7)
  simpa [reciprocalMass, div_eq_mul_inv] using h.trans hs

/-- Weighted Chebyshev lower bound, retaining the boundary defect. -/
theorem shiftedLogMass_lower (n : Nat) :
    primitive ((n : Real) + 1) / 4 - 3 <=
      logMass n + reciprocalMass n := by
  have h := AbelLower.weighted_prefix_ge_sub coefficient
    (fun k => weight ((k : Real) + 1)) (1/4) 3 (by norm_num)
    (fun m => by simpa [div_eq_mul_inv, mul_comm] using (prefix_bounds m).1)
    (fun k => weight_nonneg (by simp)) weight_nat_antitone n
  have hl := mul_le_mul_of_nonneg_left (primitive_le_weight_sum n)
    (by norm_num : (0 : Real) <= 1/4)
  have heq : (Finset.range n).sum (fun k => coefficient k * weight ((k : Real) + 1)) =
      logMass n + reciprocalMass n := by
    unfold logMass reciprocalMass
    rw [<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    unfold weight
    ring
  rw [heq] at h
  norm_num [weight] at h
  dsimp [weight] at hl
  linarith

/-- A fully explicit polynomial lower bound, valid for every natural cutoff. -/
theorem logMass_lower_polynomial (n : Nat) :
    (Real.log ((n : Real) + 1)) ^ 2 / 8 -
      (27/4 : Real) * Real.log ((n : Real) + 1) - 10 <= logMass n := by
  have hl := shiftedLogMass_lower n
  have hu := reciprocalMass_upper n
  unfold primitive at hl
  linarith

/-- The elementary absorption of the linear and constant losses. -/
theorem polynomial_absorption {u : Real} (hu : 128 <= u) :
    u ^ 2 / 16 <= u ^ 2 / 8 - (27/4 : Real) * u - 10 := by
  have hprod : 0 <= (u - 128) * (u + 20) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem logMass_lower {n : Nat} (hn : 128 <= Real.log ((n : Real) + 1)) :
    (Real.log ((n : Real) + 1)) ^ 2 / 16 <= logMass n :=
  (polynomial_absorption hn).trans (logMass_lower_polynomial n)

/-- A coarse matching upper estimate; no lower estimate is an input. -/
theorem logMass_upper (n : Nat) :
    logMass n <= 7 * Real.log ((n : Real) + 1) *
      (1 + Real.log ((n : Real) + 1)) := by
  have hterm : logMass n <= Real.log ((n : Real) + 1) * reciprocalMass n := by
    unfold logMass reciprocalMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : (k : Real) + 1 <= (n : Real) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Finset.mem_range.mp hk).le 1
    have hlog := Real.log_le_log (by positivity : 0 < (k : Real) + 1) hkn
    have hpos : 0 <= coefficient k / ((k : Real) + 1) :=
      div_nonneg (coefficient_nonneg k) (by positivity)
    calc
      _ = Real.log ((k : Real) + 1) * (coefficient k / ((k : Real) + 1)) := by ring
      _ <= _ := mul_le_mul_of_nonneg_right hlog hpos
  have hu := mul_le_mul_of_nonneg_left (reciprocalMass_upper n)
    (Real.log_nonneg (by simp : 1 <= (n : Real) + 1))
  nlinarith

/-- Identification of the range-indexed sum with the paper's positive indices. -/
theorem logMass_eq_Icc (n : Nat) :
    logMass n = (Finset.Icc 1 n).sum (fun k =>
      ArithmeticFunction.vonMangoldt k * Real.log (k : Real) / (k : Real)) := by
  induction n with
  | zero => simp [logMass]
  | succ n ih =>
    unfold logMass at ih ⊢
    rw [Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (show 1 <= n + 1 from Nat.succ_le_succ (Nat.zero_le n))]
    rw [ih]
    simp [coefficient, Nat.cast_add, Nat.cast_one]

/-- The actual finite Mangoldt moment needed by Proposition 1. -/
theorem moment_lower {x : Real} (hx : 0 < x) (hlog : 128 <= Real.log x) :
    (Real.log x) ^ 2 / 16 <= moment x := by
  have hxf : x <= (Nat.floor x : Real) + 1 := (Nat.lt_floor_add_one x).le
  have hl := Real.log_le_log hx hxf
  have h := logMass_lower (n := Nat.floor x) (hlog.trans hl)
  have hs : (Real.log x) ^ 2 <= (Real.log ((Nat.floor x : Real) + 1)) ^ 2 := by
    nlinarith
  rw [logMass_eq_Icc] at h
  exact (div_le_div_of_nonneg_right hs (by norm_num)).trans h

/-- A conventional, explicit real threshold. -/
theorem moment_lower_of_exp_le {x : Real} (hx : Real.exp 128 <= x) :
    (Real.log x) ^ 2 / 16 <= moment x := by
  have hx0 : 0 < x := (Real.exp_pos 128).trans_le hx
  have hl := Real.log_le_log (Real.exp_pos 128) hx
  rw [Real.log_exp] at hl
  exact moment_lower hx0 hl

end MangoldtLogMoment
end HardyNearZeros
end
end

/-! ## HardyNearZeros.MertensVonMangoldt -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in third_party/mathlib-LICENSE.
Authors: Axiom Math

Adapted from PrimeGapsLib/PrimeGapsTheory/NumberTheory/PrimeSumEstimates.lean
to the pinned Lean/Mathlib 4.24.0. The missing divisor-summation identity is
proved directly here; the existing checked Chebyshev port is reused.
-/




noncomputable section
namespace HardyNearZeros.MertensVonMangoldt
open ArithmeticFunction Real
open scoped Nat

theorem log_factorial_identity (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, Real.log n) =
      ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    have hfilter : (Finset.Ioc 0 (N + 1)).filter (fun d => d ∣ N + 1) = (N + 1).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hdiv⟩
        exact ⟨hdiv, by omega⟩
      · rintro ⟨hdiv, hn⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdiv (by omega)
        exact ⟨⟨hd0, Nat.le_of_dvd (by omega) hdiv⟩, hdiv⟩
    have hs : (∑ d ∈ Finset.Ioc 0 (N + 1), vonMangoldt d * (((N + 1) / d : ℕ) : ℝ)) =
        (∑ d ∈ Finset.Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ)) + Real.log (N + 1) := by
      have he : (∑ d ∈ Finset.Ioc 0 (N + 1), vonMangoldt d * (((N + 1) / d : ℕ) : ℝ)) =
          (∑ d ∈ Finset.Ioc 0 (N + 1), vonMangoldt d * ((N / d : ℕ) : ℝ)) +
          ∑ d ∈ Finset.Ioc 0 (N + 1), if d ∣ N + 1 then vonMangoldt d else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Nat.succ_div]
        split_ifs <;> push_cast <;> ring
      rw [he, Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [← Finset.sum_filter, hfilter, vonMangoldt_sum]
      norm_cast
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, hs]
    norm_cast

theorem floor_error (N : ℕ) :
    |(∑ d ∈ Finset.Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ)) -
      (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d| ≤
        ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  have hd0 := (Finset.mem_Ioc.mp hd).1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
  have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hdm : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N d
  have hmod : ((N % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt N hd0
  have hlt : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdpos]
    nlinarith
  have he : (N : ℝ) * (vonMangoldt d / d) = vonMangoldt d * ((N : ℝ) / d) := by ring
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg hL]
  have hh : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right hL hh

theorem sum_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n = Real.log (N ! : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring

theorem log_factorial_bound {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Ioc 0 N, Real.log n) - (N : ℝ) * Real.log N| ≤ (N : ℝ) := by
  have hNe : N ≠ 0 := by omega
  have hup : (∑ n ∈ Finset.Ioc 0 N, Real.log n) ≤ (N : ℝ) * Real.log N := by
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log N := Finset.sum_le_sum (fun n hn =>
        Real.log_le_log (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
          (by exact_mod_cast (Finset.mem_Ioc.mp hn).2))
      _ = _ := by simp
  have hlo := Stirling.le_log_factorial_stirling hNe
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  rw [← sum_log_eq_log_factorial] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem integer_mertens {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d) - Real.log N| ≤ Real.log 4 + 5 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfloat := floor_error N
  rw [← log_factorial_identity] at hfloat
  have hpsi := Chebyshev.psi_le_const_mul_self (x := N) (by positivity)
  have hpsi' : (∑ d ∈ Finset.Ioc 0 N, vonMangoldt d) ≤ (Real.log 4 + 4) * (N : ℝ) := by
    simpa only [Chebyshev.psi, Nat.floor_natCast] using hpsi
  have hstir := log_factorial_bound hN
  have hcomb : (N : ℝ) * |(∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d) - Real.log N| ≤
      (N : ℝ) * (Real.log 4 + 5) := by
    have he : (N : ℝ) * |(∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d) - Real.log N| =
        |(N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d) - (N : ℝ) * Real.log N| := by
      rw [← mul_sub, abs_mul, abs_of_pos hNpos]
    rw [he]
    have hh := abs_sub_le ((N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d)
      (∑ n ∈ Finset.Ioc 0 N, Real.log n) ((N : ℝ) * Real.log N)
    have hfs : |(N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, vonMangoldt d / d) -
        (∑ n ∈ Finset.Ioc 0 N, Real.log n)| ≤ ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d := by
      simpa only [abs_sub_comm] using hfloat
    nlinarith only [hh, hfs, hstir, hpsi']
  exact le_of_mul_le_mul_left hcomb hNpos

end HardyNearZeros.MertensVonMangoldt
end
end

/-! ## HardyNearZeros.MertensPrefix -/
section


/-! The elementary von Mangoldt Mertens bound with real endpoints.
This module imports no ClassicalInputs declaration. -/
noncomputable section
namespace HardyNearZeros.MertensPrefix
open ArithmeticFunction

def coefficient (n : ℕ) : ℝ := vonMangoldt n / n
def partialSum (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coefficient n
def errorConstant : ℝ := Real.log 4 + 6

theorem prefix_eq_Ioc (x : ℝ) : partialSum x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt n / n := by
  unfold partialSum coefficient
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊)]
  simp

theorem errorConstant_pos : 0 < errorConstant := by
  unfold errorConstant
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

theorem prefix_bound {x : ℝ} (hx : 2 ≤ x) : |partialSum x - Real.log x| ≤ errorConstant := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hNpos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hN1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have ht : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hlo := Real.log_le_log hNpos hfloor
  have hhi := Real.log_le_log (show 0 < x by linarith) ht
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at hhi
  have hl2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdiff : |Real.log (⌊x⌋₊ : ℝ) - Real.log x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := MertensVonMangoldt.integer_mertens hN
  rw [← prefix_eq_Ioc] at hm
  have hh := abs_sub_le (partialSum x) (Real.log (⌊x⌋₊ : ℝ)) (Real.log x)
  unfold errorConstant
  linarith only [hh, hm, hdiff]

end HardyNearZeros.MertensPrefix
end
end

/-! ## HardyNearZeros.MertensLogWeights -/
section



/-! Calculus for the reciprocal-square-logarithmic Abel weight. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.MertensLogWeights

def weight (t : ℝ) : ℝ := 1 / (Real.log t) ^ 2
def weightDeriv (t : ℝ) : ℝ := -2 / (t * (Real.log t) ^ 3)
def envelope (t : ℝ) : ℝ := 2 / (t * (Real.log t) ^ 3)

theorem weight_hasDerivAt {t : ℝ} (ht : 1 < t) : HasDerivAt weight (weightDeriv t) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hh := (hasDerivAt_const t (1 : ℝ)).div ((Real.hasDerivAt_log ht0.ne').pow 2)
    (pow_ne_zero 2 hl.ne')
  convert hh using 1
  · dsimp [weightDeriv]
    field_simp
    ring

theorem weight_continuousAt {t : ℝ} (ht : 1 < t) : ContinuousAt weight t :=
  (weight_hasDerivAt ht).continuousAt

theorem envelope_continuousAt {t : ℝ} (ht : 1 < t) : ContinuousAt envelope t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.continuousAt_log ht0.ne'
  exact continuousAt_const.div (continuousAt_id.mul (hl.pow 3)) (by
    have := Real.log_pos ht
    positivity)

theorem weightDeriv_continuousAt {t : ℝ} (ht : 1 < t) : ContinuousAt weightDeriv t := by
  have he : weightDeriv = fun u => -envelope u := by funext u; unfold weightDeriv envelope; ring
  rw [he]
  exact (envelope_continuousAt ht).neg

theorem envelope_integral {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, envelope t) = weight x - weight y := by
  have hi : IntervalIntegrable envelope volume x y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxy
    intro t ht
    exact (envelope_continuousAt (by linarith [ht.1] : 1 < t)).continuousWithinAt
  have hd : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun u => -weight u) (envelope t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    convert (weight_hasDerivAt (by linarith [ht.1] : 1 < t)).neg using 1
    unfold weightDeriv envelope
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  linarith

theorem main_integral {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, weightDeriv t * Real.log t) = 2 / Real.log y - 2 / Real.log x := by
  have hi : IntervalIntegrable (fun t => weightDeriv t * Real.log t) volume x y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxy
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact ((weightDeriv_continuousAt ht1).mul (Real.continuousAt_log (by linarith : t ≠ 0))).continuousWithinAt
  have hd : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun u => 2 / Real.log u) (weightDeriv t * Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hl := Real.log_pos ht1
    have hh := (hasDerivAt_const t (2 : ℝ)).div (Real.hasDerivAt_log (by linarith : t ≠ 0)) hl.ne'
    convert hh using 1
    dsimp [weightDeriv]
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

end HardyNearZeros.MertensLogWeights
end
end

/-! ## HardyNearZeros.MertensWeightedMangoldt -/
section


/-! Abel summation of the elementary Mertens estimate with its precise
reciprocal-logarithmic interval main term. No classical input is assumed. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.MertensWeightedMangoldt
open MertensPrefix MertensLogWeights

theorem weighted_interval_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * coefficient n) -
      (1 / Real.log x - 1 / Real.log y)| ≤ 2 * errorConstant / (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hg : ContinuousOn weightDeriv (Set.Icc x y) := by
    intro t ht
    exact (weightDeriv_continuousAt (by linarith [ht.1] : 1 < t)).continuousWithinAt
  have hgi : IntegrableOn weightDeriv (Set.Icc x y) volume := hg.integrableOn_Icc
  have hgm : IntervalIntegrable (fun t => weightDeriv t * partialSum t) volume x y := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (integrableOn_mul_sum_Icc coefficient hx0.le hgi)
  have hgl : IntervalIntegrable (fun t => weightDeriv t * Real.log t) volume x y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxy
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact ((weightDeriv_continuousAt ht1).mul (Real.continuousAt_log (by linarith : t ≠ 0))).continuousWithinAt
  have he : (∫ t in x..y, weightDeriv t * (partialSum t - Real.log t)) =
      (∫ t in x..y, weightDeriv t * partialSum t) - (∫ t in x..y, weightDeriv t * Real.log t) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hgm hgl
  have habel := sum_mul_eq_sub_sub_integral_mul coefficient hx0.le hxy
    (fun t ht => (weight_hasDerivAt (by linarith [ht.1] : 1 < t)).differentiableAt)
    (f := weight) (by
      apply hgi.congr_fun
      intro t ht
      exact (weight_hasDerivAt (by linarith [ht.1] : 1 < t)).deriv.symm
      exact measurableSet_Icc)
  have habel' : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * coefficient n) =
      weight y * partialSum y - weight x * partialSum x -
        ∫ t in x..y, weightDeriv t * partialSum t := by
    rw [← intervalIntegral.integral_of_le hxy] at habel
    convert habel using 1
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    dsimp only
    rw [(weight_hasDerivAt (by linarith [ht.1] : 1 < t)).deriv]
    rfl
  have hidentity : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * coefficient n) -
      (1 / Real.log x - 1 / Real.log y) =
      weight y * (partialSum y - Real.log y) - weight x * (partialSum x - Real.log x) -
        ∫ t in x..y, weightDeriv t * (partialSum t - Real.log t) := by
    rw [he, habel', main_integral hx hxy]
    dsimp [weight]
    field_simp
    ring
  have henv : IntervalIntegrable (fun t => errorConstant * envelope t) volume x y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxy
    intro t ht
    exact (continuousAt_const.mul (envelope_continuousAt (by linarith [ht.1] : 1 < t))).continuousWithinAt
  have hint : |∫ t in x..y, weightDeriv t * (partialSum t - Real.log t)| ≤
      errorConstant * (weight x - weight y) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hxy
      (Filter.Eventually.of_forall (fun t ht => show ‖weightDeriv t * (partialSum t - Real.log t)‖ ≤
        errorConstant * envelope t from by
        have ht2 : 2 ≤ t := hx.trans ht.1.le
        have hnon : 0 ≤ envelope t := by dsimp [envelope]; have := Real.log_pos (show 1 < t by linarith); positivity
        have hw : ‖weightDeriv t‖ = envelope t := by
          change |weightDeriv t| = _
          have hd : weightDeriv t = -envelope t := by unfold weightDeriv envelope; ring
          rw [hd, abs_neg, abs_of_nonneg hnon]
        rw [norm_mul, hw, Real.norm_eq_abs]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (prefix_bound ht2) hnon)) henv
    rw [intervalIntegral.integral_const_mul, envelope_integral hx hxy, Real.norm_eq_abs] at hh
    exact hh
  have hxerr : |weight x * (partialSum x - Real.log x)| ≤ errorConstant * weight x := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ weight x by unfold weight; positivity)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (prefix_bound hx)
      (show 0 ≤ weight x by unfold weight; positivity)
  have hyerr : |weight y * (partialSum y - Real.log y)| ≤ errorConstant * weight y := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ weight y by unfold weight; positivity)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (prefix_bound (hx.trans hxy))
      (show 0 ≤ weight y by unfold weight; positivity)
  rw [hidentity]
  calc
    _ ≤ |weight y * (partialSum y - Real.log y) - weight x * (partialSum x - Real.log x)| +
        |∫ t in x..y, weightDeriv t * (partialSum t - Real.log t)| := abs_sub _ _
    _ ≤ (|weight y * (partialSum y - Real.log y)| + |weight x * (partialSum x - Real.log x)|) +
        |∫ t in x..y, weightDeriv t * (partialSum t - Real.log t)| := add_le_add_right (abs_sub _ _) _
    _ ≤ (errorConstant * weight y + errorConstant * weight x) +
        errorConstant * (weight x - weight y) := add_le_add (add_le_add hyerr hxerr) hint
    _ = 2 * errorConstant / (Real.log x) ^ 2 := by unfold weight; ring

end HardyNearZeros.MertensWeightedMangoldt
end
end

/-! ## HardyNearZeros.MertensPrimePowers -/
section



/-! Remove higher prime powers using Mathlib's proved summability theorem.
The modulus-one instance removes the residue-class restriction. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.MertensPrimePowers
open ArithmeticFunction MertensPrefix MertensLogWeights

def nonprimeCoeff (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n
def nonprimeMass : ℝ := ∑' n, nonprimeCoeff n
def primeAtom (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log n)

theorem nonprimeCoeff_nonneg (n : ℕ) : 0 ≤ nonprimeCoeff n := by
  unfold nonprimeCoeff
  split_ifs
  · simp
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)

theorem nonprimeCoeff_summable : Summable nonprimeCoeff := by
  have hh := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  apply hh.congr
  intro n
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass, nonprimeCoeff, hz]

theorem nonprimeMass_nonneg : 0 ≤ nonprimeMass :=
  tsum_nonneg nonprimeCoeff_nonneg

theorem weight_antitone {x t : ℝ} (hx : 2 ≤ x) (hxt : x ≤ t) : weight t ≤ weight x := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < x) hxt
  have hsq : (Real.log x) ^ 2 ≤ (Real.log t) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlx) hsq

theorem nonprime_interval_bound {x y : ℝ} (hx : 2 ≤ x) :
    0 ≤ (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * nonprimeCoeff n) ∧
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * nonprimeCoeff n) ≤ weight x * nonprimeMass := by
  classical
  refine ⟨Finset.sum_nonneg (fun n hn => mul_nonneg (by unfold weight; positivity) (nonprimeCoeff_nonneg n)), ?_⟩
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight x * nonprimeCoeff n := by
      apply Finset.sum_le_sum
      intro n hn
      have hxn : x < (n : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ x)).mp (Finset.mem_Ioc.mp hn).1
      exact mul_le_mul_of_nonneg_right (weight_antitone hx hxn.le) (nonprimeCoeff_nonneg n)
    _ = weight x * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, nonprimeCoeff n := by rw [Finset.mul_sum]
    _ ≤ weight x * nonprimeMass := mul_le_mul_of_nonneg_left
      (nonprimeCoeff_summable.sum_le_tsum _ (fun n hn => nonprimeCoeff_nonneg n)) (by unfold weight; positivity)

theorem atom_split (n : ℕ) : weight n * coefficient n =
    (if n.Prime then primeAtom n else 0) + weight n * nonprimeCoeff n := by
  classical
  by_cases hp : n.Prime
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hl : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp only [nonprimeCoeff, hp, if_true, zero_div, mul_zero, add_zero,
      coefficient, vonMangoldt_apply_prime hp, primeAtom, weight]
    field_simp
  · simp only [nonprimeCoeff, hp, if_false, zero_add, coefficient]

theorem open_prime_interval_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, primeAtom p) -
      (1 / Real.log x - 1 / Real.log y)| ≤
        (2 * errorConstant + nonprimeMass) / (Real.log x) ^ 2 := by
  classical
  have he : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * coefficient n) =
      (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, primeAtom p) +
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * nonprimeCoeff n := by
    simp_rw [atom_split]
    rw [Finset.sum_add_distrib, Finset.sum_filter]
  have hm := MertensWeightedMangoldt.weighted_interval_bound hx hxy
  rw [he] at hm
  obtain ⟨hnon, hnp⟩ := nonprime_interval_bound (y := y) hx
  have hi : |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, primeAtom p) -
      (1 / Real.log x - 1 / Real.log y)| ≤
      |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, primeAtom p) +
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * nonprimeCoeff n) -
        (1 / Real.log x - 1 / Real.log y)| +
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * nonprimeCoeff n) := by
    let S := ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, primeAtom p
    let R := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight n * nonprimeCoeff n
    let L := 1 / Real.log x - 1 / Real.log y
    change |S - L| ≤ |S + R - L| + R
    calc
      _ = |(S + R - L) - R| := by congr 1; ring
      _ ≤ |S + R - L| + |R| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (show 0 ≤ R from hnon)]
  exact hi.trans ((add_le_add hm hnp).trans_eq (by unfold weight; ring))

end HardyNearZeros.MertensPrimePowers
end
end

/-! ## HardyNearZeros.MertensInterval -/
section


/-! The exact uniform closed-interval weighted Mertens theorem (C11).
The possible prime at the lower endpoint is included explicitly. -/
noncomputable section
namespace HardyNearZeros.MertensInterval
open MertensPrefix MertensLogWeights MertensPrimePowers

def closedPrimes (x y : ℝ) : Finset ℕ := (Finset.Icc ⌈x⌉₊ ⌊y⌋₊).filter Nat.Prime
def openPrimes (x y : ℝ) : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime

theorem mem_closed {x y : ℝ} (hy : 0 ≤ y) (p : ℕ) :
    p ∈ closedPrimes x y ↔ p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [closedPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hy]
  tauto

theorem mem_open {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    p ∈ openPrimes x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [openPrimes, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff hy]
  tauto

theorem lower_atom_bound {x : ℝ} (hx : 2 ≤ x) :
    1 / (x * Real.log x) ≤ weight x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  unfold weight
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hl) (by nlinarith)

theorem extra_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    0 ≤ (∑ p ∈ closedPrimes x y \ openPrimes x y, primeAtom p) ∧
    (∑ p ∈ closedPrimes x y \ openPrimes x y, primeAtom p) ≤ weight x := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hpoint : ∀ p ∈ closedPrimes x y \ openPrimes x y, (p : ℝ) = x := by
    intro p hp
    obtain ⟨hc, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hprime, hxp, hpy⟩ := (mem_closed hy0 p).mp hc
    have hpx : ¬x < (p : ℝ) := by
      intro hh
      exact hnot ((mem_open hx0 hy0 p).mpr ⟨hprime, hh, hpy⟩)
    exact le_antisymm (le_of_not_gt hpx) hxp
  have hsub : closedPrimes x y \ openPrimes x y ⊆ {⌈x⌉₊} := by
    intro p hp
    apply Finset.mem_singleton.mpr
    have hh := congrArg (fun u : ℝ => ⌈u⌉₊) (hpoint p hp)
    simpa using hh
  have hcard : ((closedPrimes x y \ openPrimes x y).card : ℝ) ≤ 1 := by
    exact_mod_cast (show (closedPrimes x y \ openPrimes x y).card ≤ 1 by
      simpa using Finset.card_le_card hsub)
  refine ⟨Finset.sum_nonneg (fun p hp => ?_), ?_⟩
  · have hpprime := ((mem_closed hy0 p).mp (Finset.mem_sdiff.mp hp).1).1
    unfold primeAtom
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    positivity
  · calc
      _ ≤ ∑ _p ∈ closedPrimes x y \ openPrimes x y, weight x := by
        apply Finset.sum_le_sum
        intro p hp
        unfold primeAtom
        rw [hpoint p hp]
        exact lower_atom_bound hx
      _ = ((closedPrimes x y \ openPrimes x y).card : ℝ) * weight x := by simp
      _ ≤ weight x := by
        simpa using mul_le_mul_of_nonneg_right hcard (show 0 ≤ weight x by unfold weight; positivity)

theorem weighted_mertens : ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
    |(∑ p ∈ (Finset.Icc ⌈x⌉₊ ⌊y⌋₊).filter Nat.Prime,
        1 / ((p : ℝ) * Real.log (p : ℝ))) - (1 / Real.log x - 1 / Real.log y)| ≤
      C / (Real.log x) ^ 2 := by
  classical
  let C := 2 * errorConstant + nonprimeMass + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [errorConstant_pos, nonprimeMass_nonneg]
  refine ⟨C, hC, ?_⟩
  intro x y hx hxy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hsub : openPrimes x y ⊆ closedPrimes x y := by
    intro p hp
    obtain ⟨hprime, hxp, hpy⟩ := (mem_open hx0 hy0 p).mp hp
    exact (mem_closed hy0 p).mpr ⟨hprime, hxp.le, hpy⟩
  have hsplit := Finset.sum_sdiff (f := primeAtom) hsub
  have hopen := open_prime_interval_bound hx hxy
  change |(∑ p ∈ openPrimes x y, primeAtom p) - _| ≤ _ at hopen
  obtain ⟨hnon, hextra⟩ := extra_bound hx hxy
  change |(∑ p ∈ closedPrimes x y, primeAtom p) - _| ≤ _
  calc
    _ = |((∑ p ∈ openPrimes x y, primeAtom p) - (1 / Real.log x - 1 / Real.log y)) +
        ∑ p ∈ closedPrimes x y \ openPrimes x y, primeAtom p| := by
      rw [← hsplit]
      congr 1
      ring
    _ ≤ |(∑ p ∈ openPrimes x y, primeAtom p) - (1 / Real.log x - 1 / Real.log y)| +
        ∑ p ∈ closedPrimes x y \ openPrimes x y, primeAtom p := by
      simpa only [abs_of_nonneg hnon] using abs_add_le
        ((∑ p ∈ openPrimes x y, primeAtom p) - (1 / Real.log x - 1 / Real.log y))
        (∑ p ∈ closedPrimes x y \ openPrimes x y, primeAtom p)
    _ ≤ (2 * errorConstant + nonprimeMass) / (Real.log x) ^ 2 + weight x := add_le_add hopen hextra
    _ = C / (Real.log x) ^ 2 := by dsimp [C, weight]; ring

end HardyNearZeros.MertensInterval
end
end
