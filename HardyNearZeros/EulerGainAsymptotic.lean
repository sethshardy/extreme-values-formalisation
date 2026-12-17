import HardyNearZeros.Taylor
import HardyNearZeros.DenominatorUniformError

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.EulerGainFinite -/
section



/-! Finite gain truncation, with the error deduced from the already proved
C11 prime-sum decay. No lower bound for the gain is assumed. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace HardyNearZeros.EulerGainFinite
open Numerator2PrimeWeights Numerator2EulerFactors Numerator2PrimeParameters

theorem mass_le_product (N : ℝ) : eulerMass N ≤ gainProduct N := by
  apply Finset.prod_le_prod (fun p hp => by positivity)
  intro p hp
  exact le_add_of_nonneg_right (plus_nonneg N p)

theorem error_ratio_le {N σ : ℝ} (hN : 0 < N) (hσ : 0 ≤ σ) :
    gainRankinError N σ / eulerMass N ≤
      Real.exp (Numerator2RankinExponent.exponent N σ) := by
  have hp : (∏ p ∈ resonatorPrimes N,
      (1 + ((primeCoeff N p) ^ 2 + plus N p) * (p : ℝ) ^ σ)) ≤
      Numerator2RankinEuler.globalProduct N σ := by
    apply Finset.prod_le_prod (fun p hp => by
      have := plus_nonneg N p
      positivity)
    intro p hp
    have := plus_nonneg N p
    have := minus_nonneg N (Finset.mem_filter.mp hp).2
    have := Real.rpow_nonneg (Nat.cast_nonneg p) σ
    nlinarith
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hN.le _)) (eulerMass_pos N).le).trans
      (Numerator2RankinExponent.product_ratio_le_exp hN hσ)

theorem eventually_half_product : ∀ᶠ N : ℝ in atTop,
    gainProduct N / 2 ≤ resonatorGain N := by
  filter_upwards [Numerator2PrimeDecay.eventually_decay,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with N h hlog
  have hN : 0 < N := (Real.exp_pos _).trans_le h.1
  have he := DenominatorCompletion.decay_le (by linarith : 1 ≤ Real.log N)
    (by norm_num : (0 : ℝ) < 1 / 2) (by simpa using hlog)
    (by omega : 1 ≤ 2) h.2.2.2
  have hr := (div_le_iff₀ (eulerMass_pos N)).mp ((error_ratio_le hN h.2.1).trans he)
  apply half_gainProduct_le_of_rankin_error hN h.2.1
  linarith [mass_le_product N]

end HardyNearZeros.EulerGainFinite
end
end

/-! ## HardyNearZeros.EulerGainPrimeLower -/
section


/-! Sharp lower bound for the logarithm of the gain product, deduced from
the explicit interval Mertens estimate C11 with its endpoint loss retained. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace HardyNearZeros.EulerGainPrimeLower
open Numerator2PrimeParameters Numerator2PrimeWeights Numerator2MertensSums
open Numerator2EulerFactors

theorem reciprocal_lower {N C : ℝ} (hM : MertensBound C)
    (hL : 2 ≤ resonatorL N) (hm : 2 ≤ ell N) :
    1 / (2 * ell N) - 1 / (ell N) ^ 2 - C / (4 * (ell N) ^ 2) ≤
      ∑ p ∈ activePrimes N, reciprocalLog p := by
  have hL0 : 0 < resonatorL N := by linarith
  have hh := (abs_sub_le_iff.mp (hM ((resonatorL N) ^ 2) (primeCutoff N)
    (by nlinarith) (support_upper hL0 hm))).2
  rw [interval_eq_active hL0, Real.log_pow] at hh
  change (1 / (2 * ell N) - 1 / Real.log (primeCutoff N)) - _ ≤
    C / (2 * ell N) ^ 2 at hh
  have hu : Real.log (primeCutoff N) = (ell N) ^ 2 := by simp [primeCutoff, ell]
  rw [hu] at hh
  have he : C / (2 * ell N) ^ 2 = C / (4 * (ell N) ^ 2) := by ring
  rw [he] at hh
  linarith

theorem plus_closed {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) :
    plus N p = resonatorL N * reciprocalLog p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  unfold plus reciprocalLog
  rw [coefficient_on_active hp]
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (prime_of_mem hp).one_lt)
  field_simp [hp0.ne', (Real.sqrt_pos.mpr hp0).ne', hlp.ne']
  simp only [Real.sq_sqrt hp0.le]

theorem plus_sum_lower {N C : ℝ} (hM : MertensBound C)
    (hL : 2 ≤ resonatorL N) (hm : 2 ≤ ell N) :
    (resonatorL N / (2 * ell N)) * (1 - (2 + C / 2) / ell N) ≤
      ∑ p ∈ resonatorPrimes N, plus N p := by
  rw [Numerator2EulerBounds.supported_sum N (plus N)
    (fun p hp hna => by simp [plus, coefficient_zero_of_not_active hp hna])]
  have hs : (∑ p ∈ activePrimes N, plus N p) =
      resonatorL N * ∑ p ∈ activePrimes N, reciprocalLog p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => plus_closed hp)
  rw [hs]
  have hh := mul_le_mul_of_nonneg_left (reciprocal_lower hM hL hm)
    (show 0 ≤ resonatorL N by linarith)
  convert hh using 1 <;> field_simp <;> ring

theorem coefficient_small {N : ℝ} (hL : 0 < resonatorL N) (hm : 2 ≤ ell N)
    {p : ℕ} (hp : p ∈ activePrimes N) : primeCoeff N p ≤ 1 / (2 * ell N) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  have hroot : resonatorL N ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt hL.le hp0.le).mpr (Finset.mem_filter.mp hp).2
  have hlog : 2 * ell N ≤ Real.log (p : ℝ) := by
    have hh := Real.log_le_log (pow_pos hL 2) (Finset.mem_filter.mp hp).2
    simpa only [Real.log_pow, Nat.cast_ofNat, ell] using hh
  have hlp : 0 < Real.log (p : ℝ) := by linarith
  rw [coefficient_on_active hp]
  calc
    _ = (resonatorL N / Real.sqrt (p : ℝ)) / Real.log (p : ℝ) := by ring
    _ ≤ 1 / Real.log (p : ℝ) := div_le_div_of_nonneg_right
      ((div_le_one (Real.sqrt_pos.mpr hp0)).mpr hroot) hlp.le
    _ ≤ _ := (div_le_div_iff₀ hlp (by linarith)).mpr (by linarith)

theorem logarithmic_lower {N : ℝ} (hL : 0 < resonatorL N) (hm : 2 ≤ ell N) :
    (1 - 1 / ell N) * (∑ p ∈ resonatorPrimes N, plus N p) ≤
      Real.log (gainProduct N / eulerMass N) := by
  have hsmall (p : ℕ) (hp : p ∈ resonatorPrimes N) :
      (primeCoeff N p) ^ 2 ≤ 1 / (2 * ell N) ∧ plus N p ≤ 1 / (2 * ell N) := by
    by_cases hpa : p ∈ activePrimes N
    · have hc := coefficient_small hL hm hpa
      have hc2 := Numerator2PrimeMass.coefficient_le_half hL hm hpa
      have hc0 := primeCoeff_nonneg N p
      have hs : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
        (Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)).mpr
          (by exact_mod_cast (prime_of_mem hpa).one_lt.le)
      constructor
      · nlinarith
      · exact ((div_le_self hc0 hs)).trans hc
    · have hz := coefficient_zero_of_not_active hp hpa
      have hn : 0 ≤ 1 / (2 * ell N) := by positivity
      constructor
      · simpa only [hz, zero_pow (by decide : 2 ≠ 0)] using hn
      · simpa only [plus, hz, zero_div] using hn
  have hh := HardySupport.log_gain_product_lower_of_small (resonatorPrimes N)
    (fun p => (primeCoeff N p) ^ 2) (plus N)
    (fun p hp => sq_nonneg _) (fun p hp => plus_nonneg N p)
    (fun p hp => (hsmall p hp).1) (fun p hp => (hsmall p hp).2)
  change (1 - 2 * (1 / (2 * ell N))) * (∑ p ∈ resonatorPrimes N, plus N p) ≤
    Real.log (gainProduct N / eulerMass N) at hh
  have he : 1 - 2 * (1 / (2 * ell N)) = 1 - 1 / ell N := by ring
  rwa [he] at hh

end HardyNearZeros.EulerGainPrimeLower
end
end

/-! ## HardyNearZeros.EulerGainAsymptotic -/
section


/-! The sharp N-aspect gain, including the factor lost in truncation. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace HardyNearZeros.EulerGainAsymptotic
open Numerator2PrimeParameters Numerator2MertensSums

def rate (N : ℝ) : ℝ := Real.sqrt (Real.log N / Real.log (Real.log N))

theorem rate_identity {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    rate N * Real.log (Real.log N) = resonatorL N := by
  obtain ⟨ht, hw, hL, hs, he⟩ := relations hN
  have hr : (rate N) ^ 2 = Real.log N / Real.log (Real.log N) :=
    Real.sq_sqrt (by positivity)
  have hmul := (eq_div_iff (by linarith : Real.log (Real.log N) ≠ 0)).mp hr
  have hsq := congrArg (fun x : ℝ => x * Real.log (Real.log N)) hmul
  have hr0 : 0 ≤ rate N := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (rate N * Real.log (Real.log N) - resonatorL N)]

theorem rate_tendsto : Tendsto rate atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let B : ℝ := max 1 b
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (show 0 < 1 / B ^ 2 by positivity)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)), hsmall] with N hN hh
  obtain ⟨ht, hw, hL, hs, he⟩ := relations hN
  change ‖Real.log (Real.log N)‖ ≤ (1 / B ^ 2) * ‖Real.log N‖ at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log (Real.log N)),
    abs_of_nonneg ht.le] at hh
  have hsq : B ^ 2 ≤ Real.log N / Real.log (Real.log N) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have hh' := (le_div_iff₀ (pow_pos hB 2)).mp (show
      Real.log (Real.log N) ≤ Real.log N / B ^ 2 by simpa only [one_div_mul_eq_div] using hh)
    nlinarith
  exact (le_max_right 1 b).trans ((Real.le_sqrt hB.le (by positivity)).mpr hsq)

theorem eventually_log_lower {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ N : ℝ in atTop,
      (1 - δ) * rate N + Real.log 2 ≤ Real.log (gainProduct N / eulerMass N) := by
  obtain ⟨C, hC, hM⟩ := exists_bound
  let ρ : ℝ := δ / 4
  let K : ℝ := 2 + C / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 / 4 := by dsimp [ρ]; linarith
  have hK : 0 < K := by dsimp [K]; linarith
  have hww := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto hww).def hρ
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
    ell_tendsto.eventually_ge_atTop (max 2 (max (1 / ρ) (K / ρ))),
    rate_tendsto.eventually_ge_atTop (Real.log 2 / ρ), hsmall] with N hN hm hr hh
  obtain ⟨ht, hw, hL, hs, he⟩ := relations hN
  have hm2 : 2 ≤ ell N := (le_max_left _ _).trans hm
  have hmρ : 1 / ρ ≤ ell N := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmK : K / ρ ≤ ell N := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm0 : 0 < ell N := by linarith
  have hL2 : 2 ≤ resonatorL N := by
    have hh := Real.add_one_le_exp (ell N)
    rw [← L_eq_exp hL] at hh
    linarith
  have hi : 1 / ell N ≤ ρ := (div_le_iff₀ hm0).mpr
    (by have := (div_le_iff₀ hρ).mp hmρ; nlinarith)
  have hk : K / ell N ≤ ρ := (div_le_iff₀ hm0).mpr
    (by have := (div_le_iff₀ hρ).mp hmK; nlinarith)
  change ‖Real.log (Real.log (Real.log N))‖ ≤ ρ * ‖Real.log (Real.log N)‖ at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hw), abs_of_nonneg (by linarith)] at hh
  have hwupper : Real.log (Real.log N) ≤ 2 * ell N := by linarith [Real.log_nonneg hw]
  have hwr : (1 - ρ) * (2 * ell N) ≤ Real.log (Real.log N) := by
    have hb := mul_le_mul_of_nonneg_left hwupper hρ.le
    linarith only [he, hh, hb]
  have hr0 : 0 ≤ rate N := Real.sqrt_nonneg _
  have hscale : (1 - ρ) * rate N ≤ resonatorL N / (2 * ell N) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * ell N)).mpr
    have hh := mul_le_mul_of_nonneg_left hwr hr0
    rw [rate_identity hN] at hh
    nlinarith only [hh]
  have hsum := EulerGainPrimeLower.plus_sum_lower hM hL2 hm2
  change (resonatorL N / (2 * ell N)) * (1 - K / ell N) ≤ _ at hsum
  have hfactor : (1 - ρ) ^ 2 * rate N ≤ ∑ p ∈ resonatorPrimes N, Numerator2EulerFactors.plus N p := by
    have h1 := mul_le_mul_of_nonneg_right hscale (show 0 ≤ 1 - ρ by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 1 - ρ ≤ 1 - K / ell N by linarith)
      (show 0 ≤ resonatorL N / (2 * ell N) by positivity)
    nlinarith only [h1, h2, hsum]
  have hlog := EulerGainPrimeLower.logarithmic_lower hL hm2
  have h1 := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ 1 - ρ by linarith)
  have hsum0 : 0 ≤ ∑ p ∈ resonatorPrimes N, Numerator2EulerFactors.plus N p :=
    Finset.sum_nonneg (fun p hp => Numerator2PrimeWeights.plus_nonneg N p)
  have h2 := mul_le_mul_of_nonneg_right (show 1 - ρ ≤ 1 - 1 / ell N by linarith) hsum0
  have hcubic : (1 - 3 * ρ) * rate N ≤ (1 - ρ) * ((1 - ρ) ^ 2 * rate N) := by
    have hc : 0 ≤ ρ ^ 2 * (3 - ρ) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [mul_nonneg hc hr0]
  have hlog2 : Real.log 2 ≤ ρ * rate N := by
    have hh := (div_le_iff₀ hρ).mp hr
    nlinarith only [hh]
  have hlower := hcubic.trans (h1.trans (h2.trans hlog))
  dsimp only [ρ] at hlower hlog2
  linarith only [hlower, hlog2]

theorem eventually_gain {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ N : ℝ in atTop,
      eulerMass N * Real.exp ((1 - δ) * rate N) ≤ resonatorGain N := by
  filter_upwards [eventually_log_lower hδ hδ1, EulerGainFinite.eventually_half_product] with N hl hh
  have hprod : 0 < gainProduct N := (eulerMass_pos N).trans_le (EulerGainFinite.mass_le_product N)
  have hexp := (Real.le_log_iff_exp_le (div_pos hprod (eulerMass_pos N))).mp hl
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have hh' := (le_div_iff₀ (eulerMass_pos N)).mp hexp
  nlinarith

end HardyNearZeros.EulerGainAsymptotic
end
end
