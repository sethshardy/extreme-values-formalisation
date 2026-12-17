import HardyNearZeros.Numerator2RankinExponent
import HardyNearZeros.Numerator2LocalCurvature
import HardyNearZeros.PntZetaContinuation

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2RelativeError -/
section




/-! Normalise all three actual errors by T*P(N). The remaining prime-sum
asymptotics are exposed in a concrete expression, never supplied as a premise. -/
noncomputable section
namespace HardyNearZeros.Numerator2RelativeError

def value (E1 E2 T N c σ : ℝ) : ℝ :=
  ((E1 * N * (T ^ (1 - c) * Real.log T + Real.sqrt T * (Real.log T) ^ 3) +
    E2 * T ^ (1 - c / 2) * N ^ 2 * (Real.log T) ^ 2) / T) *
      Real.exp (Numerator2CoefficientProduct.exponent N) +
    8 * Real.log T * Real.exp (Numerator2RankinExponent.exponent N σ)

theorem combined_error_le {E1 E2 T N c σ : ℝ} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hT : 4 ≤ T) (hN : 0 < N) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hσ : 0 ≤ σ) :
    E1 * Numerator2FirstErrorBound.scale T N c + E2 * Numerator2SecondErrorArithmetic.scale T N c +
      Numerator2CompletionError.rawBudget T N c σ ≤ T * eulerMass N * value E1 E2 T N c σ := by
  let A := E1 * N * (T ^ (1 - c) * Real.log T + Real.sqrt T * (Real.log T) ^ 3) +
    E2 * T ^ (1 - c / 2) * N ^ 2 * (Real.log T) ^ 2
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQ := (div_le_iff₀ (eulerMass_pos N)).mp (Numerator2CoefficientProduct.coefficientSum_ratio_le_exp N)
  have hfirst : E1 * Numerator2FirstErrorBound.scale T N c + E2 * Numerator2SecondErrorArithmetic.scale T N c =
      A * (coefficientSum N) ^ 2 := by
    dsimp [A, Numerator2FirstErrorBound.scale, Numerator2SecondErrorArithmetic.scale]
    ring
  rw [hfirst]
  calc
    _ ≤ A * (Real.exp (Numerator2CoefficientProduct.exponent N) * eulerMass N) +
        8 * T * Real.log T * eulerMass N * Real.exp (Numerator2RankinExponent.exponent N σ) :=
      add_le_add (mul_le_mul_of_nonneg_left hQ hA) (Numerator2RankinExponent.rawBudget_le_exp hT hN hc hc1 hσ)
    _ = _ := by
      dsimp [value, A]
      field_simp [hT0.ne']
      <;> ring

theorem uniform_candidate_estimates (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E1 E2 : ℝ, 0 < E1 ∧ 0 < E2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N : ℝ, T0 ≤ T → T ^ ε ≤ N → N ≤ T ^ (c / 4) → N ≤ T ^ (1 - c - ε) →
      ∀ Z : ZeroSample T, Z.IsComplete →
      (∀ δ : ℝ, |δ| ≤ 1 / Real.log T → ∀ σ : ℝ, 0 ≤ σ →
        ‖secondNumerator chiStandard Z N c δ - (Numerator2Candidate.model N T c).value δ‖ ≤
          T * eulerMass N * value E1 E2 T N c σ) ∧
      a * T * (Real.log T) ^ 2 * resonatorGain N ≤ ((Numerator2Candidate.model N T c).first 0).im ∧
      (∀ ξ : ℝ, |ξ| ≤ 1 / Real.log T →
        ‖(Numerator2Candidate.model N T c).second ξ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N) := by
  obtain ⟨E1, E2, hE1, hE2, hb⟩ := Numerator2CandidateApproximation.uniform_candidate_estimates hZ2 hGRH
  refine ⟨E1, E2, hE1, hE2, ?_⟩
  intro c hc hc1 ε hε
  obtain ⟨a, ha, B, hB, T0, hT0, hbT⟩ := hb c hc hc1 ε hε
  refine ⟨a, ha, B, hB, T0, hT0, ?_⟩
  intro T N hT hN hNc hNr Z hZ
  have hT4 := hT0.trans hT
  have hN1 : 1 ≤ N := (Real.one_le_rpow (by linarith : 1 ≤ T) hε.le).trans hN
  obtain ⟨happ, hslope, hcurv⟩ := hbT T N hT hN hNc hNr Z hZ
  refine ⟨?_, hslope, hcurv⟩
  intro δ hδ σ hσ
  exact (happ δ hδ σ hσ).trans (combined_error_le hE1.le hE2.le hT4 (by linarith) hc.le hc1.le hσ)

end HardyNearZeros.Numerator2RelativeError
end
end

/-! ## HardyNearZeros.Numerator2ErrorHeight -/
section


/-! Eliminate c and T from the normalised error by the paper's actual
parameter ranges. Only the two concrete prime-sum exponents remain. -/
noncomputable section
namespace HardyNearZeros.Numerator2ErrorHeight

def value (E1 E2 ε N σ : ℝ) : ℝ :=
  (E1 * ((1 / N ^ 3) * (Real.log N / ε) + (1 / N) * (Real.log N / ε) ^ 3) +
    E2 * (Real.log N / ε) ^ 2) * Real.exp (Numerator2CoefficientProduct.exponent N) +
    8 * (Real.log N / ε) * Real.exp (Numerator2RankinExponent.exponent N σ)

theorem log_le {T N ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hN : T ^ ε ≤ N) :
    Real.log T ≤ Real.log N / ε := by
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hT ε) hN
  rw [Real.log_rpow hT] at hh
  exact (le_div_iff₀ hε).mpr (by nlinarith)

theorem fourth_power_le {T N c : ℝ} (hT : 0 < T) (hN : 0 ≤ N) (hNc : N ≤ T ^ (c / 4)) :
    N ^ 4 ≤ T ^ c := by
  calc
    _ ≤ (T ^ (c / 4)) ^ (4 : ℕ) := pow_le_pow_left₀ hN hNc 4
    _ = T ^ c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      congr 1
      ring

theorem first_power_factor_le {T N c : ℝ} (hT : 0 < T) (hN : 0 < N) (hNc : N ≤ T ^ (c / 4)) :
    N * T ^ (1 - c) / T ≤ 1 / N ^ 3 := by
  have hh := mul_le_mul_of_nonneg_right (fourth_power_le hT hN.le hNc) (Real.rpow_nonneg hT.le (1 - c))
  have he : T ^ c * T ^ (1 - c) = T := by
    rw [← Real.rpow_add hT, show c + (1 - c) = 1 by ring, Real.rpow_one]
  rw [he] at hh
  apply (div_le_div_iff₀ hT (pow_pos hN 3)).mpr
  nlinarith [hh]

theorem sqrt_factor_le {T N c : ℝ} (hT : 1 ≤ T) (hN : 0 < N)
    (hc : c ≤ 1) (hNc : N ≤ T ^ (c / 4)) : N * Real.sqrt T / T ≤ 1 / N := by
  have hT0 : 0 < T := by linarith
  have hN4 : N ^ 4 ≤ T := (fourth_power_le hT0 hN.le hNc).trans (Real.rpow_le_self_of_one_le hT hc)
  have hNsq : N ^ 2 ≤ Real.sqrt T := (Real.le_sqrt (sq_nonneg N) hT0.le).mpr (by nlinarith [hN4])
  have hh := mul_le_mul_of_nonneg_right hNsq (Real.sqrt_nonneg T)
  rw [← pow_two, Real.sq_sqrt hT0.le] at hh
  apply (div_le_div_iff₀ hT0 hN).mpr
  nlinarith [hh]

theorem second_power_factor_le {T N c : ℝ} (hT : 0 < T) (hN : 0 ≤ N)
    (hNc : N ≤ T ^ (c / 4)) : T ^ (1 - c / 2) * N ^ 2 / T ≤ 1 := by
  have hNsq : N ^ 2 ≤ T ^ (c / 2) := by
    calc
      _ ≤ (T ^ (c / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ hN hNc 2
      _ = T ^ (c / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
        congr 1
        ring
  have hh := mul_le_mul_of_nonneg_left hNsq (Real.rpow_nonneg hT.le (1 - c / 2))
  have he : T ^ (1 - c / 2) * T ^ (c / 2) = T := by
    rw [← Real.rpow_add hT, show 1 - c / 2 + c / 2 = 1 by ring, Real.rpow_one]
  rw [he] at hh
  exact (div_le_one hT).mpr hh

theorem relativeError_le {E1 E2 T N c ε σ : ℝ} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hT : 1 ≤ T) (hε : 0 < ε) (hN : T ^ ε ≤ N) (hc : c ≤ 1) (hNc : N ≤ T ^ (c / 4)) :
    Numerator2RelativeError.value E1 E2 T N c σ ≤ value E1 E2 ε N σ := by
  have hT0 : 0 < T := by linarith
  have hN0 : 0 < N := (Real.rpow_pos_of_pos hT0 ε).trans_le hN
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hl := log_le hT0 hε hN
  have hL : 0 ≤ Real.log N / ε := hlogT.trans hl
  have h1 := mul_le_mul (first_power_factor_le hT0 hN0 hNc) hl hlogT (by positivity : 0 ≤ 1 / N ^ 3)
  have h2 := mul_le_mul (sqrt_factor_le hT hN0 hc hNc) (pow_le_pow_left₀ hlogT hl 3)
    (by positivity : 0 ≤ (Real.log T) ^ 3) (by positivity : 0 ≤ 1 / N)
  have h3 := mul_le_mul (second_power_factor_le hT0 hN0.le hNc) (pow_le_pow_left₀ hlogT hl 2)
    (by positivity : 0 ≤ (Real.log T) ^ 2) (by norm_num : (0 : ℝ) ≤ 1)
  have hA := add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hE1)
    (mul_le_mul_of_nonneg_left h3 hE2)
  have he :
      (E1 * N * (T ^ (1 - c) * Real.log T + Real.sqrt T * (Real.log T) ^ 3) +
        E2 * T ^ (1 - c / 2) * N ^ 2 * (Real.log T) ^ 2) / T =
      E1 * ((N * T ^ (1 - c) / T) * Real.log T +
        (N * Real.sqrt T / T) * (Real.log T) ^ 3) +
      E2 * ((T ^ (1 - c / 2) * N ^ 2 / T) * (Real.log T) ^ 2) := by ring
  unfold Numerator2RelativeError.value value
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hA) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 8)) (Real.exp_pos _).le)

theorem uniform_candidate_estimates (hZ2 : TwistedZerosObligation chiStandard)
    (hGRH : GRH) : ∃ E1 E2 : ℝ, 0 < E1 ∧ 0 < E2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
      ∀ T N : ℝ, T0 ≤ T → T ^ ε ≤ N → N ≤ T ^ (c / 4) → N ≤ T ^ (1 - c - ε) →
      ∀ Z : ZeroSample T, Z.IsComplete →
      (∀ δ : ℝ, |δ| ≤ 1 / Real.log T → ∀ σ : ℝ, 0 ≤ σ →
        ‖secondNumerator chiStandard Z N c δ - (Numerator2Candidate.model N T c).value δ‖ ≤
          T * eulerMass N * value E1 E2 ε N σ) ∧
      a * T * (Real.log T) ^ 2 * resonatorGain N ≤ ((Numerator2Candidate.model N T c).first 0).im ∧
      (∀ ξ : ℝ, |ξ| ≤ 1 / Real.log T →
        ‖(Numerator2Candidate.model N T c).second ξ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N) := by
  obtain ⟨E1, E2, hE1, hE2, hb⟩ := Numerator2RelativeError.uniform_candidate_estimates hZ2 hGRH
  refine ⟨E1, E2, hE1, hE2, ?_⟩
  intro c hc hc1 ε hε
  obtain ⟨a, ha, B, hB, T0, hT0, hbT⟩ := hb c hc hc1 ε hε
  refine ⟨a, ha, B, hB, T0, hT0, ?_⟩
  intro T N hT hN hNc hNr Z hZ
  have hT1 : 1 ≤ T := by linarith [hT0.trans hT]
  obtain ⟨happ, hslope, hcurv⟩ := hbT T N hT hN hNc hNr Z hZ
  refine ⟨?_, hslope, hcurv⟩
  intro δ hδ σ hσ
  exact (happ δ hδ σ hσ).trans (mul_le_mul_of_nonneg_left
    (relativeError_le hE1.le hE2.le hT1 hε hN hc1.le hNc)
    (mul_nonneg (by linarith) (eulerMass_pos N).le))

end HardyNearZeros.Numerator2ErrorHeight
end
end

/-! ## HardyNearZeros.Numerator2PrimeParameters -/
section


/-! Elementary large-parameter identities for the actual resonator. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.Numerator2PrimeParameters

def ell (N : ℝ) := Real.log (resonatorL N)
def sigma (N : ℝ) := 1 / (ell N) ^ 3

theorem relations {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    0 < Real.log N ∧ 1 ≤ Real.log (Real.log N) ∧ 0 < resonatorL N ∧
    (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) ∧
    2 * ell N = Real.log (Real.log N) + Real.log (Real.log (Real.log N)) := by
  obtain ⟨hx, hw⟩ := Numerator2HeightBounds.log_bounds hN
  have hL := (Numerator2HeightBounds.resonatorL_bounds hN).1
  have hs : (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) := Real.sq_sqrt (by positivity)
  refine ⟨by linarith, hw, by linarith, hs, ?_⟩
  have hh := congrArg Real.log hs
  rw [Real.log_pow, Real.log_mul (by linarith : Real.log N ≠ 0)
    (by linarith : Real.log (Real.log N) ≠ 0)] at hh
  simpa only [ell, Nat.cast_ofNat] using hh

theorem ell_tendsto : Tendsto ell atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2 * b)] with N hN hw
  obtain ⟨hx, hw1, hL, hs, he⟩ := relations hN
  change 2 * b ≤ Real.log (Real.log N) at hw
  have hlog := Real.log_nonneg hw1
  linarith

theorem L_eq_exp {N : ℝ} (hL : 0 < resonatorL N) : resonatorL N = Real.exp (ell N) :=
  (Real.exp_log hL).symm

theorem eventually_large (C : ℝ) : ∀ᶠ N : ℝ in atTop,
    Real.exp (Real.exp 1) ≤ N ∧ 10 ≤ ell N ∧ 2 * C ≤ ell N ∧
    4 * (C + 4) + 3 ≤ Real.log (Real.log (Real.log N)) ∧
    1000000 * (ell N) ^ 10 ≤ resonatorL N := by
  have hratio := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 10 (by norm_num)).comp Real.tendsto_exp_atTop
  have hrat : Tendsto (fun x : ℝ => x ^ 10 / Real.exp x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, Function.comp_def, Real.log_exp] using hratio
  have hsmall := (hrat.comp ell_tendsto).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000))
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)), ell_tendsto.eventually_ge_atTop 10,
    ell_tendsto.eventually_ge_atTop (2 * C),
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_ge_atTop (4 * (C + 4) + 3),
    hsmall] with N hN hm hC hw hratN
  refine ⟨hN, hm, hC, hw, ?_⟩
  rw [L_eq_exp (relations hN).2.2.1]
  have hh := (div_lt_iff₀ (Real.exp_pos (ell N))).mp hratN
  linarith

theorem sigma_nonneg (N : ℝ) (hm : 0 ≤ ell N) : 0 ≤ sigma N := by
  unfold sigma
  positivity

end HardyNearZeros.Numerator2PrimeParameters
end
end

/-! ## HardyNearZeros.Numerator2DecayAlgebra -/
section


/-! Elementary scalar inequalities turning the weighted-prime estimates
into the weaker logarithmic decay needed by Proposition 2. -/
noncomputable section
namespace HardyNearZeros.Numerator2DecayAlgebra

theorem power_room {m L K : ℝ} (hm : 10 ≤ m) (hL : 1000000 * m ^ 10 ≤ L)
    (hK : 0 ≤ K) (hK1 : K ≤ 1000000) {k : ℕ} (hk : k ≤ 10) : K * m ^ k ≤ L := by
  have hp := pow_le_pow_right₀ (by linarith : 1 ≤ m) hk
  exact (mul_le_mul hK1 hp (by positivity) (by norm_num)).trans hL

theorem decay {t w L m : ℝ} (ht : 0 < t) (hw : 1 ≤ w) (hm : 10 ≤ m)
    (hL : 1000000 * m ^ 10 ≤ L) (hs : L ^ 2 = t * w) (he : 2 * m = w + Real.log w) :
    24 * L * m ^ 2 - L ^ 2 / (64 * m ^ 2) ≤ -3 * w ∧
    -t / (2 * m ^ 4) + 48 * L * m ^ 2 ≤ -2 * w := by
  have hm0 : 0 < m := by linarith
  have hwle : w ≤ 2 * m := by linarith [Real.log_nonneg hw]
  have hL1 : 1 ≤ L := by simpa using power_room hm hL (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (k := 0) (by omega)
  have hL0 : 0 < L := by linarith
  have hL4 : 3072 * m ^ 4 ≤ L := power_room hm hL (by norm_num) (by norm_num) (by omega)
  have hL3 : 1000 * m ^ 3 ≤ L := power_room hm hL (by norm_num) (by norm_num) (by omega)
  have hL7 : 384 * m ^ 7 ≤ L := power_room hm hL (by norm_num) (by norm_num) (by omega)
  have hA1 : 24 * L * m ^ 2 ≤ L ^ 2 / (128 * m ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 128 * m ^ 2)).mpr
    have hh := mul_le_mul_of_nonneg_left hL4 hL0.le
    nlinarith [hh]
  have hW1 : 3 * w ≤ L ^ 2 / (128 * m ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 128 * m ^ 2)).mpr
    have hh := mul_le_mul_of_nonneg_right hwle (show 0 ≤ 384 * m ^ 2 by positivity)
    have hsq : L ≤ L ^ 2 := by nlinarith
    nlinarith [hh, hL3, hsq, pow_nonneg hm0.le 3]
  have htroom : 192 * L * m ^ 6 ≤ t := by
    apply (mul_le_mul_right (show 0 < 2 * m by positivity)).mp
    calc
      _ = L * (384 * m ^ 7) := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_left hL7 hL0.le
      _ = t * w := by nlinarith [hs]
      _ ≤ t * (2 * m) := mul_le_mul_of_nonneg_left hwle ht.le
  have hA2 : 48 * L * m ^ 2 ≤ t / (4 * m ^ 4) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * m ^ 4)).mpr
    convert htroom using 1 <;> ring
  have hW2 : 2 * w ≤ t / (4 * m ^ 4) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * m ^ 4)).mpr
    calc
      _ ≤ (2 * (2 * m)) * (4 * m ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwle (by norm_num)) (by positivity)
      _ = 16 * m ^ 5 := by ring
      _ ≤ 192 * m ^ 6 := by
        have hp := pow_le_pow_right₀ (by linarith : 1 ≤ m) (show 5 ≤ 6 by omega)
        nlinarith [hp, pow_nonneg hm0.le 5]
      _ ≤ 192 * L * m ^ 6 := by nlinarith [mul_le_mul_of_nonneg_right hL1 (show 0 ≤ 192 * m ^ 6 by positivity)]
      _ ≤ t := htroom
  have he1 : L ^ 2 / (64 * m ^ 2) = 2 * (L ^ 2 / (128 * m ^ 2)) := by ring
  have he2 : t / (2 * m ^ 4) = 2 * (t / (4 * m ^ 4)) := by ring
  constructor
  · linarith
  · rw [neg_div, he2]
    linarith

theorem log_power_exp_le_one {x a : ℝ} (hx : 0 < x) (k : ℕ)
    (ha : a ≤ -(k : ℝ) * Real.log x) : x ^ k * Real.exp a ≤ 1 := by
  have he : x ^ k * Real.exp a = Real.exp ((k : ℝ) * Real.log x + a) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hx]
  rw [he, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

end HardyNearZeros.Numerator2DecayAlgebra
end
end

/-! ## HardyNearZeros.Numerator2MertensSums -/
section



/-! Apply the classical interval estimate to the actual resonator support.
All hypotheses on intervals, weights and constants are explicit. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2MertensSums
open Numerator2PrimeParameters Numerator2PrimeWeights Numerator2EulerFactors

def interval (x y : ℝ) : Finset ℕ := (Finset.Icc ⌈x⌉₊ ⌊y⌋₊).filter Nat.Prime
def reciprocalLog (p : ℕ) : ℝ := 1 / ((p : ℝ) * Real.log (p : ℝ))
def MertensBound (C : ℝ) : Prop := ∀ x y : ℝ, 2 ≤ x → x ≤ y →
  |(∑ p ∈ interval x y, reciprocalLog p) - (1 / Real.log x - 1 / Real.log y)| ≤ C / (Real.log x) ^ 2

theorem exists_bound : ∃ C : ℝ, 1 ≤ C ∧ MertensBound C := ClassicalInputs.weighted_mertens

theorem mem_interval {x y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ interval x y ↔ p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [interval, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hy]
  tauto

theorem support_upper {N : ℝ} (hL : 0 < resonatorL N) (hm : 2 ≤ ell N) :
    (resonatorL N) ^ 2 ≤ primeCutoff N := by
  have hh : 2 * ell N ≤ (ell N) ^ 2 := by nlinarith
  have he : (resonatorL N) ^ 2 = Real.exp (2 * ell N) := by
    rw [L_eq_exp hL, ← Real.exp_nat_mul]
    rfl
  rw [he]
  exact Real.exp_le_exp.mpr hh

theorem interval_eq_active {N : ℝ} (hL : 0 < resonatorL N) :
    interval ((resonatorL N) ^ 2) (primeCutoff N) = activePrimes N := by
  ext p
  have hU : 0 ≤ primeCutoff N := (Real.exp_pos _).le
  rw [mem_interval hU]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hhi⟩, hp⟩, hlo⟩
  · intro hp
    exact ⟨prime_of_mem hp, (Finset.mem_filter.mp hp).2, upper_of_mem hp⟩

theorem tail_upper {N C : ℝ} (hM : MertensBound C) (hL : 2 ≤ resonatorL N) (hm : 2 ≤ ell N) :
    (∑ p ∈ activePrimes N, reciprocalLog p) ≤ 1 / (2 * ell N) + C / (4 * (ell N) ^ 2) := by
  have hL0 : 0 < resonatorL N := by linarith
  have hh := (abs_sub_le_iff.mp (hM ((resonatorL N) ^ 2) (primeCutoff N)
    (by nlinarith) (support_upper hL0 hm))).1
  rw [interval_eq_active hL0, Real.log_pow] at hh
  have hlogU : 0 ≤ Real.log (primeCutoff N) := by simp [primeCutoff]; positivity
  have h0 : 0 ≤ 1 / Real.log (primeCutoff N) := by positivity
  change _ - (1 / (2 * ell N) - 1 / Real.log (primeCutoff N)) ≤ C / (2 * ell N) ^ 2 at hh
  have he : C / (2 * ell N) ^ 2 = C / (4 * (ell N) ^ 2) := by ring
  rw [he] at hh
  linarith

theorem middle_lower {N C : ℝ} (hM : MertensBound C) (hC : 1 ≤ C)
    (hL : 2 ≤ resonatorL N) (hm : 4 ≤ ell N) (hmC : 2 * C ≤ ell N) :
    1 / (8 * ell N) ≤ ∑ p ∈ interval ((resonatorL N) ^ 2) ((resonatorL N) ^ 4), reciprocalLog p := by
  have hh := (abs_sub_le_iff.mp (hM ((resonatorL N) ^ 2) ((resonatorL N) ^ 4)
    (by nlinarith) (by nlinarith [sq_nonneg ((resonatorL N) ^ 2 - 1)]))).2
  rw [Real.log_pow, Real.log_pow] at hh
  change (1 / (2 * ell N) - 1 / (4 * ell N)) - _ ≤ C / (2 * ell N) ^ 2 at hh
  have hcoef : 1 / (8 * ell N) ≤ (1 / (2 * ell N) - 1 / (4 * ell N)) - C / (2 * ell N) ^ 2 := by
    field_simp
    <;> nlinarith
  linarith

theorem square_closed {N : ℝ} {p : ℕ} (hp : p ∈ activePrimes N) :
    (primeCoeff N p) ^ 2 = (resonatorL N) ^ 2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  rw [coefficient_on_active hp, div_pow, mul_pow, Real.sq_sqrt hp0.le]
  ring

theorem exp_sub_one_le_mul (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero u)] at hh
  nlinarith

theorem exp_inv_le {m : ℝ} (hm : 2 ≤ m) : Real.exp (1 / m) ≤ 1 + 2 / m := by
  have h0 : 0 ≤ 1 / m := by positivity
  have h1 : 1 / m ≤ 1 := (div_le_one (by linarith : 0 < m)).mpr (by linarith)
  have hh := (abs_le.mp (Real.abs_exp_sub_one_le (by rw [abs_of_nonneg h0]; exact h1))).2
  rw [abs_of_nonneg h0] at hh
  have he : 2 * (1 / m) = 2 / m := by ring
  rw [he] at hh
  linarith

theorem shift_upper {N : ℝ} (hL : 0 < resonatorL N) (hm : 2 ≤ ell N) :
    (∑ p ∈ activePrimes N, (primeCoeff N p) ^ 2 * ((p : ℝ) ^ sigma N - 1)) ≤
      sigma N * Real.exp (1 / ell N) * (resonatorL N) ^ 2 *
        ∑ p ∈ activePrimes N, reciprocalLog p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlog : Real.log (p : ℝ) ≤ (ell N) ^ 2 := by
    have hh := Real.log_le_log hp0 (upper_of_mem hp)
    simpa only [primeCutoff, Real.log_exp, ell] using hh
  have hs0 := sigma_nonneg N (by linarith : 0 ≤ ell N)
  have hu : Real.log (p : ℝ) * sigma N ≤ 1 / ell N := by
    have hh := mul_le_mul_of_nonneg_right hlog hs0
    have he : (ell N) ^ 2 * sigma N = 1 / ell N := by unfold sigma; field_simp
    rwa [he] at hh
  have hpow : (p : ℝ) ^ sigma N - 1 ≤
      (Real.log (p : ℝ) * sigma N) * Real.exp (1 / ell N) := by
    rw [Real.rpow_def_of_pos hp0]
    exact (exp_sub_one_le_mul _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (mul_nonneg hlogp.le hs0))
  have hh := mul_le_mul_of_nonneg_left hpow (sq_nonneg (primeCoeff N p))
  calc
    _ ≤ (primeCoeff N p) ^ 2 * ((Real.log (p : ℝ) * sigma N) * Real.exp (1 / ell N)) := hh
    _ = _ := by
      rw [square_closed hp]
      unfold reciprocalLog
      field_simp
      <;> ring

end HardyNearZeros.Numerator2MertensSums
end
end

/-! ## HardyNearZeros.Numerator2PrimeMass -/
section


/-! Lower bound for the actual logarithmic Euler mass, from the standard
prime interval estimate. No resonator mass estimate is postulated. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PrimeMass
open Numerator2PrimeParameters Numerator2PrimeWeights Numerator2MertensSums

theorem middle_subset {N : ℝ} (hL : 0 < resonatorL N) (hm : 4 ≤ ell N) :
    interval ((resonatorL N) ^ 2) ((resonatorL N) ^ 4) ⊆ activePrimes N := by
  have he : (resonatorL N) ^ 4 = Real.exp (4 * ell N) := by
    rw [L_eq_exp hL, ← Real.exp_nat_mul]
    rfl
  have hu : (resonatorL N) ^ 4 ≤ primeCutoff N := by
    rw [he]
    exact Real.exp_le_exp.mpr (by nlinarith : 4 * ell N ≤ (ell N) ^ 2)
  intro p hp
  obtain ⟨hpr, hlo, hhi⟩ := (mem_interval (by positivity)).mp hp
  rw [← interval_eq_active hL]
  exact (mem_interval (Real.exp_pos _).le).mpr ⟨hpr, hlo, hhi.trans hu⟩

theorem square_sum_lower {N C : ℝ} (hM : MertensBound C) (hC : 1 ≤ C)
    (hL : 2 ≤ resonatorL N) (hm : 4 ≤ ell N) (hmC : 2 * C ≤ ell N) :
    (resonatorL N) ^ 2 / (32 * (ell N) ^ 2) ≤ ∑ p ∈ resonatorPrimes N, (primeCoeff N p) ^ 2 := by
  have hsub := middle_subset (by linarith : 0 < resonatorL N) hm
  have hlocal (p : ℕ) (hp : p ∈ interval ((resonatorL N) ^ 2) ((resonatorL N) ^ 4)) :
      ((resonatorL N) ^ 2 / (4 * ell N)) * reciprocalLog p ≤ (primeCoeff N p) ^ 2 := by
    have hpa := hsub hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hpa).pos
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (prime_of_mem hpa).one_lt)
    have hlog : Real.log (p : ℝ) ≤ 4 * ell N := by
      have hh := Real.log_le_log hp0 ((mem_interval (by positivity)).mp hp).2.2
      simpa only [Real.log_pow, Nat.cast_ofNat, ell] using hh
    rw [square_closed hpa]
    calc
      _ = (resonatorL N) ^ 2 / (4 * ell N * (p : ℝ) * Real.log (p : ℝ)) := by unfold reciprocalLog; ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hp0.le hlp.le)])
  have hmiddle := middle_lower hM hC hL hm hmC
  have hsum := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum] at hsum
  have hlower := mul_le_mul_of_nonneg_left hmiddle (show 0 ≤ (resonatorL N) ^ 2 / (4 * ell N) by positivity)
  have he : ((resonatorL N) ^ 2 / (4 * ell N)) * (1 / (8 * ell N)) =
      (resonatorL N) ^ 2 / (32 * (ell N) ^ 2) := by ring
  rw [he] at hlower
  exact (hlower.trans hsum).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp => (Finset.mem_filter.mp (hsub hp)).1) (fun p hp hn => sq_nonneg _))

theorem coefficient_le_half {N : ℝ} (hL : 0 < resonatorL N) (hm : 2 ≤ ell N)
    {p : ℕ} (hp : p ∈ activePrimes N) : primeCoeff N p ≤ 1 / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  have hroot : resonatorL N ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt hL.le hp0.le).mpr (Finset.mem_filter.mp hp).2
  have hlog : 2 * ell N ≤ Real.log (p : ℝ) := by
    have hh := Real.log_le_log (pow_pos hL 2) (Finset.mem_filter.mp hp).2
    simpa only [Real.log_pow, Nat.cast_ofNat, ell] using hh
  have hlp : 0 < Real.log (p : ℝ) := by linarith
  rw [coefficient_on_active hp]
  have hh : resonatorL N / Real.sqrt (p : ℝ) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hp0)).mpr hroot
  calc
    _ = (resonatorL N / Real.sqrt (p : ℝ)) / Real.log (p : ℝ) := by ring
    _ ≤ 1 / Real.log (p : ℝ) := div_le_div_of_nonneg_right hh hlp.le
    _ ≤ 1 / 2 := (div_le_div_iff₀ hlp (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)

theorem half_square_le_log {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ Real.log (1 + x) := by
  have hp : 0 < 1 + x := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos hp
  have he : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [he] at hh
  have hl : x / 2 ≤ x / (1 + x) := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx]
  exact hl.trans hh

theorem log_mass_lower {N C : ℝ} (hM : MertensBound C) (hC : 1 ≤ C)
    (hL : 2 ≤ resonatorL N) (hm : 4 ≤ ell N) (hmC : 2 * C ≤ ell N) :
    (resonatorL N) ^ 2 / (64 * (ell N) ^ 2) ≤ Real.log (eulerMass N) := by
  have hsum : (∑ p ∈ resonatorPrimes N, (primeCoeff N p) ^ 2) / 2 ≤ Real.log (eulerMass N) := by
    unfold eulerMass
    rw [HardySupport.log_prod_pos _ _ (fun p hp => by positivity), Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hcoef : (primeCoeff N p) ^ 2 ≤ 1 := by
      by_cases hpa : p ∈ activePrimes N
      · have hh := coefficient_le_half (by linarith : 0 < resonatorL N) (by linarith : 2 ≤ ell N) hpa
        nlinarith [primeCoeff_nonneg N p]
      · rw [coefficient_zero_of_not_active hp hpa]
        norm_num
    exact half_square_le_log (sq_nonneg _) hcoef
  have hh := div_le_div_of_nonneg_right (square_sum_lower hM hC hL hm hmC) (by norm_num : (0 : ℝ) ≤ 2)
  have he : ((resonatorL N) ^ 2 / (32 * (ell N) ^ 2)) / 2 = (resonatorL N) ^ 2 / (64 * (ell N) ^ 2) := by ring
  rw [he] at hh
  exact hh.trans hsum

end HardyNearZeros.Numerator2PrimeMass
end
end

/-! ## HardyNearZeros.Numerator2PrimeUpper -/
section


/-! Upper estimates for the actual Rankin exponent. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PrimeUpper
open Numerator2PrimeParameters Numerator2MertensSums Numerator2PrimeWeights Numerator2EulerFactors

theorem plus_minus_sum_le (N : ℝ) :
    (∑ p ∈ resonatorPrimes N, (plus N p + minus N p)) ≤ 2 * envelope N := by
  rw [Numerator2EulerBounds.supported_sum N _ (fun p hp hn => by
    simp [plus, minus, coefficient_zero_of_not_active hp hn])]
  have hh : (∑ p ∈ activePrimes N, (plus N p + minus N p)) ≤ 2 * slopeBudget N := by
    unfold slopeBudget
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hl := log_prime_half (prime_of_mem hp)
    have h0 := add_nonneg (plus_nonneg N p) (minus_nonneg N (prime_of_mem hp))
    nlinarith [mul_le_mul_of_nonneg_right hl h0]
  exact hh.trans (mul_le_mul_of_nonneg_left (slopeBudget_le N) (by norm_num))

theorem twice_plus_sum_le (N : ℝ) :
    2 * (∑ p ∈ resonatorPrimes N, plus N p) ≤ 4 * envelope N := by
  have hh : (∑ p ∈ resonatorPrimes N, plus N p) ≤
      ∑ p ∈ resonatorPrimes N, (plus N p + minus N p) := by
    apply Finset.sum_le_sum
    intro p hp
    linarith [minus_nonneg N (Finset.mem_filter.mp hp).2]
  linarith [plus_minus_sum_le N]

theorem power_le_two {N : ℝ} (hm : 2 ≤ ell N) {p : ℕ} (hp : p ∈ activePrimes N) :
    (p : ℝ) ^ sigma N ≤ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  have hl : Real.log (p : ℝ) ≤ (ell N) ^ 2 := by
    have hh := Real.log_le_log hp0 (upper_of_mem hp)
    simpa only [primeCutoff, Real.log_exp, ell] using hh
  have hσ := sigma_nonneg N (by linarith : 0 ≤ ell N)
  have he : (ell N) ^ 2 * sigma N = 1 / ell N := by unfold sigma; field_simp
  have hu := mul_le_mul_of_nonneg_right hl hσ
  rw [he] at hu
  rw [Real.rpow_def_of_pos hp0]
  have hh := (Real.exp_le_exp.mpr hu).trans (exp_inv_le hm)
  have hinv : 2 / ell N ≤ 1 := (div_le_one (by linarith : 0 < ell N)).mpr hm
  linarith

theorem weighted_positive_le {N : ℝ} (hm : 2 ≤ ell N) :
    (∑ p ∈ resonatorPrimes N, (2 * plus N p + minus N p) * (p : ℝ) ^ sigma N) ≤ 8 * envelope N := by
  rw [Numerator2EulerBounds.supported_sum N _ (fun p hp hn => by
    simp [plus, minus, coefficient_zero_of_not_active hp hn])]
  have hh : (∑ p ∈ activePrimes N, (2 * plus N p + minus N p) * (p : ℝ) ^ sigma N) ≤
      4 * ∑ p ∈ activePrimes N, (plus N p + minus N p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hu := plus_nonneg N p
    have hv := minus_nonneg N (prime_of_mem hp)
    have hpw := mul_le_mul_of_nonneg_left (power_le_two hm hp) (show 0 ≤ 2 * plus N p + minus N p by positivity)
    nlinarith
  have he := Numerator2EulerBounds.supported_sum N (fun p => plus N p + minus N p)
    (fun p hp hn => by simp [plus, minus, coefficient_zero_of_not_active hp hn])
  rw [← he] at hh
  linarith [plus_minus_sum_le N]

theorem exp_tail_coefficient {C m : ℝ} (hC : 1 ≤ C) (hm : 2 ≤ m) :
    Real.exp (1 / m) * (1 / (2 * m) + C / (4 * m ^ 2)) ≤ 1 / (2 * m) + (C + 4) / m ^ 2 := by
  have htail : 0 ≤ 1 / (2 * m) + C / (4 * m ^ 2) := by positivity
  calc
    _ ≤ (1 + 2 / m) * (1 / (2 * m) + C / (4 * m ^ 2)) :=
      mul_le_mul_of_nonneg_right (exp_inv_le hm) htail
    _ ≤ _ := by
      field_simp
      <;> nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ m - 1 by linarith)]

theorem mean_coefficient {N C : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) (hC : 1 ≤ C)
    (hm : 2 ≤ ell N) (hw : 4 * (C + 4) + 3 ≤ Real.log (Real.log (Real.log N))) :
    (resonatorL N) ^ 2 * (1 / (2 * ell N) + (C + 4) / (ell N) ^ 2) ≤
      Real.log N * (1 - 1 / (2 * ell N)) := by
  obtain ⟨ht, hw1, hL, hs, he⟩ := relations hN
  have hwle : Real.log (Real.log N) ≤ 2 * ell N := by linarith [Real.log_nonneg hw1]
  have hscalar : Real.log (Real.log N) * (ell N + 2 * (C + 4)) ≤ 2 * (ell N) ^ 2 - ell N := by
    nlinarith [mul_le_mul_of_nonneg_left hwle (show 0 ≤ 2 * (C + 4) by linarith)]
  have hh := mul_le_mul_of_nonneg_left hscalar ht.le
  have heL : (resonatorL N) ^ 2 * (1 / (2 * ell N) + (C + 4) / (ell N) ^ 2) =
      ((resonatorL N) ^ 2 * (ell N + 2 * (C + 4))) / (2 * (ell N) ^ 2) := by field_simp
  have heR : Real.log N * (1 - 1 / (2 * ell N)) =
      (Real.log N * (2 * (ell N) ^ 2 - ell N)) / (2 * (ell N) ^ 2) := by field_simp
  rw [heL, heR]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [hs]

theorem shift_sum_le {N C : ℝ} (hM : MertensBound C) (hC : 1 ≤ C)
    (hN : Real.exp (Real.exp 1) ≤ N) (hL : 2 ≤ resonatorL N) (hm : 2 ≤ ell N)
    (hw : 4 * (C + 4) + 3 ≤ Real.log (Real.log (Real.log N))) :
    (∑ p ∈ resonatorPrimes N, (primeCoeff N p) ^ 2 * ((p : ℝ) ^ sigma N - 1)) ≤
      sigma N * Real.log N * (1 - 1 / (2 * ell N)) := by
  rw [Numerator2EulerBounds.supported_sum N _ (fun p hp hn => by
    simp [coefficient_zero_of_not_active hp hn])]
  have hs0 := sigma_nonneg N (by linarith : 0 ≤ ell N)
  have hL0 : 0 < resonatorL N := by linarith
  calc
    _ ≤ sigma N * Real.exp (1 / ell N) * (resonatorL N) ^ 2 *
        ∑ p ∈ activePrimes N, reciprocalLog p := shift_upper hL0 hm
    _ ≤ sigma N * Real.exp (1 / ell N) * (resonatorL N) ^ 2 *
        (1 / (2 * ell N) + C / (4 * (ell N) ^ 2)) :=
      mul_le_mul_of_nonneg_left (tail_upper hM hL hm) (by positivity)
    _ = sigma N * ((resonatorL N) ^ 2 * (Real.exp (1 / ell N) *
        (1 / (2 * ell N) + C / (4 * (ell N) ^ 2)))) := by ring
    _ ≤ sigma N * ((resonatorL N) ^ 2 * (1 / (2 * ell N) + (C + 4) / (ell N) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_tail_coefficient hC hm) (sq_nonneg _)) hs0
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (mean_coefficient hN hC hm hw) hs0
      convert hh using 1 <;> ring

end HardyNearZeros.Numerator2PrimeUpper
end
end

/-! ## HardyNearZeros.Numerator2PrimeDecay -/
section




/-! The two actual prime-sum decay estimates, deduced from C11. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace HardyNearZeros.Numerator2PrimeDecay
open Numerator2PrimeParameters Numerator2PrimeWeights Numerator2MertensSums
open Numerator2PrimeMass Numerator2PrimeUpper

theorem envelope_le {N : ℝ} (hm : 1 ≤ ell N) : envelope N ≤ 6 * resonatorL N * (ell N) ^ 2 := by
  have hL0 : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  have hs : 1 ≤ (ell N) ^ 2 := by nlinarith
  change 3 * resonatorL N * (1 + (ell N) ^ 2) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hs hL0]

theorem exponent_bounds {N C : ℝ} (hM : MertensBound C) (hC : 1 ≤ C)
    (hN : Real.exp (Real.exp 1) ≤ N) (hm : 10 ≤ ell N) (hmC : 2 * C ≤ ell N)
    (hw : 4 * (C + 4) + 3 ≤ Real.log (Real.log (Real.log N)))
    (hbig : 1000000 * (ell N) ^ 10 ≤ resonatorL N) :
    Numerator2CoefficientProduct.exponent N ≤ -3 * Real.log (Real.log N) ∧
    Numerator2RankinExponent.exponent N (sigma N) ≤ -2 * Real.log (Real.log N) := by
  obtain ⟨ht, hw1, hL0, hs, he⟩ := relations hN
  have hL2 : 2 ≤ resonatorL N := by
    have hh := Real.add_one_le_exp (ell N)
    rw [← L_eq_exp hL0] at hh
    linarith
  obtain ⟨hB, hA⟩ := Numerator2DecayAlgebra.decay ht hw1 hm hbig hs he
  have henv := envelope_le (by linarith : 1 ≤ ell N)
  constructor
  · have hmass := log_mass_lower hM hC hL2 (by linarith) hmC
    have hplus := twice_plus_sum_le N
    unfold Numerator2CoefficientProduct.exponent
    linarith
  · have hshift := shift_sum_le hM hC hN hL2 (by linarith) hw
    have hpositive := weighted_positive_le (by linarith : 2 ≤ ell N)
    have heq : -sigma N * Real.log N + sigma N * Real.log N * (1 - 1 / (2 * ell N)) =
        -Real.log N / (2 * (ell N) ^ 4) := by unfold sigma; field_simp <;> ring
    unfold Numerator2RankinExponent.exponent
    rw [Finset.sum_add_distrib]
    linarith

theorem eventually_decay : ∀ᶠ N : ℝ in atTop,
    Real.exp (Real.exp 1) ≤ N ∧ 0 ≤ sigma N ∧
    (Real.log N) ^ 3 * Real.exp (Numerator2CoefficientProduct.exponent N) ≤ 1 ∧
    (Real.log N) ^ 2 * Real.exp (Numerator2RankinExponent.exponent N (sigma N)) ≤ 1 := by
  obtain ⟨C, hC, hM⟩ := exists_bound
  filter_upwards [eventually_large C] with N h
  obtain ⟨hN, hm, hmC, hw, hbig⟩ := h
  obtain ⟨hB, hA⟩ := exponent_bounds hM hC hN hm hmC hw hbig
  have ht := (relations hN).1
  refine ⟨hN, sigma_nonneg N (by linarith), ?_, ?_⟩
  · exact Numerator2DecayAlgebra.log_power_exp_le_one ht 3 (by simpa using hB)
  · exact Numerator2DecayAlgebra.log_power_exp_le_one ht 2 (by simpa using hA)

end HardyNearZeros.Numerator2PrimeDecay
end
end

/-! ## HardyNearZeros.Numerator2FinalError -/
section


/-! Bounded relative error with the constant chosen before c. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.Numerator2FinalError
open Numerator2PrimeParameters

def constant (E1 E2 ε : ℝ) : ℝ := E1 * (1 / ε + 1 / ε ^ 3) + E2 / ε ^ 2 + 8 / ε

theorem constant_pos {E1 E2 ε : ℝ} (hE1 : 0 < E1) (hE2 : 0 < E2) (hε : 0 < ε) :
    0 < constant E1 E2 ε := by unfold constant; positivity

theorem eventually_bound {E1 E2 ε : ℝ} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, 0 ≤ sigma N ∧
      Numerator2ErrorHeight.value E1 E2 ε N (sigma N) ≤ constant E1 E2 ε := by
  filter_upwards [Numerator2PrimeDecay.eventually_decay] with N h
  obtain ⟨hN, hσ, hB, hA⟩ := h
  have hN1 : 1 ≤ N := by
    have hh := Real.add_one_le_exp (Real.exp 1)
    have he := Real.exp_pos (1 : ℝ)
    linarith
  have hN0 : 0 < N := by linarith
  have ht : 1 ≤ Real.log N := (Numerator2HeightBounds.log_bounds hN).1
  have ht0 : 0 ≤ Real.log N := by linarith
  have hB1 : Real.log N * Real.exp (Numerator2CoefficientProduct.exponent N) ≤ 1 := by
    have hp := pow_le_pow_right₀ ht (show 1 ≤ 3 by omega)
    exact (mul_le_mul_of_nonneg_right (by simpa using hp) (Real.exp_pos _).le).trans hB
  have hB2 : (Real.log N) ^ 2 * Real.exp (Numerator2CoefficientProduct.exponent N) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (show 2 ≤ 3 by omega)) (Real.exp_pos _).le).trans hB
  have hA1 : Real.log N * Real.exp (Numerator2RankinExponent.exponent N (sigma N)) ≤ 1 := by
    have hp := pow_le_pow_right₀ ht (show 1 ≤ 2 by omega)
    exact (mul_le_mul_of_nonneg_right (by simpa using hp) (Real.exp_pos _).le).trans hA
  have hq1 : (Real.log N * Real.exp (Numerator2CoefficientProduct.exponent N)) / N ^ 3 ≤ 1 :=
    (div_le_one (pow_pos hN0 3)).mpr (hB1.trans (one_le_pow₀ hN1))
  have hq3 : ((Real.log N) ^ 3 * Real.exp (Numerator2CoefficientProduct.exponent N)) / N ≤ 1 :=
    (div_le_one hN0).mpr (hB.trans hN1)
  have he : Numerator2ErrorHeight.value E1 E2 ε N (sigma N) =
      E1 * (((Real.log N * Real.exp (Numerator2CoefficientProduct.exponent N)) / N ^ 3) / ε +
        (((Real.log N) ^ 3 * Real.exp (Numerator2CoefficientProduct.exponent N)) / N) / ε ^ 3) +
      E2 * (((Real.log N) ^ 2 * Real.exp (Numerator2CoefficientProduct.exponent N)) / ε ^ 2) +
      8 * ((Real.log N * Real.exp (Numerator2RankinExponent.exponent N (sigma N))) / ε) := by
    unfold Numerator2ErrorHeight.value
    simp only [div_pow]
    ring
  refine ⟨hσ, ?_⟩
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right hq1 hε.le) (div_le_div_of_nonneg_right hq3 (pow_nonneg hε.le 3))) hE1
  have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB2 (pow_nonneg hε.le 2)) hE2
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA1 hε.le) (by norm_num : (0 : ℝ) ≤ 8)
  convert add_le_add (add_le_add h1 h2) h3 using 1 <;> dsimp only [constant] <;> ring

end HardyNearZeros.Numerator2FinalError
end
end
