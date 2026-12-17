import HardyNearZeros.ConditionalPaper
import HardyNearZeros.ResonatorExpansion
import HardyNearZeros.ZeroSubwindows
import HardyNearZeros.Numerator1Expansion

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.LandauPhases -/
section





/-! Normalize C06 to unit-modulus phases and apply it to the actual moving
cutoffs. Endpoint atoms are bounded by the already proved local multiplicity
estimate. No numerator proposition is assumed. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace HardyNearZeros.LandauPhases
open ResonatorExpansion ZeroSampleSums Numerator1Expansion

theorem interval_phase_landau (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B x : ℝ, 1 < A → A ≤ B → 1 < x →
      ‖(∑ z ∈ complexZeros A B, ((analyticOrderAt riemannZeta z).toNat : ℂ) * wave x z.im) +
        (((B - A) / (2 * Real.pi) * realVonMangoldt x / Real.sqrt x : ℝ) : ℂ)‖ ≤
          C * (PaperDeductions.landauError A x + PaperDeductions.landauError B x) / Real.sqrt x := by
  obtain ⟨C, hC, h⟩ := PaperDeductions.landau_interval
  refine ⟨C, hC, ?_⟩
  intro A B x hA hAB hx
  let Z := canonicalComplexZeroSample A B
  have hZ := canonicalComplexZeroSample_complete A B
  have hp : 0 < x := by linarith
  have hs : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have he : (∑ j, (x : ℂ) ^ Z.zero j) =
      (Real.sqrt x : ℂ) * ∑ j, wave x (Z.zero j).im := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hz := Numerator1ZeroSum.criticalPoint_eq_of_RH hRH
      (Z.re_pos j) (Z.re_lt_one j) (Z.isZero j)
    rw [← hz]
    simpa only [criticalPoint_im] using critical_power hp (Z.zero j).im
  have hw : (∑ j, wave x (Z.zero j).im) =
      ∑ z ∈ complexZeros A B, ((analyticOrderAt riemannZeta z).toNat : ℂ) * wave x z.im := by
    simpa only [nsmul_eq_mul] using complex_sum Z hZ (fun z => wave x z.im)
  have hid : (∑ z ∈ complexZeros A B,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) * wave x z.im) +
      (((B - A) / (2 * Real.pi) * realVonMangoldt x / Real.sqrt x : ℝ) : ℂ) =
      LandauFixedBottom.correctedSum Z x / (Real.sqrt x : ℂ) := by
    unfold LandauFixedBottom.correctedSum
    rw [he, hw]
    push_cast
    field_simp
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg x)]
  exact div_le_div_of_nonneg_right (h A B x hA hAB hx Z hZ) (Real.sqrt_nonneg x)

/-- One absolute constant bounds the atom at every height of a complete
sample, uniformly in the base of the phase; no RH or admission is needed. -/
theorem point_phase_bound : ∃ D : ℝ, 0 < D ∧ ∀ T A : ℝ, 4 ≤ T → A ≤ 2 * T →
    ∀ Z : ZeroSample T, Z.IsComplete → ∀ x : ℝ,
      ‖ZeroSubwindows.pointSum Z A (wave x)‖ ≤ D * Real.log (2 * T) := by
  obtain ⟨D, hD, h⟩ := ZetaLocalZeroCount.exists_individual_multiplicity_bound
  refine ⟨D, hD, ?_⟩
  intro T A hT hA Z hZ x
  have hlog : 0 ≤ D * Real.log (2 * T) := by
    apply mul_nonneg hD.le
    exact Real.log_nonneg (by linarith)
  by_cases hTA : T < A
  · rw [ZeroSubwindows.point_sum_eq Z hZ hTA hA, norm_mul, wave_norm, mul_one,
      Complex.norm_natCast]
    by_cases hz : riemannZeta (criticalPoint A) = 0
    · have hh := h (criticalPoint A) hz (by simp only [criticalPoint_im]; rw [abs_of_pos (by linarith)]; linarith)
      simp only [criticalPoint_im, abs_of_pos (by linarith : 0 < A)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hA) hD.le)
    · rw [zeta_analyticOrderAt_toNat_zero hz, Nat.cast_zero]
      exact hlog
  · rw [ZeroSubwindows.point_sum_zero Z (Or.inl (le_of_not_gt hTA))]
    simpa using hlog

/-- C06 applied to an actual cutoff k <= (gamma/(2*pi))^c. The explicit
D*log(2T) is the cost of retaining the included lower endpoint. -/
theorem cutoff_phase_landau (hRH : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T c x : ℝ, 4 ≤ T → 0 < c → 1 < x →
      ∀ k ∈ positiveIntegersUpTo (upperCutoff T c),
        ∀ Z : ZeroSample T, Z.IsComplete →
          let A := max T (cutoffHeight c k)
          ‖cutoffSum Z c k x +
            (((2 * T - A) / (2 * Real.pi) * realVonMangoldt x / Real.sqrt x : ℝ) : ℂ)‖ ≤
              C * (PaperDeductions.landauError A x + PaperDeductions.landauError (2 * T) x) /
                Real.sqrt x + D * Real.log (2 * T) := by
  obtain ⟨C, hC, h⟩ := interval_phase_landau hRH
  obtain ⟨D, hD, hd⟩ := point_phase_bound
  refine ⟨C, D, hC, hD, ?_⟩
  intro T c x hT hc hx k hk Z hZ
  dsimp only
  have hcut : cutoffHeight c k ≤ 2 * T := by
    apply (cutoff_iff_height (by linarith : 0 ≤ 2 * T) hc k).mp
    have he : 2 * T / (2 * Real.pi) = T / Real.pi := by field_simp
    rw [he]
    exact (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) c)).mp (Finset.mem_Icc.mp hk).2
  have hA : max T (cutoffHeight c k) ≤ 2 * T := max_le (by linarith) hcut
  have hs := ZeroSubwindows.interval_sum_eq hRH Z hZ
    (le_max_left T (cutoffHeight c k)) le_rfl (wave x)
  have hi := h (max T (cutoffHeight c k)) (2 * T) x
    (by have := le_max_left T (cutoffHeight c k); linarith) hA hx
  rw [← hs] at hi
  rw [cutoffSum_endpoint_split (by linarith) hc]
  have hr := hd T (cutoffHeight c k) hT hcut Z hZ x
  calc
    _ = ‖(ZeroSubwindows.intervalSum Z (max T (cutoffHeight c k)) (2 * T) (wave x) +
        (((2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) * realVonMangoldt x /
          Real.sqrt x : ℝ) : ℂ)) + ZeroSubwindows.pointSum Z (cutoffHeight c k) (wave x)‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hi hr)

end HardyNearZeros.LandauPhases
end
end

/-! ## HardyNearZeros.LandauConjugate -/
section


/-! Both signs of the frequency in Proposition 1, using the same constants
from C06. Conjugation changes the phase and leaves the real main term fixed. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace HardyNearZeros.LandauConjugate
open ResonatorExpansion Numerator1Expansion

def base (x : ℝ) : ℝ := if x < 1 then x⁻¹ else x

theorem wave_inv (x t : ℝ) : wave x⁻¹ t = conj (wave x t) := by
  rw [wave_conj]
  unfold wave
  rw [Real.log_inv]
  congr 1
  push_cast
  ring

theorem cutoffSum_inv {T : ℝ} (Z : ZeroSample T) (c : ℝ) (k : ℕ) (x : ℝ) :
    cutoffSum Z c k x⁻¹ = conj (cutoffSum Z c k x) := by
  classical
  unfold cutoffSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hc : (k : ℝ) ≤ (Z.ordinate j / (2 * Real.pi)) ^ c <;>
    simp [hc, wave_inv]

theorem cutoff_general_landau (hRH : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T c x : ℝ, 4 ≤ T → 0 < c → 0 < x → x ≠ 1 →
      ∀ k ∈ positiveIntegersUpTo (upperCutoff T c),
        ∀ Z : ZeroSample T, Z.IsComplete →
          let A := max T (cutoffHeight c k)
          ‖cutoffSum Z c k x +
            (((2 * T - A) / (2 * Real.pi) * realVonMangoldt (base x) / Real.sqrt (base x) : ℝ) : ℂ)‖ ≤
              C * (PaperDeductions.landauError A (base x) +
                PaperDeductions.landauError (2 * T) (base x)) / Real.sqrt (base x) +
                  D * Real.log (2 * T) := by
  obtain ⟨C, D, hC, hD, h⟩ := LandauPhases.cutoff_phase_landau hRH
  refine ⟨C, D, hC, hD, ?_⟩
  intro T c x hT hc hx hne k hk Z hZ
  dsimp only
  by_cases hx1 : x < 1
  · have hb : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hx1
    have hh := h T c x⁻¹ hT hc hb k hk Z hZ
    dsimp only at hh
    simp only [base, if_pos hx1]
    have he : cutoffSum Z c k x +
        (((2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) * realVonMangoldt x⁻¹ /
          Real.sqrt x⁻¹ : ℝ) : ℂ) =
        conj (cutoffSum Z c k x⁻¹ +
          (((2 * T - max T (cutoffHeight c k)) / (2 * Real.pi) * realVonMangoldt x⁻¹ /
            Real.sqrt x⁻¹ : ℝ) : ℂ)) := by
      rw [map_add, Complex.conj_ofReal, ← cutoffSum_inv, inv_inv]
    rw [he, Complex.norm_conj]
    exact hh
  · have hb : 1 < x := lt_of_le_of_ne (le_of_not_gt hx1) (Ne.symm hne)
    simpa only [base, if_neg hx1] using h T c x hT hc hb k hk Z hZ

end HardyNearZeros.LandauConjugate
end
end
