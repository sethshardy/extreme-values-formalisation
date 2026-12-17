import HardyNearZeros.ClassicalInputs
import HardyNearZeros.LandauSampleRectangle

/-! Short paper consequences of C05 and the already proved local count.
No new classical input is admitted in this module. -/
noncomputable section
namespace HardyNearZeros.GoodHeightConsequences

theorem norm_pole_sum_le (S : Finset ℂ) (m : ℂ → ℕ) (s : ℂ) {r : ℝ}
    (hr : 0 < r) (hsep : ∀ z ∈ S, r ≤ ‖s - z‖) :
    ‖∑ z ∈ S, (m z : ℂ) / (s - z)‖ ≤ ((∑ z ∈ S, m z : ℕ) : ℝ) / r := by
  calc
    _ ≤ ∑ z ∈ S, ‖(m z : ℂ) / (s - z)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ S, (m z : ℝ) / r := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr (hsep z hz)
    _ = _ := by simp only [Nat.cast_sum, Finset.sum_div]

/-- D05: the uniform log-squared bound at every quantitatively separated
height. Its only admitted dependency is the classical local expansion C05. -/
theorem log_derivative_at_separated_height : ∀ d : ℝ, 0 < d →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t →
      (∀ z : ℂ, riemannZeta z = 0 → d / Real.log t ≤ |t - z.im|) →
      ∀ σ : ℝ, |σ| ≤ 2 →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (Real.log t) ^ 2 := by
  intro d hd
  obtain ⟨A, hA, hlocal⟩ := ClassicalInputs.zeta_log_derivative_local
  obtain ⟨B, hB, hcount⟩ := ClassicalInputs.local_zero_count
  refine ⟨A + B / d, by positivity, ?_⟩
  intro t ht hsep σ hσ
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have him : s.im = t := by simp [s]
  have hl := LandauEndpointCorrection.log_height_ge_one ht
  have hlpos : 0 < Real.log t := by linarith
  have hr : 0 < d / Real.log t := div_pos hd hlpos
  have hn : riemannZeta s ≠ 0 := by
    intro hz
    have hh := hsep s hz
    rw [him, sub_self, abs_zero] at hh
    linarith
  refine ⟨hn, ?_⟩
  let S := ZetaLocalZeroCount.zeros t
  let m : ℂ → ℕ := fun z => (analyticOrderAt riemannZeta z).toNat
  have hp := norm_pole_sum_le S m s hr (by
    intro z hz
    have hzero := ((ZetaLocalZeroCount.mem_zeros t z).1 hz).2.2.2
    exact (hsep z hzero).trans (by simpa only [Complex.sub_im, him] using Complex.abs_im_le_norm (s - z)))
  have hc := hcount t (by simpa [abs_of_nonneg (by linarith : 0 ≤ t)] using ht)
  rw [abs_of_nonneg (by linarith : 0 ≤ t)] at hc
  have hp' : ‖∑ z ∈ S, (m z : ℂ) / (s - z)‖ ≤ (B / d) * (Real.log t) ^ 2 := by
    calc
      _ ≤ ((∑ z ∈ S, m z : ℕ) : ℝ) / (d / Real.log t) := hp
      _ ≤ (B * Real.log t) / (d / Real.log t) := div_le_div_of_nonneg_right hc hr.le
      _ = _ := by field_simp <;> ring
  have he := hlocal σ t hσ ht hn
  have htri : ‖logDeriv riemannZeta s‖ ≤
      ‖logDeriv riemannZeta s - ∑ z ∈ S, (m z : ℂ) / (s - z)‖ +
        ‖∑ z ∈ S, (m z : ℂ) / (s - z)‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (logDeriv riemannZeta s - ∑ z ∈ S, (m z : ℂ) / (s - z))
      (∑ z ∈ S, (m z : ℂ) / (s - z))
  have hh := htri.trans (add_le_add he hp')
  have hlog := mul_nonneg (by linarith : 0 ≤ Real.log t) (by linarith : 0 ≤ Real.log t - 1)
  nlinarith [mul_nonneg hA.le hlog]

/-- One chosen height works for the whole bounded real strip, with both
the zero separation and the log-squared estimate measured at the original T. -/
theorem exists_bounded_separated_height : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 5 ≤ T → ∃ t ∈ Set.Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ z : ℂ, riemannZeta z = 0 → c / Real.log T ≤ |t - z.im|) ∧
      (∀ σ : ℝ, |σ| ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (Real.log T) ^ 2) := by
  obtain ⟨c, hc, hheight⟩ := ClassicalInputs.separated_height
  obtain ⟨C, hC, hbound⟩ := log_derivative_at_separated_height (c / 2) (by positivity)
  refine ⟨c, hc, 4 * C, by positivity, ?_⟩
  intro T hT
  obtain ⟨t, ht, hsep⟩ := hheight T (by linarith)
  have ht4 : 4 ≤ t := by linarith [ht.1]
  have hTpos : 0 < T := by linarith
  have htpos : 0 < t := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hTt : Real.log T ≤ 2 * Real.log t := by
    have hh := Real.log_le_log hTpos (by nlinarith [ht.1] : T ≤ t ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have htT : Real.log t ≤ 2 * Real.log T := by
    have hh := Real.log_le_log htpos (by nlinarith [ht.2] : t ≤ T ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hsep' : ∀ z : ℂ, riemannZeta z = 0 → (c / 2) / Real.log t ≤ |t - z.im| := by
    intro z hz
    have hh : (c / 2) / Real.log t ≤ c / Real.log T :=
      (div_le_div_iff₀ hlogt hlogT).2 (by nlinarith)
    exact hh.trans (hsep z hz)
  refine ⟨t, ht, hsep, ?_⟩
  intro σ hσ
  have hh := (hbound t ht4 hsep' σ hσ).2
  have hs := pow_le_pow_left₀ hlogt.le htT 2
  have hm := mul_le_mul_of_nonneg_left hs hC.le
  exact hh.trans (by convert hm using 1 <;> ring)

end HardyNearZeros.GoodHeightConsequences
