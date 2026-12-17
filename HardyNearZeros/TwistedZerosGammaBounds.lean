import HardyNearZeros.TwistedZerosEndpointSum
import HardyNearZeros.LandauSampleRectangle
import Mathlib.Analysis.Real.Pi.Bounds
import HardyNearZeros.TwistedZerosXiFactor
import HardyNearZeros.GammaSectorConsequences

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.TwistedZerosEndpointHeight -/
section




/-! The uniform endpoint-error summation in the height and x ranges of Z2. -/
noncomputable section
open Filter
namespace HardyNearZeros.TwistedZerosEndpointHeight
open TwistedZerosEndpointSum

theorem height_parameters {T A x : ℝ} (hT : 1000 ≤ T) (hA : T / 2 ≤ A) (hAT : A ≤ 10 * T)
    (hxlo : 1 / (50 * T) ≤ x) (hxhi : x ≤ T / 50) :
    0 < T ∧ 0 < A ∧ 0 < x ∧ 1 ≤ A / (2 * Real.pi * x) ∧
      Real.log (2 * (A / (2 * Real.pi * x))) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hxlo
  let d : ℝ := 2 * Real.pi * x
  have hd : 0 < d := by dsimp [d]; positivity
  have hdhi : d ≤ 8 * x := by
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
    dsimp [d]
    nlinarith only [hh]
  have ha : 1 ≤ A / d := (le_div_iff₀ hd).mpr (by linarith)
  have hdlo : 1 / (25 * T) ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hxlo (by norm_num : (0 : ℝ) ≤ 2)
    have hπ := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      (show 0 ≤ 2 * x by positivity)
    dsimp [d]
    have he : 2 * (1 / (50 * T)) = 1 / (25 * T) := by ring
    rw [he] at hh
    nlinarith only [hh, hπ]
  have hU : 2 * (A / d) ≤ T ^ 3 := by
    calc
      _ = (2 * A) / d := by ring
      _ ≤ (20 * T) / (1 / (25 * T)) := div_le_div₀ (by positivity) (by linarith) (by positivity) hdlo
      _ = 500 * T ^ 2 := by field_simp; ring
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg T) (show 0 ≤ T - 500 by linarith)]
  have hlog := Real.log_le_log (show 0 < 2 * (A / d) by positivity) hU
  rw [Real.log_pow] at hlog
  exact ⟨hT0, hA0, hx0, ha, by simpa only [Nat.cast_ofNat] using hlog⟩

theorem scaled_kernel_bound {σ T A d : ℝ} (hσ : 1 < σ) (hT : 0 < T) (hA : T / 2 ≤ A)
    (hd : 0 < d) (ha : 1 ≤ A / d) :
    T * Real.sqrt T * (∑' n, kernelTerm σ (A / d) d (Real.sqrt T) n) ≤
      4 * Real.sqrt T * mangoldtDirichletMass σ + 8 * d * Real.log (2 * (A / d)) +
        8 * Real.sqrt T * Real.log (2 * (A / d)) * (1 + Real.log (2 * (A / d))) := by
  have hAp : 0 < A := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hmass : 0 ≤ mangoldtDirichletMass σ := by rw [← weight_sum hσ]; exact tsum_nonneg (weight_nonneg σ)
  have hL : 0 ≤ Real.log (2 * (A / d)) := Real.log_nonneg (by linarith)
  have hh := mul_le_mul_of_nonneg_left (kernel_sum_le hσ ha hd hs)
    (show 0 ≤ T * Real.sqrt T by positivity)
  have he : T * Real.sqrt T * ((2 / (d * (A / d))) * mangoldtDirichletMass σ +
      ((2 / (A / d)) * Real.log (2 * (A / d))) *
        (2 / Real.sqrt T + (2 / d) * (1 + Real.log (2 * (A / d))))) =
      (2 * T / A) * (Real.sqrt T * mangoldtDirichletMass σ) +
      (4 * T / A) * (d * Real.log (2 * (A / d))) +
      (4 * T / A) * (Real.sqrt T * Real.log (2 * (A / d)) * (1 + Real.log (2 * (A / d)))) := by
    field_simp [hd.ne', hAp.ne', hs.ne']
    <;> ring
  rw [he] at hh
  have h2 : 2 * T / A ≤ 4 := (div_le_iff₀ hAp).mpr (by linarith)
  have h4 : 4 * T / A ≤ 8 := (div_le_iff₀ hAp).mpr (by linarith)
  have h1 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hs.le hmass)
  have h3 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hd.le hL)
  have h5 := mul_le_mul_of_nonneg_right h4
    (show 0 ≤ Real.sqrt T * Real.log (2 * (A / d)) * (1 + Real.log (2 * (A / d))) by positivity)
  nlinarith only [hh, h1, h3, h5]

theorem eventually_endpoint_sum : ∀ᶠ T : ℝ in atTop,
    ∀ A x : ℝ, T / 2 ≤ A → A ≤ 10 * T → 1 / (50 * T) ≤ x → x ≤ T / 50 →
    T * Real.sqrt T * (∑' n, kernelTerm (1 + 1 / Real.log T) (A / (2 * Real.pi * x))
      (2 * Real.pi * x) (Real.sqrt T) n) ≤
        (300 + 8 * mangoldtChebyshevConstant) * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2) := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log, eventually_ge_atTop (1000 : ℝ)] with T hm hT
  intro A x hA hAT hxlo hxhi
  obtain ⟨hT0, hA0, hx0, ha, hlog⟩ := height_parameters hT hA hAT hxlo hxhi
  have hL : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  have hσ : 1 < 1 + 1 / Real.log T := by have := one_div_pos.mpr (show 0 < Real.log T by linarith); linarith
  have hb := scaled_kernel_bound hσ hT0 hA (show 0 < 2 * Real.pi * x by positivity) ha
  have hLu : 0 ≤ Real.log (2 * (A / (2 * Real.pi * x))) := Real.log_nonneg (by linarith)
  have hπ : 2 * Real.pi * x ≤ 8 * x := by
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
    nlinarith only [hh]
  have hmass := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ 4 * Real.sqrt T by positivity)
  have hnear := mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num : (0 : ℝ) ≤ 8))
    hlog hLu (show 0 ≤ 8 * (8 * x) by positivity)
  have hquad : Real.log (2 * (A / (2 * Real.pi * x))) * (1 + Real.log (2 * (A / (2 * Real.pi * x)))) ≤
      12 * (Real.log T) ^ 2 := by
    have hh := mul_le_mul hlog (show 1 + Real.log (2 * (A / (2 * Real.pi * x))) ≤ 4 * Real.log T by linarith)
      (show 0 ≤ 1 + Real.log (2 * (A / (2 * Real.pi * x))) by linarith) (by positivity : 0 ≤ 3 * Real.log T)
    nlinarith only [hh]
  have hrest := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 8 * Real.sqrt T by positivity)
  have hlogpow : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have hmass2 := mul_le_mul_of_nonneg_left hlogpow
    (show 0 ≤ 8 * mangoldtChebyshevConstant * Real.sqrt T by have := mangoldtChebyshevConstant_pos; positivity)
  have hxL : 0 ≤ x * Real.log T := mul_nonneg hx0.le hL0
  have hsL : 0 ≤ Real.sqrt T * (Real.log T) ^ 2 := by positivity
  have hM := mangoldtChebyshevConstant_pos
  nlinarith only [hb, hmass, hnear, hrest, hmass2, hxL, hsL, mul_nonneg hM.le hxL]

end HardyNearZeros.TwistedZerosEndpointHeight
end
end

/-! ## HardyNearZeros.TwistedZerosGammaBounds -/
section




/-! Uniform size of the xi Gamma correction on the full contour strip.
The Gamma recurrence shifts the argument into the right half-plane, where
the registered differentiated Stirling theorem C02 applies directly. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.TwistedZerosGammaBounds
open TwistedZerosXiFactor

theorem factor_eq_shifted_gamma {s : ℂ} (hs : s ≠ 0) :
    factor s = (Real.pi : ℂ) * (s - 1) * Complex.Gammaℝ (s + 2) := by
  rw [Complex.Gammaℝ_add_two hs]
  unfold factor
  field_simp

theorem factor_logDeriv_shift {s : ℂ} (hs : s.im ≠ 0) :
    logDeriv factor s = 1 / (s - 1) + logDeriv Complex.Gammaℝ (s + 2) := by
  have hs0 : s ≠ 0 := by intro he; exact hs (by simp [he])
  have hs1 : s ≠ 1 := by intro he; exact hs (by simp [he])
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs2 : (s + 2).im ≠ 0 := by simpa using hs
  have hloc : factor =ᶠ[𝓝 s] (fun z : ℂ => (Real.pi : ℂ) * (z - 1) * Complex.Gammaℝ (z + 2)) := by
    filter_upwards [eventually_ne_nhds hs0] with z hz
    exact factor_eq_shifted_gamma hz
  have he : logDeriv factor s = logDeriv
      (fun z : ℂ => (Real.pi : ℂ) * (z - 1) * Complex.Gammaℝ (z + 2)) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  have hdGamma : DifferentiableAt ℂ Complex.Gammaℝ (s + 2) :=
    gammaR_differentiableAt (s := s + 2) hs2
  have hdShift : HasDerivAt (fun z : ℂ => z + 2) 1 s := (hasDerivAt_id s).add_const 2
  have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ (z + 2)) s :=
    DifferentiableAt.comp (g := Complex.Gammaℝ) (f := fun z : ℂ => z + 2) s
      hdGamma hdShift.differentiableAt
  rw [he, logDeriv_mul (f := fun z : ℂ => (Real.pi : ℂ) * (z - 1))
    (g := fun z : ℂ => Complex.Gammaℝ (z + 2)) s
    (mul_ne_zero hp (sub_ne_zero.mpr hs1)) (gammaR_ne_zero (s := s + 2) hs2)
    (by fun_prop) hd, logDeriv_const_mul s (Real.pi : ℂ) hp]
  have hlinear : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    simp [logDeriv_apply]
  have hshift : logDeriv (fun z : ℂ => Complex.Gammaℝ (z + 2)) s = logDeriv Complex.Gammaℝ (s + 2) := by
    have hh := logDeriv_comp (f := Complex.Gammaℝ) (g := fun z : ℂ => z + 2) (x := s)
      hdGamma hdShift.differentiableAt
    simpa only [Function.comp_def, hdShift.deriv, mul_one] using hh
  rw [hlinear, hshift]

theorem shifted_half_bounds {T : ℝ} {s : ℂ} (hT : 1000 ≤ T)
    (hrelo : -1 ≤ s.re) (hrehi : s.re ≤ 2) (himlo : T / 3 ≤ s.im) (himhi : s.im ≤ 11 * T) :
    0 < ((s + 2) / 2).re ∧ 2 ≤ ‖(s + 2) / 2‖ ∧ ‖(s + 2) / 2‖ ≤ T ^ 2 := by
  have ht : 0 < T := by linarith
  have hzre : ((s + 2) / 2).re = (s.re + 2) / 2 := by simp
  have hzim : ((s + 2) / 2).im = s.im / 2 := by simp
  have hlo := Complex.abs_im_le_norm ((s + 2) / 2)
  rw [hzim, abs_of_nonneg (by linarith : 0 ≤ s.im / 2)] at hlo
  have hhi := Complex.norm_le_abs_re_add_abs_im ((s + 2) / 2)
  rw [hzre, hzim, abs_of_nonneg (by linarith : 0 ≤ (s.re + 2) / 2),
    abs_of_nonneg (by linarith : 0 ≤ s.im / 2)] at hhi
  have hh := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ T by linarith) ht.le
  exact ⟨by rw [hzre]; linarith, by linarith, by nlinarith only [hhi, hrehi, himhi, hh, hT]⟩

theorem shifted_log_norm_bound {T : ℝ} {s : ℂ} (hT : 1000 ≤ T)
    (hrelo : -1 ≤ s.re) (hrehi : s.re ≤ 2) (himlo : T / 3 ≤ s.im) (himhi : s.im ≤ 11 * T) :
    ‖Complex.log ((s + 2) / 2)‖ ≤ 2 * Real.log T + Real.pi := by
  obtain ⟨hpos, hnlo, hnhi⟩ := shifted_half_bounds hT hrelo hrehi himlo himhi
  have hlog0 : 0 ≤ Real.log ‖(s + 2) / 2‖ := Real.log_nonneg (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < ‖(s + 2) / 2‖) hnhi
  rw [Real.log_pow] at hlog
  have hh := Complex.norm_le_abs_re_add_abs_im (Complex.log ((s + 2) / 2))
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg hlog0] at hh
  exact hh.trans (by nlinarith only [hlog, Complex.abs_arg_le_pi ((s + 2) / 2)])

theorem exists_gamma_logDeriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ s : ℂ,
    1000 ≤ T → -1 ≤ s.re → s.re ≤ 2 → T / 3 ≤ s.im → s.im ≤ 11 * T →
      ‖logDeriv Complex.Gamma ((s + 2) / 2)‖ ≤ C * Real.log T := by
  obtain ⟨C, hC, hb⟩ := GammaHalfPlaneInput.estimate
  refine ⟨C + 7, by positivity, ?_⟩
  intro T s hT hrelo hrehi himlo himhi
  obtain ⟨hpos, hnlo, hnhi⟩ := shifted_half_bounds hT hrelo hrehi himlo himhi
  have hlogT : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have harg : |((s + 2) / 2).arg| ≤ Real.pi - Real.pi / 2 := by
    have hh := Complex.abs_arg_le_pi_div_two_iff.mpr hpos.le
    linarith
  have he := hb ((s + 2) / 2) hnlo harg
  have herr : C / ‖(s + 2) / 2‖ ^ 2 ≤ C := div_le_self hC.le (by nlinarith)
  have hi : ‖(1 : ℂ) / (2 * ((s + 2) / 2))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul]
    norm_num only [Complex.norm_ofNat]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hspl : logDeriv Complex.Gamma ((s + 2) / 2) =
      (logDeriv Complex.Gamma ((s + 2) / 2) - Complex.log ((s + 2) / 2) +
        1 / (2 * ((s + 2) / 2))) + Complex.log ((s + 2) / 2) -
        1 / (2 * ((s + 2) / 2)) := by ring
  have hh : ‖logDeriv Complex.Gamma ((s + 2) / 2)‖ ≤
      ‖logDeriv Complex.Gamma ((s + 2) / 2) - Complex.log ((s + 2) / 2) +
        1 / (2 * ((s + 2) / 2))‖ + ‖Complex.log ((s + 2) / 2)‖ +
          ‖(1 : ℂ) / (2 * ((s + 2) / 2))‖ := by
    calc
      _ = ‖(logDeriv Complex.Gamma ((s + 2) / 2) - Complex.log ((s + 2) / 2) +
          1 / (2 * ((s + 2) / 2))) + Complex.log ((s + 2) / 2) -
            1 / (2 * ((s + 2) / 2))‖ := congrArg norm hspl
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hscale := mul_le_mul_of_nonneg_left hlogT (show 0 ≤ C + 5 by linarith)
  have hl := shifted_log_norm_bound hT hrelo hrehi himlo himhi
  nlinarith only [hh, he, herr, hi, hl, hscale, Real.pi_lt_four]

theorem exists_factor_logDeriv_bound : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∀ s : ℂ,
    1000 ≤ T → -1 ≤ s.re → s.re ≤ 2 → T / 3 ≤ s.im → s.im ≤ 11 * T →
      ‖logDeriv factor s‖ ≤ K * Real.log T := by
  obtain ⟨C, hC, hb⟩ := exists_gamma_logDeriv_bound
  refine ⟨C + ‖Complex.log (Real.pi : ℂ)‖ + 2, by positivity, ?_⟩
  intro T s hT hrelo hrehi himlo himhi
  have him : 0 < s.im := by linarith
  have hs1 : s ≠ 1 := by intro he; simp [he] at him
  have hnorm : 1 ≤ ‖s - 1‖ := by
    have hh := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero, abs_of_pos him] at hh
    linarith
  have hi : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_one (by linarith)).mpr hnorm
  have hg := hb T s hT hrelo hrehi himlo himhi
  have hlogT : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hscale := mul_le_mul_of_nonneg_left hlogT
    (show 0 ≤ ‖Complex.log (Real.pi : ℂ)‖ + 2 by positivity)
  rw [factor_logDeriv_shift him.ne', TwistedZerosXi.gammaR_logDeriv (by simp; linarith : 0 < (s + 2).re)]
  have hh := norm_add_le ((1 : ℂ) / (s - 1))
    (-Complex.log (Real.pi : ℂ) / 2 + logDeriv Complex.Gamma ((s + 2) / 2) / 2)
  have ht := norm_add_le (-Complex.log (Real.pi : ℂ) / 2)
    (logDeriv Complex.Gamma ((s + 2) / 2) / 2)
  simp only [norm_div, norm_neg, Complex.norm_ofNat, norm_one] at hh ht hi
  nlinarith only [hh, ht, hi, hg, hscale, norm_nonneg (Complex.log (Real.pi : ℂ)),
    mul_nonneg hC.le (show 0 ≤ Real.log T by linarith)]

end HardyNearZeros.TwistedZerosGammaBounds
end
end
