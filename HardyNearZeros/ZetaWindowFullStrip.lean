import HardyNearZeros.ZetaReflectionBound

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ZetaWindowGeometry -/
section



/-! Separation of the zeros which occur in exactly one of the disk and
the paper's closed half-unit ordinate window. No RH is used. -/
noncomputable section
namespace HardyNearZeros.ZetaWindowGeometry
open Metric

theorem window_mem_disk {T : ℝ} {z : ℂ} (hre : (7 / 16 : ℝ) ≤ z.re)
    (hre1 : z.re ≤ 1) (him : |z.im - T| ≤ 1 / 2) :
    z ∈ closedBall (ZetaDiskZeroCount.center T) (21 / 8) := by
  have hrea : |z.re - 3| ≤ (41 / 16 : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  have hsqre : (z.re - 3) ^ 2 ≤ (41 / 16 : ℝ) ^ 2 :=
    (sq_le_sq).2 (by norm_num; exact hrea)
  have hsqim : (z.im - T) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    (sq_le_sq).2 (by simpa using him)
  change ‖z - ZetaDiskZeroCount.center T‖ ≤ 21 / 8
  rw [Complex.norm_def]
  apply (Real.sqrt_le_iff).2
  refine ⟨by norm_num, ?_⟩
  norm_num only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ZetaDiskZeroCount.center,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, add_zero, zero_add, mul_one]
  nlinarith

theorem disk_im_ne_zero {T : ℝ} (hT : 4 ≤ |T|) {z : ℂ}
    (hz : z ∈ ZetaDiskLogDerivative.zeros T hT) : z.im ≠ 0 := by
  have hd : ‖z - ZetaDiskZeroCount.center T‖ ≤ 21 / 8 :=
    ((ZetaDiskLogDerivative.mem_zeros hT z).1 hz).1
  have hh := (Complex.abs_im_le_norm _).trans hd
  intro he
  simp only [Complex.sub_im, ZetaDiskZeroCount.center, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.im_ofNat,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, he, zero_sub, abs_neg] at hh
  linarith

theorem disk_only_separation {T : ℝ} (hT : 4 ≤ |T|) {σ : ℝ} {z : ℂ}
    (hz : z ∈ ZetaDiskLogDerivative.zeros T hT \ ZetaLocalZeroCount.zeros T) :
    (1 / 2 : ℝ) ≤ ‖((σ : ℂ) + (T : ℂ) * Complex.I) - z‖ := by
  have hd := Finset.mem_sdiff.1 hz
  have hzero := ((ZetaDiskLogDerivative.mem_zeros hT z).1 hd.1).2
  have hstrip := ZetaStripNonvanishing.zero_in_open_strip hzero (disk_im_ne_zero hT hd.1)
  have hfar : (1 / 2 : ℝ) < |z.im - T| := by
    by_contra hh
    exact hd.2 ((ZetaLocalZeroCount.mem_zeros T z).2
      ⟨hstrip.1.le, hstrip.2.le, le_of_not_gt hh, hzero⟩)
  have hn := Complex.abs_im_le_norm (((σ : ℂ) + (T : ℂ) * Complex.I) - z)
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
    add_zero, zero_add] at hn
  rw [abs_sub_comm] at hn
  exact hfar.le.trans hn

theorem window_only_separation {T : ℝ} (hT : 4 ≤ |T|) {σ : ℝ} (hσ : 1 / 2 ≤ σ) {z : ℂ}
    (hz : z ∈ ZetaLocalZeroCount.zeros T \ ZetaDiskLogDerivative.zeros T hT) :
    (1 / 16 : ℝ) ≤ ‖((σ : ℂ) + (T : ℂ) * Complex.I) - z‖ := by
  obtain ⟨hw, hd⟩ := Finset.mem_sdiff.1 hz
  obtain ⟨_, h1, him, hzero⟩ := (ZetaLocalZeroCount.mem_zeros T z).1 hw
  have hre : z.re < 7 / 16 := by
    by_contra hh
    exact hd ((ZetaDiskLogDerivative.mem_zeros hT z).2
      ⟨window_mem_disk (le_of_not_gt hh) h1 him, hzero⟩)
  have hn := Complex.abs_re_le_norm (((σ : ℂ) + (T : ℂ) * Complex.I) - z)
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero] at hn
  exact (show (1 / 16 : ℝ) ≤ σ - z.re by linarith).trans ((le_abs_self _).trans hn)

theorem point_mem_disk {T σ : ℝ} (hlo : 1 / 2 ≤ σ) (hhi : σ ≤ 3) :
    ((σ : ℂ) + (T : ℂ) * Complex.I) ∈ closedBall (ZetaDiskZeroCount.center T) (5 / 2) := by
  have he : ((σ : ℂ) + (T : ℂ) * Complex.I) - ZetaDiskZeroCount.center T = (σ - 3 : ℝ) := by
    simp only [ZetaDiskZeroCount.center, Complex.ofReal_sub, Complex.ofReal_ofNat]
    ring
  change ‖((σ : ℂ) + (T : ℂ) * Complex.I) - ZetaDiskZeroCount.center T‖ ≤ 5 / 2
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end HardyNearZeros.ZetaWindowGeometry
end
end

/-! ## HardyNearZeros.ZetaWindowComparison -/
section


/-! The discrepancy between the disk zero sum and the paper's exact closed
ordinate-window sum is uniformly O(log |T|), for sigma >= 1/2. -/
noncomputable section
namespace HardyNearZeros.ZetaWindowComparison

theorem norm_poles_le (S : Finset ℂ) (s : ℂ) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ z ∈ S, d ≤ ‖s - z‖) :
    ‖∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤
      ((∑ z ∈ S, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) / d := by
  calc
    _ ≤ ∑ z ∈ S, ‖((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / d := by
      apply Finset.sum_le_sum
      intro z hz
      simp only [norm_div, RCLike.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (hsep z hz)
    _ = _ := by rw [← Finset.sum_div, Nat.cast_sum]

theorem exists_difference_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (hT : 4 ≤ |T|) (σ : ℝ), 1 / 2 ≤ σ →
    let s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
    ‖(∑ z ∈ ZetaDiskLogDerivative.zeros T hT,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)) -
      ∑ z ∈ ZetaLocalZeroCount.zeros T,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log |T| := by
  classical
  obtain ⟨D, hD, hdb⟩ := ZetaDiskZeroCount.exists_disk_count_bound
  obtain ⟨W, hW, hwb⟩ := ZetaLocalZeroCount.exists_weighted_window_bound
  refine ⟨2 * D + 16 * W, by positivity, ?_⟩
  intro T hT σ hσ
  let s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  let disk := ZetaDiskLogDerivative.zeros T hT
  let window := ZetaLocalZeroCount.zeros T
  let term : ℂ → ℂ := fun z => ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)
  have hd : ((∑ z ∈ disk \ window, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤
      D * Real.log |T| := hdb T hT (disk \ window) (fun z hz =>
        (ZetaDiskLogDerivative.mem_zeros hT z).1 (Finset.mem_sdiff.1 hz).1)
  have hw : ((∑ z ∈ window \ disk, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤
      W * Real.log |T| := hwb T hT (window \ disk) (fun z hz =>
        (ZetaLocalZeroCount.mem_zeros T z).1 (Finset.mem_sdiff.1 hz).1)
  have hds := norm_poles_le (disk \ window) s (by norm_num : (0 : ℝ) < 1 / 2)
    (fun z hz => ZetaWindowGeometry.disk_only_separation hT hz)
  have hws := norm_poles_le (window \ disk) s (by norm_num : (0 : ℝ) < 1 / 16)
    (fun z hz => ZetaWindowGeometry.window_only_separation hT hσ hz)
  change ‖(∑ z ∈ disk, term z) - ∑ z ∈ window, term z‖ ≤ _
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  have hn := norm_sub_le (∑ z ∈ disk \ window, term z) (∑ z ∈ window \ disk, term z)
  change ‖∑ z ∈ disk \ window, term z‖ ≤ _ at hds
  change ‖∑ z ∈ window \ disk, term z‖ ≤ _ at hws
  nlinarith [hds, hws, hd, hw]

theorem exists_right_strip_bound : ∃ C : ℝ, 0 < C ∧
    ∀ T σ : ℝ, 4 ≤ |T| → 1 / 2 ≤ σ → σ ≤ 3 →
    let s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
    riemannZeta s ≠ 0 →
    ‖logDeriv riemannZeta s - ∑ z ∈ ZetaLocalZeroCount.zeros T,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log |T| := by
  obtain ⟨D, hD, hdb⟩ := ZetaDiskLogDerivative.exists_bound
  obtain ⟨E, hE, heb⟩ := exists_difference_bound
  refine ⟨D + E, by positivity, ?_⟩
  intro T σ hT hlo hhi s hs
  have hd := hdb T hT s (ZetaWindowGeometry.point_mem_disk hlo hhi) hs
  have he := heb T hT σ hlo
  have hh := norm_add_le
    (logDeriv riemannZeta s - ∑ z ∈ ZetaDiskLogDerivative.zeros T hT,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z))
    ((∑ z ∈ ZetaDiskLogDerivative.zeros T hT,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)) -
      ∑ z ∈ ZetaLocalZeroCount.zeros T,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z))
  rw [sub_add_sub_cancel] at hh
  exact hh.trans (by linarith)

end HardyNearZeros.ZetaWindowComparison
end
end

/-! ## HardyNearZeros.ZetaWindowReflection -/
section


/-! Reflection of the exact closed ordinate-window zero sum, retaining the
actual analytic multiplicities and the sign of each pole denominator. -/
noncomputable section
namespace HardyNearZeros.ZetaWindowReflection

theorem reflected_mem {T : ℝ} (hT : 4 ≤ |T|) {z : ℂ} (hz : z ∈ ZetaLocalZeroCount.zeros T) :
    1 - z ∈ ZetaLocalZeroCount.zeros (-T) := by
  obtain ⟨h0, h1, him, hzero⟩ := (ZetaLocalZeroCount.mem_zeros T z).1 hz
  apply (ZetaLocalZeroCount.mem_zeros (-T) (1 - z)).2
  have him' : |(1 - z).im - (-T)| ≤ 1 / 2 := by
    have he : (1 - z).im - (-T) = -(z.im - T) := by simp; ring
    rw [he, abs_neg]
    exact him
  refine ⟨?_, ?_, him', ZetaQuantitativeHeights.reflected_zero
    (ZetaLocalZeroCount.im_ne_zero hT him) hzero⟩ <;>
    simp only [Complex.sub_re, Complex.one_re] <;> linarith

theorem image_zeros {T : ℝ} (hT : 4 ≤ |T|) :
    (ZetaLocalZeroCount.zeros T).image (fun z : ℂ => 1 - z) = ZetaLocalZeroCount.zeros (-T) := by
  classical
  apply Finset.ext
  intro w
  constructor
  · rintro hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact reflected_mem hT hz
  · intro hw
    refine Finset.mem_image.2 ⟨1 - w, ?_, by ring⟩
    simpa only [neg_neg] using reflected_mem (show 4 ≤ |-T| by simpa using hT) hw

theorem sum_eq {T : ℝ} (hT : 4 ≤ |T|) (s : ℂ) :
    (∑ z ∈ ZetaLocalZeroCount.zeros (-T),
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (1 - s - z)) =
    -(∑ z ∈ ZetaLocalZeroCount.zeros T,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)) := by
  classical
  rw [← image_zeros hT, Finset.sum_image (fun a _ b _ h => sub_right_inj.mp h),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have him := ZetaLocalZeroCount.im_ne_zero hT ((ZetaLocalZeroCount.mem_zeros T z).1 hz).2.2.1
  rw [ZetaMultiplicityReflection.multiplicity_eq him,
    show 1 - s - (1 - z) = -(s - z) by ring, div_neg]

end HardyNearZeros.ZetaWindowReflection
end
end

/-! ## HardyNearZeros.ZetaWindowFromCorrection -/
section




/-! Assembly from a bound for the actual functional-equation correction.
Both the previous C02-based proof and the new vertical-series proof use this
same deduction. No analytic estimate is admitted here. -/
noncomputable section
namespace HardyNearZeros.ZetaWindowFromCorrection

theorem exists_bound (hcorrection : ∃ G : ℝ, 0 < G ∧ ∀ s : ℂ,
    1 / 2 ≤ s.re → s.re ≤ 3 → 4 ≤ |s.im| →
      ‖ZetaReflectionBound.correction s‖ ≤ G * Real.log |s.im|) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, |σ| ≤ 2 → 4 ≤ t →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s - ∑ z ∈ ZetaLocalZeroCount.zeros t,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log t := by
  obtain ⟨R, hR, hr⟩ := ZetaWindowComparison.exists_right_strip_bound
  obtain ⟨G, hG, hg⟩ := hcorrection
  refine ⟨R + G, by positivity, ?_⟩
  intro σ t hσ ht s hs
  have ht0 : 0 < t := by linarith
  have htAbs : |t| = t := abs_of_pos ht0
  have hnT : 4 ≤ |t| := by rwa [htAbs]
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  obtain ⟨hσlo, hσhi⟩ := abs_le.1 hσ
  by_cases hlo : 1 / 2 ≤ σ
  · have hh := hr t σ hnT hlo (by linarith) hs
    rw [htAbs] at hh
    nlinarith [mul_nonneg hG.le hlog]
  · have hsIm : s.im = t := by simp [s]
    have hsImNe : s.im ≠ 0 := by rw [hsIm]; exact ht0.ne'
    have hw : riemannZeta (1 - s) ≠ 0 := ZetaReflectionBound.reflected_nonzero hsImNe hs
    have hpoint : ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = 1 - s := by
      dsimp [s]
      push_cast
      ring
    have hwlo : 1 / 2 ≤ 1 - σ := by linarith
    have hwhi : 1 - σ ≤ 3 := by linarith
    have hnTneg : 4 ≤ |-t| := by simpa only [abs_neg] using hnT
    have hb := hr (-t) (1 - σ) hnTneg hwlo hwhi (by simpa only [hpoint] using hw)
    simp only [hpoint, abs_neg, htAbs] at hb
    have hwim : |(1 - s).im| = t := by simp [hsIm, htAbs]
    have hcre : (1 - s).re = 1 - σ := by simp [s]
    have hc := hg (1 - s) (by rwa [hcre]) (by rwa [hcre]) (by rwa [hwim])
    rw [hwim] at hc
    have heq : logDeriv riemannZeta s - ∑ z ∈ ZetaLocalZeroCount.zeros t,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z) =
      -(logDeriv riemannZeta (1 - s) - ∑ z ∈ ZetaLocalZeroCount.zeros (-t),
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (1 - s - z)) +
        ZetaReflectionBound.correction (1 - s) := by
      rw [ZetaReflectionBound.reflection_eq hsImNe hs, ZetaWindowReflection.sum_eq hnT s]
      ring
    rw [heq]
    have hh := norm_add_le
      (-(logDeriv riemannZeta (1 - s) - ∑ z ∈ ZetaLocalZeroCount.zeros (-t),
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (1 - s - z)))
      (ZetaReflectionBound.correction (1 - s))
    rw [norm_neg] at hh
    exact hh.trans (by linarith)

end HardyNearZeros.ZetaWindowFromCorrection
end
end

/-! ## HardyNearZeros.ZetaWindowFullStrip -/
section





/-! The full, unchanged C05 conclusion, derived from the exact C02 sector
estimate. No zero estimate, RH hypothesis, or paper conclusion is assumed. -/
noncomputable section
namespace HardyNearZeros.ZetaWindowFullStrip

theorem exists_bound (hΓ : GammaRightStripBound.StirlingEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, |σ| ≤ 2 → 4 ≤ t →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s - ∑ z ∈ ZetaLocalZeroCount.zeros t,
        ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log t :=
  ZetaWindowFromCorrection.exists_bound (ZetaReflectionBound.exists_bound hΓ)

end HardyNearZeros.ZetaWindowFullStrip
end
end
