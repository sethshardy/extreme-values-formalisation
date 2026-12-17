import HardyNearZeros.TwistedZerosWeight
import HardyNearZeros.ClassicalInputs
import HardyNearZeros.LandauSampleRectangle
import HardyNearZeros.ZeroWindowSplit
import HardyNearZeros.GoodHeightConsequences
import HardyNearZeros.ContourSeriesPaper
import HardyNearZeros.MertensInterval
import Mathlib.Analysis.Real.Pi.Bounds

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.TwistedZerosChiBounds -/
section




/-! Uniform size of the literal chi-twisted weight on the zero strip.
The only admitted input is C03, not a bound for a zero sum. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosChiBounds
open TwistedZerosWeight

theorem chiMain_norm (σ t : ℝ) (ht : 0 ≤ t) :
    ‖ClassicalInputs.chiMain σ t‖ = (t / (2 * Real.pi)) ^ (1 / 2 - σ) := by
  simp [ClassicalInputs.chiMain, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  positivity

theorem chi_bound : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, |σ| ≤ 2 → 1 ≤ t →
    ‖chiStandard ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * (t / (2 * Real.pi)) ^ (1 / 2 - σ) := by
  obtain ⟨C, hC, hb⟩ := ClassicalInputs.chi_stirling
  refine ⟨C + 1, by positivity, ?_⟩
  intro σ t hσ ht
  have ht0 : 0 < t := by linarith
  have hn := chiMain_norm σ t ht0.le
  have hp : 0 < (t / (2 * Real.pi)) ^ (1 / 2 - σ) := Real.rpow_pos_of_pos (by positivity) _
  have hmain : ClassicalInputs.chiMain σ t ≠ 0 := norm_pos_iff.mp (by rwa [hn])
  have hq : ‖chiStandard ((σ : ℂ) + (t : ℂ) * Complex.I) / ClassicalInputs.chiMain σ t‖ ≤ C + 1 := by
    have hh := norm_add_le
      (chiStandard ((σ : ℂ) + (t : ℂ) * Complex.I) / ClassicalInputs.chiMain σ t - 1) (1 : ℂ)
    simp only [sub_add_cancel, norm_one] at hh
    have hc : C / t ≤ C := div_le_self hC.le ht
    linarith [hb σ t hσ ht]
  calc
    _ = ‖(chiStandard ((σ : ℂ) + (t : ℂ) * Complex.I) / ClassicalInputs.chiMain σ t) *
        ClassicalInputs.chiMain σ t‖ := by rw [div_mul_cancel₀ _ hmain]
    _ = _ := norm_mul _ _
    _ ≤ _ := by rw [hn]; exact mul_le_mul_of_nonneg_right hq hp.le

theorem amplitude_le {b x σ : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hxb : x ≤ b) (hσ : 0 ≤ σ) :
    b ^ (1 / 2 - σ) * x ^ σ ≤ Real.sqrt b := by
  have hr : x / b ≤ 1 := (div_le_one hb).mpr hxb
  have hp : (x / b) ^ σ ≤ 1 := Real.rpow_le_one (by positivity) hr hσ
  calc
    _ = b ^ (1 / 2 : ℝ) * (x / b) ^ σ := by
      rw [Real.rpow_sub hb, Real.div_rpow hx.le hb.le]
      ring
    _ ≤ b ^ (1 / 2 : ℝ) := by simpa using mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hb.le _)
    _ = _ := (Real.sqrt_eq_rpow b).symm

theorem exists_weight_bound : ∃ C : ℝ, 0 < C ∧ ∀ T x δ : ℝ, ∀ z : ℂ,
    100 ≤ T → 0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    0 ≤ z.re → z.re ≤ 1 → T / 3 ≤ z.im → z.im ≤ 11 * T →
      ‖weight x δ z‖ ≤ C * Real.sqrt T := by
  obtain ⟨C, hC, hb⟩ := chi_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro T x δ z hT hx hxT hδ hσ0 hσ1 hzlo hzhi
  have hT0 : 0 < T := by linarith
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith : 0 < Real.log T)).mpr hlog)
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hd1
  let t : ℝ := z.im + δ
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := by linarith
  have htT : t ≤ 12 * T := by dsimp [t]; linarith
  have hxb : x ≤ t / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
    dsimp [t]
    nlinarith only [hh, hxT, hzlo, hdlo, hT]
  have hpoint : z + (δ : ℂ) * Complex.I = (z.re : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [t]
  have hchi := hb z.re t (abs_le.mpr ⟨by linarith, by linarith⟩) ht
  have hamp := amplitude_le (b := t / (2 * Real.pi)) (by positivity) hx hxb hσ0
  have hroot : Real.sqrt (t / (2 * Real.pi)) ≤ 4 * Real.sqrt T := by
    have hdiv : t / (2 * Real.pi) ≤ t := div_le_self ht0.le (by linarith [Real.pi_gt_three])
    have hh := Real.sqrt_le_sqrt (hdiv.trans (htT.trans (by linarith : 12 * T ≤ 16 * T)))
    have h16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hh
  unfold weight
  rw [norm_mul, hpoint, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have h1 := mul_le_mul_of_nonneg_right hchi (Real.rpow_nonneg hx.le z.re)
  have h2 := mul_le_mul_of_nonneg_left hamp hC.le
  have h3 := mul_le_mul_of_nonneg_left hroot hC.le
  nlinarith only [h1, h2, h3]

end HardyNearZeros.TwistedZerosChiBounds
end
end

/-! ## HardyNearZeros.TwistedZerosEndpoint -/
section



/-! The endpoint adjustment in Zeros Result 2, for actual complete samples
counting analytic multiplicity. No RH and no twisted-zero formula is assumed. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosEndpoint
open TwistedZerosWeight

theorem exists_block_bound : ∃ C : ℝ, 0 < C ∧ ∀ T Y A B x δ : ℝ,
    100 ≤ T → T / 2 ≤ Y → Y ≤ 10 * T → Y - 1 / 2 ≤ A → B ≤ Y + 1 / 2 →
    0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∀ Z : ComplexZeroSample A B, Z.IsComplete →
      ‖zeroSum Z x δ‖ ≤ C * Real.sqrt T * Real.log T := by
  obtain ⟨C, hC, hw⟩ := TwistedZerosChiBounds.exists_weight_bound
  obtain ⟨D, hD, hc⟩ := ZetaLocalZeroCount.exists_sample_size_bound
  refine ⟨2 * C * D, by positivity, ?_⟩
  intro T Y A B x δ hT hYlo hYhi hA hB hx hxT hδ Z hZ
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := by linarith
  have hY4 : 4 ≤ |Y| := by rw [abs_of_pos hY0]; linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogY : Real.log |Y| ≤ 2 * Real.log T := by
    rw [abs_of_pos hY0]
    have hh := Real.log_le_log hY0 (by nlinarith : Y ≤ T ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hsize : (Z.size : ℝ) ≤ 2 * D * Real.log T :=
    (hc Y hY4 A B hA hB Z hZ).trans (by nlinarith [mul_le_mul_of_nonneg_left hlogY hD.le])
  have hweight (j : Fin Z.size) : ‖weight x δ (Z.zero j)‖ ≤ C * Real.sqrt T :=
    hw T x δ (Z.zero j) hT hx hxT hδ (Z.re_pos j).le (Z.re_lt_one j).le
      (by linarith [Z.lower j]) (by linarith [Z.upper j])
  calc
    _ ≤ ∑ j : Fin Z.size, ‖weight x δ (Z.zero j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin Z.size, C * Real.sqrt T := Finset.sum_le_sum (fun j hj => hweight j)
    _ = (Z.size : ℝ) * (C * Real.sqrt T) := by simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsize (show 0 ≤ C * Real.sqrt T by positivity)]

theorem prefix_difference {Y U x δ : ℝ} (hY : 0 ≤ Y) (hYU : Y ≤ U)
    (Z : ComplexZeroSample 0 Y) (hZ : Z.IsComplete)
    (W : ComplexZeroSample 0 U) (hW : W.IsComplete)
    (V : ComplexZeroSample Y U) (hV : V.IsComplete) :
    zeroSum W x δ - zeroSum Z x δ = zeroSum V x δ := by
  have hh := ZeroWindowSplit.sample_sum_split hY hYU W hW Z hZ V hV (weight x δ)
  change zeroSum W x δ = zeroSum Z x δ + zeroSum V x δ at hh
  rw [hh, add_sub_cancel_left]

theorem exists_prefix_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ T Y U x δ : ℝ,
    100 ≤ T → T / 2 ≤ Y → Y ≤ 10 * T → |U - Y| ≤ 1 / 2 →
    0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∀ Z : ComplexZeroSample 0 Y, Z.IsComplete →
      ∀ W : ComplexZeroSample 0 U, W.IsComplete →
        ‖zeroSum Z x δ - zeroSum W x δ‖ ≤ C * Real.sqrt T * Real.log T := by
  obtain ⟨C, hC, hb⟩ := exists_block_bound
  refine ⟨C, hC, ?_⟩
  intro T Y U x δ hT hYlo hYhi hUY hx hxT hδ Z hZ W hW
  obtain ⟨hlo, hhi⟩ := abs_le.mp hUY
  by_cases hYU : Y ≤ U
  · let V := canonicalComplexZeroSample Y U
    have hV := canonicalComplexZeroSample_complete Y U
    have he := prefix_difference (x := x) (δ := δ) (by linarith) hYU Z hZ W hW V hV
    rw [norm_sub_rev, he]
    exact hb T Y Y U x δ hT hYlo hYhi (by linarith) (by linarith) hx hxT hδ V hV
  · let V := canonicalComplexZeroSample U Y
    have hV := canonicalComplexZeroSample_complete U Y
    have he := prefix_difference (x := x) (δ := δ) (by linarith) (le_of_not_ge hYU) W hW Z hZ V hV
    rw [he]
    exact hb T Y U Y x δ hT hYlo hYhi (by linarith) (by linarith) hx hxT hδ V hV

theorem interval_eq_prefix_difference {A B x δ : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    zeroSum Z x δ = zeroSum (canonicalComplexZeroSample 0 B) x δ -
      zeroSum (canonicalComplexZeroSample 0 A) x δ := by
  exact (prefix_difference hA hAB _ (canonicalComplexZeroSample_complete 0 A)
    _ (canonicalComplexZeroSample_complete 0 B) Z hZ).symm

theorem exists_interval_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ T A B A' B' x δ : ℝ,
    100 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T → A' ≤ B' →
    |A' - A| ≤ 1 / 2 → |B' - B| ≤ 1 / 2 →
    0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∀ Z : ComplexZeroSample A B, Z.IsComplete →
      ∀ W : ComplexZeroSample A' B', W.IsComplete →
        ‖zeroSum Z x δ - zeroSum W x δ‖ ≤ C * Real.sqrt T * Real.log T := by
  obtain ⟨C, hC, hp⟩ := exists_prefix_difference_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T A B A' B' x δ hT hA hAB hB hAB' hA'A hB'B hx hxT hδ Z hZ W hW
  have hA0 : 0 ≤ A := by linarith
  have hA'0 : 0 ≤ A' := by linarith [(abs_le.mp hA'A).1]
  have hpa := hp T A A' x δ hT hA (by linarith) hA'A hx hxT hδ
    _ (canonicalComplexZeroSample_complete 0 A) _ (canonicalComplexZeroSample_complete 0 A')
  have hpb := hp T B B' x δ hT (by linarith) hB hB'B hx hxT hδ
    _ (canonicalComplexZeroSample_complete 0 B) _ (canonicalComplexZeroSample_complete 0 B')
  rw [interval_eq_prefix_difference hA0 hAB Z hZ, interval_eq_prefix_difference hA'0 hAB' W hW]
  have he : (zeroSum (canonicalComplexZeroSample 0 B) x δ - zeroSum (canonicalComplexZeroSample 0 A) x δ) -
      (zeroSum (canonicalComplexZeroSample 0 B') x δ - zeroSum (canonicalComplexZeroSample 0 A') x δ) =
      (zeroSum (canonicalComplexZeroSample 0 B) x δ - zeroSum (canonicalComplexZeroSample 0 B') x δ) -
      (zeroSum (canonicalComplexZeroSample 0 A) x δ - zeroSum (canonicalComplexZeroSample 0 A') x δ) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

end HardyNearZeros.TwistedZerosEndpoint
end
end

/-! ## HardyNearZeros.TwistedZerosGoodContour -/
section




/-! Good-height contour selection and endpoint transfer for Zeros Result 2.
This is the actual weighted zeta residue integral. Its logarithmic derivative
has the same zero residues as xi'/xi on this positive-height rectangle. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosGoodContour
open TwistedZerosWeight HardySupport.RectangleBoundary

def leftAbscissa (T : ℝ) : ℝ := -1 / Real.log T

theorem abscissae {T : ℝ} (hlog : 0 < Real.log T) :
    leftAbscissa T ≤ 0 ∧ 1 ≤ paperVerticalRealPart T ∧ leftAbscissa T ≤ paperVerticalRealPart T := by
  have hi : 0 ≤ 1 / Real.log T := by positivity
  have ha : leftAbscissa T ≤ 0 := by unfold leftAbscissa; rw [neg_div]; linarith
  have hb : 1 ≤ paperVerticalRealPart T := by unfold paperVerticalRealPart; linarith
  exact ⟨ha, hb, by linarith⟩

theorem boundary_nonvanishing {a b A B r : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b)
    (hA : 0 < A) (hr : 0 < r)
    (hsepA : ∀ z : ℂ, riemannZeta z = 0 → r ≤ |A - z.im|)
    (hsepB : ∀ z : ℂ, riemannZeta z = 0 → r ≤ |B - z.im|) :
    ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0 := by
  intro z hz hzero
  obtain ⟨hrect, he⟩ := hz
  have hstrip := ZetaStripNonvanishing.zero_in_open_strip hzero
    (ne_of_gt (hA.trans_le hrect.2.1))
  rcases he with he | he | he | he
  · linarith [hstrip.1]
  · linarith [hstrip.2]
  · have hh := hsepA z hzero
    rw [he, sub_self, abs_zero] at hh
    linarith
  · have hh := hsepB z hzero
    rw [he, sub_self, abs_zero] at hh
    linarith

theorem exists_good_heights : ∃ C : ℝ, 0 < C ∧ ∀ T A B : ℝ,
    100 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧
      0 < A' ∧ A' ≤ B' ∧
      (∀ z ∈ boundary (leftAbscissa T) (paperVerticalRealPart T) A' B', riemannZeta z ≠ 0) ∧
      (∀ σ : ℝ, |σ| ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (A' : ℂ) * Complex.I)‖ ≤ C * (Real.log T) ^ 2 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + (B' : ℂ) * Complex.I)‖ ≤ C * (Real.log T) ^ 2) := by
  obtain ⟨c, hc, D, hD, hh⟩ := GoodHeightConsequences.exists_bounded_separated_height
  refine ⟨4 * D, by positivity, ?_⟩
  intro T A B hT hA hAB hB
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  obtain ⟨A', hA', hsepA, hboundA⟩ := hh A (by linarith)
  obtain ⟨B', hB', hsepB, hboundB⟩ := hh B (by linarith)
  have hlogAT : Real.log A ≤ 2 * Real.log T := by
    have hh := Real.log_le_log hApos (by nlinarith : A ≤ T ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlogBT : Real.log B ≤ 2 * Real.log T := by
    have hh := Real.log_le_log hBpos (by nlinarith : B ≤ T ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hAprime : 0 < A' := by linarith [hA'.1]
  have hr : 0 < min (c / Real.log A) (c / Real.log B) := by positivity
  refine ⟨A', B', abs_le.mpr ⟨by linarith [hA'.1], by linarith [hA'.2]⟩,
    abs_le.mpr ⟨by linarith [hB'.1], by linarith [hB'.2]⟩, hAprime,
    by linarith [hA'.2, hB'.1], ?_, ?_⟩
  · exact boundary_nonvanishing (abscissae hlogT).1
      (abscissae hlogT).2.1 hAprime hr
      (fun z hz => (min_le_left _ _).trans (hsepA z hz))
      (fun z hz => (min_le_right _ _).trans (hsepB z hz))
  · intro σ hσ
    constructor
    · have hs := pow_le_pow_left₀ hlogA.le hlogAT 2
      have hm := mul_le_mul_of_nonneg_left hs hD.le
      exact (hboundA σ hσ).trans (by nlinarith only [hm])
    · have hs := pow_le_pow_left₀ hlogB.le hlogBT 2
      have hm := mul_le_mul_of_nonneg_left hs hD.le
      exact (hboundB σ hσ).trans (by nlinarith only [hm])

theorem exists_contour_transfer : ∃ K : ℝ, 0 < K ∧ ∀ T A B x δ : ℝ,
    100 ≤ T → T / 2 ≤ A → A + 1 ≤ B → B ≤ 10 * T →
    0 < x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∃ A' B' : ℝ, |A' - A| ≤ 1 / 2 ∧ |B' - B| ≤ 1 / 2 ∧ A' ≤ B' ∧
      (∀ z ∈ boundary (leftAbscissa T) (paperVerticalRealPart T) A' B', riemannZeta z ≠ 0) ∧
      ∀ Z : ComplexZeroSample A B, Z.IsComplete →
        ‖zeroSum Z x δ - (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          HardySupport.RectangleKernel.boundaryIntegral (integrand x δ)
            (leftAbscissa T) (paperVerticalRealPart T) A' B'‖ ≤
              K * Real.sqrt T * Real.log T := by
  obtain ⟨C, hC, hb⟩ := TwistedZerosEndpoint.exists_interval_difference_bound
  obtain ⟨D, hD, hg⟩ := exists_good_heights
  refine ⟨C, hC, ?_⟩
  intro T A B x δ hT hA hAB hB hx hxT hδ
  obtain ⟨A', B', hA', hB', hAp, hAB', hboundary, hlogderiv⟩ := hg T A B hT hA hAB hB
  refine ⟨A', B', hA', hB', hAB', hboundary, ?_⟩
  intro Z hZ
  let W := canonicalComplexZeroSample A' B'
  have hW := canonicalComplexZeroSample_complete A' B'
  have he := hb T A B A' B' x δ hT hA (by linarith) hB hAB' hA' hB' hx hxT hδ Z hZ W hW
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hδ1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith : 0 < Real.log T)).mpr hlog)
  have hshift : 0 < A' + δ := by linarith [(abs_le.mp hδ1).1, (abs_le.mp hA').1]
  have haxes := abscissae (show 0 < Real.log T by linarith)
  rw [normalized_rectangle haxes.2.2
    hAB' haxes.1 haxes.2.1
      hAp hx hshift hboundary W hW] at he
  exact he

end HardyNearZeros.TwistedZerosGoodContour
end
end

/-! ## HardyNearZeros.TwistedZerosStationaryMain -/
section



/-! Exact stationary-phase main-term identification for Zeros Result 2.
The inclusive upper and strict lower endpoints agree with the paper. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.TwistedZerosStationaryMain
open DirichletInterchange ClassicalInputs

def prefactor (σ x : ℝ) : ℂ :=
  Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) * (x ^ (1 - σ) : ℝ) / (2 * (Real.pi : ℂ))

theorem paper_prefactor {T x : ℝ} (hx : 0 ≤ x) :
    paperLeftPrefactor T x = prefactor (paperVerticalRealPart T) x := by
  unfold paperLeftPrefactor prefactor paperVerticalRealPart
  rw [Complex.ofReal_cpow hx]
  congr 3 <;> push_cast <;> ring

theorem integral_eq_kernel (σ r A B : ℝ) :
    stationaryIntegral 0 σ r A B = ContourSeries.kernelIntegral (σ - 1 / 2) r A B := by
  unfold stationaryIntegral ContourSeries.kernelIntegral
  simp only [pow_zero, mul_one]
  rfl

theorem coefficient_factor (σ δ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term mangoldtCoefficient (verticalPoint σ δ) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) *
        (n : ℂ) ^ (-(δ : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have he : verticalPoint σ δ = (σ : ℂ) + Complex.I * (δ : ℂ) := rfl
  rw [he, term_add_imaginary, LSeries.term_of_ne_zero hn]
  rw [show (n : ℂ) ^ (σ : ℂ) = ((n : ℝ) ^ σ : ℝ) from
    (Complex.ofReal_cpow (Nat.cast_nonneg n) σ).symm]
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.natCast_log]
  have hh : -Complex.I * (δ : ℂ) * Complex.log (n : ℂ) =
      Complex.log (n : ℂ) * (-(δ : ℂ) * Complex.I) := by ring
  rw [hh]
  push_cast
  rfl

theorem real_coefficient {x : ℝ} (hx : 0 < x) (σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    x ^ (1 - σ) * ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
      ((n : ℝ) * x) ^ σ) = x * ArithmeticFunction.vonMangoldt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.mul_rpow hn0.le hx.le]
  have he : x ^ (1 - σ) * x ^ σ = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hnσ : (n : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hn0 σ).ne'
  calc
    _ = (x ^ (1 - σ) * x ^ σ) * ArithmeticFunction.vonMangoldt n := by
      field_simp [hnσ]
      <;> ring
    _ = _ := by rw [he]

theorem phase_cancel (r : ℝ) :
    Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) - (Real.pi / 4 : ℂ) * Complex.I) =
        exponentialPhase r := by
  unfold exponentialPhase
  rw [← Complex.exp_add]
  congr 1
  ring

theorem main_atom {x : ℝ} (hx : 0 < x) (σ δ A B : ℝ) (n : ℕ) :
    prefactor σ x * LSeries.term mangoldtCoefficient (verticalPoint σ δ) n *
      stationaryMain 0 σ ((n : ℝ) * x) A B =
        if A / (2 * Real.pi) < (n : ℝ) * x ∧ (n : ℝ) * x ≤ B / (2 * Real.pi) then
          (x : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ (-(δ : ℂ) * Complex.I) * exponentialPhase ((n : ℝ) * x)
        else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term_zero, ArithmeticFunction.vonMangoldt_apply]
  · rw [coefficient_factor σ δ hn]
    unfold stationaryMain
    split_ifs with hi
    · simp only [pow_zero, mul_one]
      have hreal := congrArg (fun y : ℝ => (y : ℂ)) (real_coefficient hx σ hn)
      push_cast at hreal
      unfold prefactor
      have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      calc
        _ = (Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) * x : ℝ) -
                (Real.pi / 4 : ℂ) * Complex.I)) *
            ((x ^ (1 - σ) : ℝ) * ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℝ) ^ σ : ℝ)) *
              (((n : ℝ) * x) ^ σ : ℝ)) * (n : ℂ) ^ (-(δ : ℂ) * Complex.I) := by
          push_cast
          field_simp [hπ]
          <;> ring
        _ = _ := by rw [phase_cancel]; rw [show
            (x ^ (1 - σ) : ℝ) * ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℝ) ^ σ : ℝ)) *
              (((n : ℝ) * x) ^ σ : ℝ) = (x : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) by
                simpa only [mul_assoc] using hreal]
                    ring
    · simp

def indices (A B x : ℝ) : Finset ℕ :=
  (positiveIntegersUpTo (B / (2 * Real.pi * x))).filter (fun n => A / (2 * Real.pi * x) < (n : ℝ))

theorem index_iff {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) (n : ℕ) :
    n ∈ indices A B x ↔ A / (2 * Real.pi) < (n : ℝ) * x ∧ (n : ℝ) * x ≤ B / (2 * Real.pi) := by
  have hd : 0 < 2 * Real.pi * x := by positivity
  have hBx : 0 ≤ B / (2 * Real.pi * x) := by positivity
  simp only [indices, positiveIntegersUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hBx]
  constructor
  · rintro ⟨⟨hn, hnB⟩, hnA⟩
    constructor
    · have hh := (div_lt_iff₀ hd).mp hnA
      exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by nlinarith)
    · have hh := (le_div_iff₀ hd).mp hnB
      exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by nlinarith)
  · rintro ⟨hnA, hnB⟩
    have hA0 : 0 ≤ A / (2 * Real.pi) := by positivity
    have hn0 : 0 < (n : ℝ) := by nlinarith
    have hnNat : 0 < n := by exact_mod_cast hn0
    have hn1 : 1 ≤ n := by omega
    refine ⟨⟨hn1, ?_⟩, ?_⟩
    · apply (le_div_iff₀ hd).mpr
      have hh := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hnB
      nlinarith
    · apply (div_lt_iff₀ hd).mpr
      have hh := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hnA
      nlinarith

theorem summed_main {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) (σ δ : ℝ) :
    (∑' n : ℕ, prefactor σ x * LSeries.term mangoldtCoefficient (verticalPoint σ δ) n *
      stationaryMain 0 σ ((n : ℝ) * x) A B) = (x : ℂ) * twistedPrimeIntervalSum A B x δ := by
  classical
  rw [tsum_eq_sum (s := indices A B x) (fun n hn => by
    rw [main_atom hx, if_neg (fun hh => hn ((index_iff hA hB hx n).mpr hh))])]
  unfold twistedPrimeIntervalSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [main_atom hx, if_pos ((index_iff hA hB hx n).mp hn)]
  ring

end HardyNearZeros.TwistedZerosStationaryMain
end
end

/-! ## HardyNearZeros.TwistedZerosShortWindow -/
section




/-! Z2 on windows of length at most one, using the actual weighted zero
count and the elementary cardinality bound for the actual prime interval.
No contour estimate, RH, GRH or twisted-zero formula is assumed. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosShortWindow
open TwistedZerosWeight TwistedZerosStationaryMain

theorem prime_atom_norm {n : ℕ} (hn : 0 < n) (x δ : ℝ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-(δ : ℂ) * Complex.I) * exponentialPhase ((n : ℝ) * x)‖ =
      ArithmeticFunction.vonMangoldt n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : ‖(n : ℂ) ^ (-(δ : ℂ) * Complex.I)‖ = 1 := by
    convert Complex.norm_cpow_eq_rpow_re_of_pos hn0 (-(δ : ℂ) * Complex.I) using 1
    simp
  have he : ‖exponentialPhase ((n : ℝ) * x)‖ = 1 := by
    simp [exponentialPhase, Complex.norm_exp]
  rw [norm_mul, norm_mul, hp, he, mul_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem prime_sum_norm_le (A B x δ : ℝ) :
    ‖twistedPrimeIntervalSum A B x δ‖ ≤
      ∑ n ∈ indices A B x, ArithmeticFunction.vonMangoldt n := by
  classical
  change ‖∑ n ∈ indices A B x, _‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  exact (prime_atom_norm (by omega) x δ).le

theorem short_prime_bound {T A B x : ℝ} (hT : 1000 ≤ T) (hA : T / 2 ≤ A)
    (hAB : A ≤ B) (hB : B ≤ 10 * T) (hshort : B ≤ A + 1)
    (hx : 1 / (50 * T) ≤ x) (δ : ℝ) :
    ‖(x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤
      3 * (x + 1) * Real.log T := by
  classical
  have hT0 : 0 < T := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hd : 0 < 2 * Real.pi * x := by positivity
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let S := indices A B x
  have hI : ∀ n ∈ S, A / (2 * Real.pi * x) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ A / (2 * Real.pi * x) + (B - A) / (2 * Real.pi * x) := by
    intro n hn
    obtain ⟨hn0, hnA⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnB⟩ := Finset.mem_Icc.mp hn0
    have hBn : (n : ℝ) ≤ B / (2 * Real.pi * x) :=
      (Nat.le_floor_iff (by positivity : 0 ≤ B / (2 * Real.pi * x))).mp hnB
    refine ⟨hnA.le, hBn.trans_eq ?_⟩
    ring
  have hc := MangoldtIntervalUniform.card_interval_le (by positivity : 0 < A / (2 * Real.pi * x))
    (div_nonneg (sub_nonneg.mpr hAB) hd.le) S hI
  have hmax : B / (2 * Real.pi * x) ≤ T ^ 3 := by
    apply (div_le_iff₀ hd).mpr
    have hh : 1 ≤ 50 * T * x := by
      simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 50 * T)).mp hx
    have hh2 := mul_le_mul_of_nonneg_right hh (show 0 ≤ T ^ 2 by positivity)
    have h100 := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ T by linarith) hT0.le
    have hπ := mul_le_mul_of_nonneg_right
      (show (5 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
      (show 0 ≤ x * T ^ 3 by positivity)
    nlinarith only [hh2, h100, hπ, hB]
  have hterm : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ 3 * Real.log T := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnmax : (n : ℝ) ≤ T ^ 3 := by
      have hh := (hI n hn).2
      have he : A / (2 * Real.pi * x) + (B - A) / (2 * Real.pi * x) = B / (2 * Real.pi * x) := by ring
      rw [he] at hh
      exact hh.trans hmax
    have hl := Real.log_le_log hn0 hnmax
    rw [Real.log_pow] at hl
    exact ArithmeticFunction.vonMangoldt_le_log.trans (by simpa using hl)
  have hm : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ (S.card : ℝ) * (3 * Real.log T) := by
    exact (Finset.sum_le_sum (fun n hn => hterm n hn)).trans_eq (by simp)
  have hcard : x * (S.card : ℝ) ≤ x + 1 := by
    have hh := mul_le_mul_of_nonneg_left hc hx0.le
    have he : x * ((B - A) / (2 * Real.pi * x) + 1) = (B - A) / (2 * Real.pi) + x := by
      field_simp [hx0.ne']
    rw [he] at hh
    have hfrac : (B - A) / (2 * Real.pi) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith [Real.pi_gt_three]
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hs := mul_le_mul_of_nonneg_left (prime_sum_norm_le A B x δ) hx0.le
  have ht := mul_le_mul_of_nonneg_left hm hx0.le
  have hu := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 3 * Real.log T by positivity)
  dsimp [S] at ht hu
  nlinarith only [hs, ht, hu]

theorem exists_short_window_bound : ∃ C : ℝ, 0 < C ∧ ∀ T A B x δ : ℝ,
    1000 ≤ T → T / 2 ≤ A → A ≤ B → B ≤ 10 * T → B ≤ A + 1 →
    1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    ∀ Z : ComplexZeroSample A B, Z.IsComplete →
      ‖zeroSum Z x δ + (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤
        C * (x * Real.log T + Real.sqrt T * (Real.log T) ^ 2) := by
  obtain ⟨E, hE, hblock⟩ := TwistedZerosEndpoint.exists_block_bound
  refine ⟨E + 3, by positivity, ?_⟩
  intro T A B x δ hT hA hAB hB hshort hx hxT hδ Z hZ
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hz := hblock T ((A + B) / 2) A B x δ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hx0 hxT hδ Z hZ
  have hp := short_prime_bound hT hA hAB hB hshort hx δ
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hlog0 : 0 ≤ Real.log T := by linarith
  have hl2 : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have hr : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith)
  have hlE : Real.log T ≤ Real.sqrt T * (Real.log T) ^ 2 :=
    hl2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.log T))])
  have hzlarge := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ E * Real.sqrt T by positivity)
  have hextra := mul_nonneg hE.le (mul_nonneg hx0.le hlog0)
  have hnorm := norm_add_le (zeroSum Z x δ) ((x : ℂ) * twistedPrimeIntervalSum A B x δ)
  nlinarith only [hnorm, hz, hp, hzlarge, hlE, hextra]

end HardyNearZeros.TwistedZerosShortWindow
end
end

/-! ## HardyNearZeros.TwistedZerosStationarySeries -/
section


/-! The actual left-series error after extracting the finite stationary main.
Absolute convergence is proved independently of the outstanding quantitative
endpoint-error summation. C07 controls each of the actual remainder terms. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.TwistedZerosStationarySeries
open DirichletInterchange ClassicalInputs TwistedZerosStationaryMain

def integralTerm (σ x δ A B : ℝ) (n : ℕ) : ℂ :=
  prefactor σ x * LSeries.term mangoldtCoefficient (verticalPoint σ δ) n *
    ContourSeries.kernelIntegral (σ - 1 / 2) ((n : ℝ) * x) A B

def mainTerm (σ x δ A B : ℝ) (n : ℕ) : ℂ :=
  prefactor σ x * LSeries.term mangoldtCoefficient (verticalPoint σ δ) n *
    stationaryMain 0 σ ((n : ℝ) * x) A B

def remainder (σ x δ A B : ℝ) (n : ℕ) : ℂ :=
  integralTerm σ x δ A B n - mainTerm σ x δ A B n

def errorMass (σ x δ A B : ℝ) : ℝ := ∑' n, ‖remainder σ x δ A B n‖

def budgetTerm (σ x δ A B : ℝ) (n : ℕ) : ℝ :=
  ‖prefactor σ x‖ * ‖LSeries.term mangoldtCoefficient (verticalPoint σ δ) n‖ *
    stationaryError σ ((n : ℝ) * x) A B

def budget (σ x δ A B : ℝ) : ℝ := ∑' n, budgetTerm σ x δ A B n

theorem mainTerm_zero_off_indices {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x)
    (σ δ : ℝ) {n : ℕ} (hn : n ∉ indices A B x) : mainTerm σ x δ A B n = 0 := by
  rw [mainTerm, main_atom hx, if_neg (fun hh => hn ((index_iff hA hB hx n).mpr hh))]

theorem mainTerm_summable {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) (σ δ : ℝ) :
    Summable (mainTerm σ x δ A B) :=
  summable_of_ne_finset_zero (s := indices A B x) (fun n hn => mainTerm_zero_off_indices hA hB hx σ δ hn)

theorem integralTerm_norm_summable {σ A B x : ℝ} (hσ : 1 < σ) (hA : 0 < A)
    (hAB : A ≤ B) (hx : 0 < x) (δ : ℝ) : Summable (fun n => ‖integralTerm σ x δ A B n‖) := by
  have hh := (ContourSeries.leftContour_series_norm_summable hσ hA hAB hx (σ - 1 / 2) δ).mul_left ‖prefactor σ x‖
  simpa only [integralTerm, mul_assoc, norm_mul] using hh

theorem remainder_norm_summable {σ A B x : ℝ} (hσ : 1 < σ) (hA : 0 < A)
    (hAB : A ≤ B) (hx : 0 < x) (δ : ℝ) : Summable (fun n => ‖remainder σ x δ A B n‖) := by
  have hm : Summable (fun n => ‖mainTerm σ x δ A B n‖) :=
    summable_of_ne_finset_zero (s := indices A B x) (fun n hn => by
      rw [mainTerm_zero_off_indices hA.le (hA.le.trans hAB) hx σ δ hn, norm_zero])
  exact ((integralTerm_norm_summable hσ hA hAB hx δ).add hm).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => norm_sub_le _ _)

theorem left_series_remainder {σ A B x : ℝ} (hσ : 1 < σ) (hA : 0 < A)
    (hAB : A ≤ B) (hx : 0 < x) (δ : ℝ) :
    prefactor σ x * (∫ t in A..B, ContourSeries.kernel (σ - 1 / 2) x t *
      (deriv riemannZeta (verticalPoint σ (δ - t)) / riemannZeta (verticalPoint σ (δ - t)))) +
      (x : ℂ) * twistedPrimeIntervalSum A B x δ = -∑' n, remainder σ x δ A B n := by
  have hi : Summable (integralTerm σ x δ A B) :=
    (integralTerm_norm_summable hσ hA hAB hx δ).of_norm
  have hm := mainTerm_summable hA.le (hA.le.trans hAB) hx σ δ
  have he := hi.tsum_sub hm
  have hmain : (∑' n, mainTerm σ x δ A B n) = (x : ℂ) * twistedPrimeIntervalSum A B x δ :=
    summed_main hA.le (hA.le.trans hAB) hx σ δ
  rw [ContourSeries.leftContour_zetaLogDerivative_eq_series hσ hA hAB hx]
  rw [show (∑' n, remainder σ x δ A B n) = (∑' n, integralTerm σ x δ A B n) -
      ∑' n, mainTerm σ x δ A B n from he, hmain]
  have hint : (∑' n, integralTerm σ x δ A B n) = prefactor σ x *
      ∑' n, LSeries.term mangoldtCoefficient (verticalPoint σ δ) n *
        ContourSeries.kernelIntegral (σ - 1 / 2) ((n : ℝ) * x) A B := by
    simp only [integralTerm, mul_assoc, tsum_mul_left]
  rw [hint]
  ring

theorem left_series_error_le {σ A B x : ℝ} (hσ : 1 < σ) (hA : 0 < A)
    (hAB : A ≤ B) (hx : 0 < x) (δ : ℝ) :
    ‖prefactor σ x * (∫ t in A..B, ContourSeries.kernel (σ - 1 / 2) x t *
      (deriv riemannZeta (verticalPoint σ (δ - t)) / riemannZeta (verticalPoint σ (δ - t)))) +
      (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ errorMass σ x δ A B := by
  rw [left_series_remainder hσ hA hAB hx, norm_neg]
  exact norm_tsum_le_tsum_norm (remainder_norm_summable hσ hA hAB hx δ)

theorem stationary_term_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
    ∀ σ T x δ A B : ℝ, 1 ≤ σ → σ ≤ 2 → T0 ≤ T → 0 < x →
      T / 2 ≤ A → A ≤ B → B ≤ 10 * T → ∀ n : ℕ,
      ‖remainder σ x δ A B n‖ ≤ C * ‖prefactor σ x‖ *
        ‖LSeries.term mangoldtCoefficient (verticalPoint σ δ) n‖ *
          stationaryError σ ((n : ℝ) * x) A B := by
  obtain ⟨C, hC, T0, hT0, hb⟩ := stationary_phase 0 1 (by norm_num)
  refine ⟨C, hC, T0, hT0, ?_⟩
  intro σ T x δ A B hσ hσ2 hT hx hA hAB hB n
  by_cases hn : n = 0
  · subst n
    simp [remainder, integralTerm, mainTerm, LSeries.term_zero]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hh := hb σ T ((n : ℝ) * x) A B hσ hσ2 hT (by positivity) hA hAB hB
    simp only [pow_zero, mul_one, integral_eq_kernel] at hh
    have he : remainder σ x δ A B n =
        (prefactor σ x * LSeries.term mangoldtCoefficient (verticalPoint σ δ) n) *
          (ContourSeries.kernelIntegral (σ - 1 / 2) ((n : ℝ) * x) A B -
            stationaryMain 0 σ ((n : ℝ) * x) A B) := by
      unfold remainder integralTerm mainTerm
      ring
    rw [he, norm_mul, norm_mul]
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ ‖prefactor σ x‖ *
      ‖LSeries.term mangoldtCoefficient (verticalPoint σ δ) n‖ by positivity)
    nlinarith only [hm]

theorem stationaryError_bounds {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (σ r : ℝ) :
    0 ≤ stationaryError σ r A B ∧ stationaryError σ r A B ≤
      B ^ (σ - 1 / 2) + A ^ (σ + 1 / 2) / Real.sqrt A + B ^ (σ + 1 / 2) / Real.sqrt B := by
  unfold stationaryError
  constructor
  · positivity
  · have ha := div_le_div_of_nonneg_left (Real.rpow_nonneg hA.le (σ + 1 / 2))
      (Real.sqrt_pos.mpr hA) (le_add_of_nonneg_left (abs_nonneg (A - 2 * Real.pi * r)))
    have hb := div_le_div_of_nonneg_left (Real.rpow_nonneg hB.le (σ + 1 / 2))
      (Real.sqrt_pos.mpr hB) (le_add_of_nonneg_left (abs_nonneg (B - 2 * Real.pi * r)))
    linarith only [ha, hb]

theorem budget_summable {σ A B : ℝ} (hσ : 1 < σ) (hA : 0 < A) (hB : 0 < B)
    (x δ : ℝ) : Summable (budgetTerm σ x δ A B) := by
  have ht := (verticalTerm_summable (mangoldt_summable hσ) δ).norm
  let M : ℝ := B ^ (σ - 1 / 2) + A ^ (σ + 1 / 2) / Real.sqrt A + B ^ (σ + 1 / 2) / Real.sqrt B
  have hs := ht.mul_left (‖prefactor σ x‖ * M)
  apply hs.of_nonneg_of_le
  · intro n
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (stationaryError_bounds hA hB σ _).1
  · intro n
    have hh := mul_le_mul_of_nonneg_left (stationaryError_bounds hA hB σ ((n : ℝ) * x)).2
      (show 0 ≤ ‖prefactor σ x‖ * ‖LSeries.term mangoldtCoefficient (verticalPoint σ δ) n‖ by positivity)
    convert hh using 1 <;> dsimp [budgetTerm, M] <;> ring

theorem stationary_budget_bound : ∃ C : ℝ, 0 < C ∧ ∃ T0 : ℝ, 4 ≤ T0 ∧
    ∀ σ T x δ A B : ℝ, 1 < σ → σ ≤ 2 → T0 ≤ T → 0 < x →
      T / 2 ≤ A → A ≤ B → B ≤ 10 * T →
      ‖prefactor σ x * (∫ t in A..B, ContourSeries.kernel (σ - 1 / 2) x t *
        (deriv riemannZeta (verticalPoint σ (δ - t)) / riemannZeta (verticalPoint σ (δ - t)))) +
        (x : ℂ) * twistedPrimeIntervalSum A B x δ‖ ≤ C * budget σ x δ A B := by
  obtain ⟨C, hC, T0, hT0, hb⟩ := stationary_term_bound
  refine ⟨C, hC, T0, hT0, ?_⟩
  intro σ T x δ A B hσ hσ2 hT hx hA hAB hB
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := hAp.trans_le hAB
  have hr := remainder_norm_summable hσ hAp hAB hx δ
  have hs := (budget_summable hσ hAp hBp x δ).mul_left C
  have hp (n : ℕ) : ‖remainder σ x δ A B n‖ ≤ C * budgetTerm σ x δ A B n := by
    convert hb σ T x δ A B hσ.le hσ2 hT hx hA hAB hB n using 1 <;> dsimp [budgetTerm] <;> ring
  have hsum := hr.tsum_le_tsum hp hs
  have hbudget : errorMass σ x δ A B ≤ C * budget σ x δ A B := by
    simpa only [errorMass, budget, tsum_mul_left] using hsum
  exact (left_series_error_le hσ hAp hAB hx δ).trans hbudget

end HardyNearZeros.TwistedZerosStationarySeries
end
end

/-! ## HardyNearZeros.TwistedZerosStationaryAmplitudes -/
section




/-! Uniform real-power factors in the stationary error at sigma=1+1/log T.
The original lower bound on x controls the negative prefactor exponent. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosStationaryAmplitudes
open TwistedZerosStationaryMain

theorem height_small_power {T v : ℝ} (hT : 1000 ≤ T) (hv : 0 < v) (hvT : v ≤ 10 * T) :
    v ^ (1 / Real.log T) ≤ Real.exp 2 := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hh := Real.log_le_log hv (show v ≤ T ^ 2 by nlinarith)
  rw [Real.log_pow] at hh
  rw [Real.rpow_def_of_pos hv]
  apply Real.exp_le_exp.mpr
  have he : Real.log v * (1 / Real.log T) = Real.log v / Real.log T := by ring
  rw [he]
  exact (div_le_iff₀ hlog).mpr (by simpa only [Nat.cast_ofNat] using hh)

theorem inverse_small_power {T x : ℝ} (hT : 1000 ≤ T) (hx : 1 / (50 * T) ≤ x) :
    x ^ (-1 / Real.log T) ≤ Real.exp 2 := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hbase : 1 / T ^ 2 ≤ x :=
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < 50 * T)
      (by nlinarith : 50 * T ≤ T ^ 2)).trans hx
  have hx0 : 0 < x := (by positivity : 0 < 1 / T ^ 2).trans_le hbase
  have hh := Real.log_le_log (show 0 < 1 / T ^ 2 by positivity) hbase
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (pow_ne_zero 2 hT0.ne'), Real.log_one, Real.log_pow] at hh
  norm_num at hh
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  have he : Real.log x * (-1 / Real.log T) = -Real.log x / Real.log T := by ring
  rw [he]
  exact (div_le_iff₀ hlog).mpr (by linarith)

theorem prefactor_norm {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    ‖prefactor σ x‖ = x ^ (1 - σ) / (2 * Real.pi) := by
  have hp : 0 ≤ x ^ (1 - σ) := Real.rpow_nonneg hx.le _
  simp [prefactor, norm_mul, norm_div, Complex.norm_exp, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_pos Real.pi_pos]

theorem paper_prefactor_le {T x : ℝ} (hT : 1000 ≤ T) (hx : 1 / (50 * T) ≤ x) :
    ‖prefactor (paperVerticalRealPart T) x‖ ≤ Real.exp 2 := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  rw [prefactor_norm hx0]
  have he : 1 - paperVerticalRealPart T = -1 / Real.log T := by unfold paperVerticalRealPart; ring
  rw [he]
  exact (div_le_self (Real.rpow_nonneg hx0.le _) (by linarith [Real.pi_gt_three])).trans (inverse_small_power hT hx)

theorem half_power {T v : ℝ} (hT : 1000 ≤ T) (hv : 0 < v) (hvT : v ≤ 10 * T) :
    v ^ (paperVerticalRealPart T - 1 / 2) ≤ 4 * Real.exp 2 * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have hh := height_small_power hT hv hvT
  have hroot : Real.sqrt v ≤ 4 * Real.sqrt T := by
    have hs := Real.sqrt_le_sqrt (hvT.trans (show 10 * T ≤ 16 * T by linarith))
    have h16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hs
  have he : paperVerticalRealPart T - 1 / 2 = (1 / 2 : ℝ) + 1 / Real.log T := by unfold paperVerticalRealPart; ring
  rw [he, Real.rpow_add hv, ← Real.sqrt_eq_rpow]
  have hm := mul_le_mul hroot hh (Real.rpow_nonneg hv.le _) (by positivity : 0 ≤ 4 * Real.sqrt T)
  nlinarith only [hm]

theorem three_halves_power {T v : ℝ} (hT : 1000 ≤ T) (hv : 0 < v) (hvT : v ≤ 10 * T) :
    v ^ (paperVerticalRealPart T + 1 / 2) ≤ 40 * Real.exp 2 * T * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have he : paperVerticalRealPart T + 1 / 2 = 1 + (paperVerticalRealPart T - 1 / 2) := by ring
  rw [he, Real.rpow_add hv, Real.rpow_one]
  have hm := mul_le_mul hvT (half_power hT hv hvT) (Real.rpow_nonneg hv.le _)
    (show 0 ≤ 10 * T by positivity)
  nlinarith only [hm]

end HardyNearZeros.TwistedZerosStationaryAmplitudes
end
end

/-! ## HardyNearZeros.TwistedZerosContourWeight -/
section




/-! The literal chi weight on the full, slightly enlarged contour strip.
The lower bound on x in Z2 is essential on the negative-real-part edge.
Only the registered chi Stirling estimate C03 is used. -/
noncomputable section
namespace HardyNearZeros.TwistedZerosContourWeight
open TwistedZerosWeight TwistedZerosGoodContour

theorem strip_bounds {T σ : ℝ} (hT : 1000 ≤ T)
    (hlo : leftAbscissa T ≤ σ) (hhi : σ ≤ paperVerticalRealPart T) :
    |σ| ≤ 2 ∧ 0 ≤ σ + 1 / Real.log T := by
  have hlog : 1 ≤ Real.log T :=
    LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hh : 0 ≤ 1 / Real.log T := by positivity
  have hh1 : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hlog
  dsimp [leftAbscissa, paperVerticalRealPart] at hlo hhi
  rw [neg_div] at hlo
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem width_le {T : ℝ} (hT : 1000 ≤ T) :
    paperVerticalRealPart T - leftAbscissa T ≤ 3 := by
  have hlog : 1 ≤ Real.log T :=
    LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hh : 1 / Real.log T ≤ 1 := (div_le_one (by linarith)).mpr hlog
  dsimp [leftAbscissa, paperVerticalRealPart]
  rw [neg_div]
  linarith

theorem amplitude_le {T b x σ : ℝ} (hT : 1000 ≤ T) (hb : 0 < b)
    (hbT : b ≤ 10 * T) (hx : 1 / (50 * T) ≤ x) (hxb : x ≤ b)
    (hσ : leftAbscissa T ≤ σ) :
    b ^ (1 / 2 - σ) * x ^ σ ≤ Real.exp 2 * Real.exp 2 * Real.sqrt b := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hh : 0 ≤ σ + 1 / Real.log T := by
    dsimp [leftAbscissa] at hσ
    rw [neg_div] at hσ
    linarith
  have ha := TwistedZerosChiBounds.amplitude_le hb hx0 hxb hh
  have hbpow := TwistedZerosStationaryAmplitudes.height_small_power hT hb hbT
  have hxpow := TwistedZerosStationaryAmplitudes.inverse_small_power hT hx
  have he : b ^ (1 / 2 - σ) * x ^ σ =
      (b ^ (1 / 2 - (σ + 1 / Real.log T)) * x ^ (σ + 1 / Real.log T)) *
        (b ^ (1 / Real.log T) * x ^ (-1 / Real.log T)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hb, ← Real.rpow_add hx0]
    congr 1 <;> congr 1 <;> ring
  rw [he]
  have hm := mul_le_mul hbpow hxpow (Real.rpow_nonneg hx0.le _)
    (Real.exp_pos 2).le
  have hn := mul_le_mul ha hm
    (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hx0.le _))
    (Real.sqrt_nonneg b)
  nlinarith only [hn]

theorem exists_weight_bound : ∃ C : ℝ, 0 < C ∧ ∀ T x δ : ℝ, ∀ z : ℂ,
    1000 ≤ T → 1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    leftAbscissa T ≤ z.re → z.re ≤ paperVerticalRealPart T →
    T / 3 ≤ z.im → z.im ≤ 11 * T →
      ‖weight x δ z‖ ≤ C * Real.sqrt T := by
  obtain ⟨C, hC, hb⟩ := TwistedZerosChiBounds.chi_bound
  refine ⟨4 * C * Real.exp 2 * Real.exp 2, by positivity, ?_⟩
  intro T x δ z hT hx hxT hδ hlo hhi hzlo hzhi
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T :=
    LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hd1
  let t : ℝ := z.im + δ
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := by linarith
  have htT : t ≤ 12 * T := by dsimp [t]; linarith
  have hxb : x ≤ t / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
    dsimp [t]
    nlinarith only [hh, hxT, hzlo, hdlo, hT]
  have hbT : t / (2 * Real.pi) ≤ 10 * T := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [Real.pi_gt_three]
  have hpoint : z + (δ : ℂ) * Complex.I = (z.re : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [t]
  have hchi := hb z.re t (strip_bounds hT hlo hhi).1 ht
  have hamp := amplitude_le hT (by positivity : 0 < t / (2 * Real.pi)) hbT hx hxb hlo
  have hroot : Real.sqrt (t / (2 * Real.pi)) ≤ 4 * Real.sqrt T := by
    have hdiv : t / (2 * Real.pi) ≤ t := div_le_self ht0.le (by linarith [Real.pi_gt_three])
    have hh := Real.sqrt_le_sqrt (hdiv.trans (htT.trans (by linarith : 12 * T ≤ 16 * T)))
    have h16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hh
  unfold weight
  rw [norm_mul, hpoint, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have h1 := mul_le_mul_of_nonneg_right hchi (Real.rpow_nonneg hx0.le z.re)
  have h2 := mul_le_mul_of_nonneg_left hamp hC.le
  have h3 := mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ C * Real.exp 2 * Real.exp 2 by positivity)
  nlinarith only [h1, h2, h3]

end HardyNearZeros.TwistedZerosContourWeight
end
end

/-! ## HardyNearZeros.TwistedZerosChiMain -/
section


/-! Exact phase identification and uniform absolute error for the literal
chi weight and the registered C03 main term. The main-term size is pure. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.TwistedZerosChiMain
open TwistedZerosWeight TwistedZerosGoodContour

def mainWeight (σ x t : ℝ) : ℂ :=
  ClassicalInputs.chiMain σ t * (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)

def mainWeightConstant : ℝ := 4 * Real.exp 2 * Real.exp 2

theorem mainWeight_norm {x : ℝ} (hx : 0 < x) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖mainWeight σ x t‖ = (t / (2 * Real.pi)) ^ (1 / 2 - σ) * x ^ σ := by
  rw [mainWeight, norm_mul, TwistedZerosChiBounds.chiMain_norm σ t ht,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem mainWeight_eq_kernel {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (σ : ℝ) :
    mainWeight σ x t = Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
      (x : ℂ) ^ (σ : ℂ) * ContourSeries.kernel (1 / 2 - σ) x t := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow : (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (x : ℂ) ^ (σ : ℂ) * Complex.exp (Complex.log (x : ℂ) * ((t : ℂ) * Complex.I)) := by
    rw [Complex.cpow_add _ _ hxC, Complex.cpow_def_of_ne_zero hxC ((t : ℂ) * Complex.I)]
  have hfrac : t / (2 * Real.pi * x * Real.exp 1) = (t / (2 * Real.pi * Real.exp 1)) / x := by
    field_simp
  have hlog : Real.log (t / (2 * Real.pi * x * Real.exp 1)) =
      Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.log x := by
    rw [hfrac, Real.log_div (by positivity : t / (2 * Real.pi * Real.exp 1) ≠ 0) hx.ne']
  have he : Complex.exp (-Complex.I * (t : ℂ) *
        (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
      Complex.exp (Complex.log (x : ℂ) * ((t : ℂ) * Complex.I)) =
        Complex.exp (-Complex.I * (t : ℂ) *
          (Real.log (t / (2 * Real.pi * x * Real.exp 1)) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hlog, ← Complex.ofReal_log hx.le]
    push_cast
    ring
  unfold mainWeight ClassicalInputs.chiMain ContourSeries.kernel
  rw [hpow]
  calc
    _ = (Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) * (x : ℂ) ^ (σ : ℂ)) *
        ((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) *
        (Complex.exp (-Complex.I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
          Complex.exp (Complex.log (x : ℂ) * ((t : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [he]; ring

theorem mainWeight_continuousAt {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (σ : ℝ) :
    ContinuousAt (mainWeight σ x) t := by
  have hc : ContinuousAt (fun u : ℝ => Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) *
      (x : ℂ) ^ (σ : ℂ) * ContourSeries.kernel (1 / 2 - σ) x u) t :=
    continuousAt_const.mul (ContourSeries.kernel_continuousAt hx ht _)
  apply hc.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  exact mainWeight_eq_kernel hx hu σ

theorem height_geometry {T x δ y : ℝ} (hT : 1000 ≤ T) (hx : 1 / (50 * T) ≤ x)
    (hxT : x ≤ T / 50) (hδ : |δ| ≤ 1 / Real.log T) (hylo : T / 3 ≤ y) (hyhi : y ≤ 11 * T) :
    T / 4 ≤ y + δ ∧ 1 ≤ y + δ ∧ x ≤ (y + δ) / (2 * Real.pi) ∧
      (y + δ) / (2 * Real.pi) ≤ 10 * T ∧
        Real.sqrt ((y + δ) / (2 * Real.pi)) ≤ 4 * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  have hlog : 1 ≤ Real.log T := LandauEndpointCorrection.log_height_ge_one (by linarith)
  have hd1 : |δ| ≤ 1 := hδ.trans ((div_le_one (by linarith)).mpr hlog)
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hd1
  have ht : 1 ≤ y + δ := by linarith
  have htT : y + δ ≤ 12 * T := by linarith
  refine ⟨by linarith, ht, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 2 * x by positivity)
    nlinarith only [hh, hxT, hylo, hdlo, hT]
  · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [Real.pi_gt_three]
  · have hdiv : (y + δ) / (2 * Real.pi) ≤ y + δ :=
      div_le_self (by linarith) (by linarith [Real.pi_gt_three])
    have hh := Real.sqrt_le_sqrt (hdiv.trans (htT.trans (by linarith : 12 * T ≤ 16 * T)))
    have h16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hh

theorem mainWeight_bound {T x δ σ y : ℝ} (hT : 1000 ≤ T) (hx : 1 / (50 * T) ≤ x)
    (hxT : x ≤ T / 50) (hδ : |δ| ≤ 1 / Real.log T) (hσ : leftAbscissa T ≤ σ)
    (hylo : T / 3 ≤ y) (hyhi : y ≤ 11 * T) :
    ‖mainWeight σ x (y + δ)‖ ≤ mainWeightConstant * Real.sqrt T := by
  obtain ⟨htlo, ht, hxb, hbT, hroot⟩ := height_geometry hT hx hxT hδ hylo hyhi
  have hx0 : 0 < x := (by positivity : 0 < 1 / (50 * T)).trans_le hx
  rw [mainWeight_norm hx0 σ (by linarith)]
  have hamp := TwistedZerosContourWeight.amplitude_le hT
    (by positivity : 0 < (y + δ) / (2 * Real.pi)) hbT hx hxb hσ
  have hm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ Real.exp 2 * Real.exp 2 by positivity)
  unfold mainWeightConstant
  exact hamp.trans (by nlinarith only [hm])

theorem exists_weight_error : ∃ E : ℝ, 0 < E ∧ ∀ T x δ : ℝ, ∀ z : ℂ,
    1000 ≤ T → 1 / (50 * T) ≤ x → x ≤ T / 50 → |δ| ≤ 1 / Real.log T →
    leftAbscissa T ≤ z.re → z.re ≤ paperVerticalRealPart T → T / 3 ≤ z.im → z.im ≤ 11 * T →
      ‖weight x δ z - mainWeight z.re x (z.im + δ)‖ ≤ E * Real.sqrt T / T := by
  obtain ⟨C, hC, hb⟩ := ClassicalInputs.chi_stirling
  refine ⟨4 * C * mainWeightConstant, by unfold mainWeightConstant; positivity, ?_⟩
  intro T x δ z hT hx hxT hδ hlo hhi hylo hyhi
  have hT0 : 0 < T := by linarith
  obtain ⟨htlo, ht, hxb, hbT, hroot⟩ := height_geometry hT hx hxT hδ hylo hyhi
  have ht0 : 0 < z.im + δ := by linarith
  have hmain : ClassicalInputs.chiMain z.re (z.im + δ) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [TwistedZerosChiBounds.chiMain_norm _ _ ht0.le]
    positivity
  have hpoint : z + (δ : ℂ) * Complex.I = (z.re : ℂ) + ((z.im + δ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have he : weight x δ z - mainWeight z.re x (z.im + δ) =
      (chiStandard ((z.re : ℂ) + ((z.im + δ : ℝ) : ℂ) * Complex.I) /
        ClassicalInputs.chiMain z.re (z.im + δ) - 1) * mainWeight z.re x (z.im + δ) := by
    unfold weight mainWeight
    rw [hpoint]
    field_simp [hmain]
  have hc := hb z.re (z.im + δ) (TwistedZerosContourWeight.strip_bounds hT hlo hhi).1 ht
  have hm := mainWeight_bound hT hx hxT hδ hlo hylo hyhi
  have hd : C / (z.im + δ) ≤ 4 * C / T := by
    have hh := div_le_div_of_nonneg_left hC.le (by positivity : 0 < T / 4) htlo
    convert hh using 1
    ring
  rw [he, norm_mul]
  have hh := mul_le_mul (hc.trans hd) hm (norm_nonneg _) (by positivity : 0 ≤ 4 * C / T)
  exact hh.trans_eq (by ring)

end HardyNearZeros.TwistedZerosChiMain
end
end

/-! ## HardyNearZeros.TwistedZerosHorizontal -/
section


/-! Bounds for both horizontal sides of the actual weighted zeta contour.
These are the literal contour integrals, before any chi asymptotic expansion. -/
noncomputable section
open MeasureTheory
namespace HardyNearZeros.TwistedZerosHorizontal
open TwistedZerosWeight TwistedZerosGoodContour
open HardySupport.RectangleKernel

def horizontal (T x δ y : ℝ) : ℂ :=
  ∫ σ in leftAbscissa T..paperVerticalRealPart T,
    integrand x δ ((σ : ℂ) + (y : ℂ) * Complex.I)

def verticalContribution (T x δ A B : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ((∫ t in A..B, integrand x δ ((paperVerticalRealPart T : ℂ) + (t : ℂ) * Complex.I)) -
      ∫ t in A..B, integrand x δ ((leftAbscissa T : ℂ) + (t : ℂ) * Complex.I))

theorem normalized_decomposition (T x δ A B : ℝ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        boundaryIntegral (integrand x δ) (leftAbscissa T) (paperVerticalRealPart T) A B =
      verticalContribution T x δ A B +
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * (horizontal T x δ A - horizontal T x δ B) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold boundaryIntegral horizontal verticalContribution
  field_simp [hp, Complex.I_ne_zero]
  ring

theorem normalizer_norm_le_one : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ ≤ 1 := by
  simp only [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  exact (inv_le_one₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])

theorem integral_bound {C D T x δ y : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : 1000 ≤ T) (hylo : T / 3 ≤ y) (hyhi : y ≤ 11 * T)
    (hweight : ∀ z : ℂ, leftAbscissa T ≤ z.re → z.re ≤ paperVerticalRealPart T →
      T / 3 ≤ z.im → z.im ≤ 11 * T → ‖weight x δ z‖ ≤ C * Real.sqrt T)
    (hlog : ∀ σ : ℝ, |σ| ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D * (Real.log T) ^ 2) :
    ‖horizontal T x δ y‖ ≤ 3 * C * D * Real.sqrt T * (Real.log T) ^ 2 := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hab := (abscissae hlogT).2.2
  have hb : ∀ σ ∈ Set.uIoc (leftAbscissa T) (paperVerticalRealPart T),
      ‖integrand x δ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * D * Real.sqrt T * (Real.log T) ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le hab] at hσ
    have hs := (TwistedZerosContourWeight.strip_bounds hT hσ.1.le hσ.2).1
    have hw := hweight ((σ : ℂ) + (y : ℂ) * Complex.I)
      (by simpa using hσ.1.le) (by simpa using hσ.2)
      (by simpa using hylo) (by simpa using hyhi)
    have hd := hlog σ hs
    rw [integrand, norm_mul]
    have hm := mul_le_mul hw hd (norm_nonneg _) (by positivity : 0 ≤ C * Real.sqrt T)
    nlinarith only [hm]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  have hw := mul_le_mul_of_nonneg_left (TwistedZerosContourWeight.width_le hT)
    (show 0 ≤ C * D * Real.sqrt T * (Real.log T) ^ 2 by positivity)
  exact hh.trans (by nlinarith only [hw])

theorem exists_horizontal_bound : ∃ K : ℝ, 0 < K ∧ ∀ D T x δ y : ℝ,
    0 ≤ D → 1000 ≤ T → 1 / (50 * T) ≤ x → x ≤ T / 50 →
    |δ| ≤ 1 / Real.log T → T / 3 ≤ y → y ≤ 11 * T →
    (∀ σ : ℝ, |σ| ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D * (Real.log T) ^ 2) →
    ‖horizontal T x δ y‖ ≤ K * D * Real.sqrt T * (Real.log T) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := TwistedZerosContourWeight.exists_weight_bound
  refine ⟨3 * C, by positivity, ?_⟩
  intro D T x δ y hD hT hx hxT hδ hylo hyhi hlog
  exact integral_bound hC.le hD hT hylo hyhi
    (fun z => hb T x δ z hT hx hxT hδ) hlog

theorem contour_error_bound {K T x δ A B : ℝ}
    (hA : ‖horizontal T x δ A‖ ≤ K * Real.sqrt T * (Real.log T) ^ 2)
    (hB : ‖horizontal T x δ B‖ ≤ K * Real.sqrt T * (Real.log T) ^ 2) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        boundaryIntegral (integrand x δ) (leftAbscissa T) (paperVerticalRealPart T) A B -
      verticalContribution T x δ A B‖ ≤ 2 * K * Real.sqrt T * (Real.log T) ^ 2 := by
  rw [normalized_decomposition, add_sub_cancel_left, norm_mul]
  have hm := mul_le_mul_of_nonneg_right normalizer_norm_le_one
    (norm_nonneg (horizontal T x δ A - horizontal T x δ B))
  have hs := norm_sub_le (horizontal T x δ A) (horizontal T x δ B)
  nlinarith only [hm, hs, hA, hB]

end HardyNearZeros.TwistedZerosHorizontal
end
end
