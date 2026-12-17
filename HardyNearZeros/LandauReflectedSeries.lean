import HardyNearZeros.ZetaReflectionBound
import HardySupport.GammaRightHalfPlane
import HardySupport.LandauTangent
import HardySupport.LogarithmicHeight
import HardyNearZeros.GammaVerticalConsequences
import HardyNearZeros.ZetaRegularParts
import HardySupport.RectangleKernel
import HardyNearZeros.LandauRegularMass

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.LandauLeftCorrection -/
section




/-! The functional-equation correction on the actual Landau left line,
with its logarithmic main term and an explicit integrable error. -/
noncomputable section
namespace HardyNearZeros.LandauLeftCorrection
open Set MeasureTheory

def reflected (t : ℝ) : ℂ := 2 - (t : ℂ) * Complex.I

theorem reflected_norm {t : ℝ} (ht : 0 ≤ t) : t ≤ ‖reflected t‖ := by
  have hh := Complex.abs_im_le_norm (reflected t)
  simpa [reflected, abs_of_nonneg ht] using hh

theorem log_approx {t : ℝ} (ht : 0 < t) :
    ‖Complex.log (reflected t) - ((Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)‖ ≤ 2 / t := by
  let f : ℝ → ℂ := fun u => Complex.log ((u : ℂ) - (t : ℂ) * Complex.I)
  have hd : ∀ u ∈ Icc (0 : ℝ) 2,
      HasDerivWithinAt f (((u : ℂ) - (t : ℂ) * Complex.I)⁻¹) (Icc 0 2) u := by
    intro u _
    have hs : (u : ℂ) - (t : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp; linarith)
    simpa only [one_div, id_eq, Complex.ofReal_one, one_mul, one_div] using
      (((hasDerivAt_id u).ofReal_comp.sub_const ((t : ℂ) * Complex.I)).clog_real hs).hasDerivWithinAt
  have hb : ∀ u ∈ Ico (0 : ℝ) 2, ‖((u : ℂ) - (t : ℂ) * Complex.I)⁻¹‖ ≤ 1 / t := by
    intro u _
    have hn : t ≤ ‖(u : ℂ) - (t : ℂ) * Complex.I‖ := by
      have hh := Complex.abs_im_le_norm ((u : ℂ) - (t : ℂ) * Complex.I)
      simpa [abs_of_pos ht] using hh
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le ht hn
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 2 (by constructor <;> norm_num)
  have hz : Complex.log (-(t : ℂ) * Complex.I) =
      (Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
    rw [show -(t : ℂ) * Complex.I = (t : ℂ) * (-Complex.I) by ring,
      Complex.log_ofReal_mul ht (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    ring
  have hf0 : f 0 = (Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
    dsimp [f]
    rw [zero_sub, ← neg_mul, hz]
  have hf2 : f 2 = Complex.log (reflected t) := by norm_num [f, reflected]
  rw [hf0, hf2] at hh
  exact hh.trans_eq (by ring)

theorem digamma_error {t : ℝ} (ht : 4 ≤ t) :
    ‖logDeriv Complex.Gamma (reflected t) -
      ((Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)‖ ≤ 4 / t := by
  have ht0 : 0 < t := by linarith
  have hn := reflected_norm ht0.le
  have hΓ := HardySupport.GammaRightHalfPlane.stirling
    (w := reflected t) (by norm_num [reflected]) (by linarith)
  have herror : 3 / ‖reflected t‖ ^ 2 ≤ 3 / (4 * t) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hhalf : ‖(1 : ℂ) / (2 * reflected t)‖ ≤ 1 / (2 * t) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have htri := norm_sub_le_norm_sub_add_norm_sub (logDeriv Complex.Gamma (reflected t))
    (Complex.log (reflected t)) ((Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)
  have hh := norm_sub_le (logDeriv Complex.Gamma (reflected t) - Complex.log (reflected t) +
    1 / (2 * reflected t)) (1 / (2 * reflected t))
  rw [add_sub_cancel_right] at hh
  have hl := log_approx ht0
  have he := hΓ.trans herror
  have hc : 3 / (4 * t) + 1 / (2 * t) + 2 / t ≤ 4 / t := by
    field_simp
    linarith
  linarith

theorem correction_error {t : ℝ} (ht : 4 ≤ t) :
    ‖ZetaReflectionBound.correction (reflected t) +
      (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ 5 / t := by
  have ht0 : 0 < t := by linarith
  have hreal : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
    Real.log_div ht0.ne' (by positivity)
  have he : ZetaReflectionBound.correction (reflected t) +
      (Real.log (t / (2 * Real.pi)) : ℂ) =
      -(logDeriv Complex.Gamma (reflected t) -
        ((Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)) +
      (Real.pi / 2 : ℂ) * (Complex.tan ((Real.pi : ℂ) * reflected t / 2) + Complex.I) := by
    unfold ZetaReflectionBound.correction
    rw [hreal, Complex.ofReal_sub, Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)]
    push_cast
    ring
  rw [he]
  have hh := (norm_add_le
    (-(logDeriv Complex.Gamma (reflected t) -
      ((Real.log t : ℂ) - (Real.pi / 2 : ℂ) * Complex.I)))
    ((Real.pi / 2 : ℂ) * (Complex.tan ((Real.pi : ℂ) * reflected t / 2) + Complex.I))).trans
    (add_le_add (by simpa only [norm_neg] using digamma_error ht)
      (HardySupport.LandauTangent.scaled_tangent_bound ht0))
  exact hh.trans_eq (by ring)

end HardyNearZeros.LandauLeftCorrection
end
end

/-! ## HardyNearZeros.LandauLogarithmicHeight -/
section



/-! A height for the sharp Landau horizontal estimate. The total
logarithmic distance cost, with actual zero multiplicities, is O(log T).
No global zero count, RH, or Landau formula is assumed. -/
noncomputable section
namespace HardyNearZeros.LandauLogarithmicHeight
open Set MeasureTheory

def zeros (T : ℝ) : Finset ℂ :=
  ZetaLocalZeroCount.zeros (T - 1 / 2) ∪ ZetaLocalZeroCount.zeros (T + 1 / 2)

def multiplicity (ρ : ℂ) : ℝ := (analyticOrderAt riemannZeta ρ).toNat

theorem ordinate_bound {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zeros T) : |ρ.im - T| ≤ 1 := by
  rcases Finset.mem_union.mp hρ with hm | hm
  · have hh := (ZetaLocalZeroCount.mem_zeros (T - 1 / 2) ρ).mp hm
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh.2.2.1).1], by linarith [(abs_le.mp hh.2.2.1).2]⟩
  · have hh := (ZetaLocalZeroCount.mem_zeros (T + 1 / 2) ρ).mp hm
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh.2.2.1).1], by linarith [(abs_le.mp hh.2.2.1).2]⟩

theorem local_subset {T t : ℝ} (ht : |t - T| ≤ 1 / 2) :
    ZetaLocalZeroCount.zeros t ⊆ zeros T := by
  intro ρ hρ
  obtain ⟨hr, hr1, him, hz⟩ := (ZetaLocalZeroCount.mem_zeros t ρ).mp hρ
  have hit := abs_le.mp him
  have htt := abs_le.mp ht
  apply Finset.mem_union.mpr
  by_cases hlo : ρ.im ≤ T
  · left
    apply (ZetaLocalZeroCount.mem_zeros _ ρ).mpr
    exact ⟨hr, hr1, abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩
  · right
    apply (ZetaLocalZeroCount.mem_zeros _ ρ).mpr
    exact ⟨hr, hr1, abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩

theorem shifted_log_bound {T t : ℝ} (hT : 5 ≤ T) (ht : |t - T| ≤ 1 / 2) :
    4 ≤ t ∧ Real.log |t| ≤ 2 * Real.log T := by
  have hh := abs_le.mp ht
  have ht0 : 0 < t := by linarith
  refine ⟨by linarith, ?_⟩
  rw [abs_of_pos ht0]
  have hl := Real.log_le_log ht0 (show t ≤ T ^ 2 by nlinarith)
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

theorem exists_count_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    (∑ ρ ∈ zeros T, multiplicity ρ) ≤ C * Real.log T := by
  obtain ⟨C, hC, hcount⟩ := ZetaLocalZeroCount.exists_local_multiplicity_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro T hT
  have hp := shifted_log_bound hT (t := T + 1 / 2) (by norm_num)
  have hn := shifted_log_bound hT (t := T - 1 / 2) (by norm_num)
  have hcp := hcount (T + 1 / 2) (by rw [abs_of_pos (by linarith)]; exact hp.1)
  have hcn := hcount (T - 1 / 2) (by rw [abs_of_pos (by linarith)]; exact hn.1)
  have hsum : (∑ ρ ∈ zeros T, multiplicity ρ) ≤
      (∑ ρ ∈ ZetaLocalZeroCount.zeros (T - 1 / 2), multiplicity ρ) +
        ∑ ρ ∈ ZetaLocalZeroCount.zeros (T + 1 / 2), multiplicity ρ := by
    have he := Finset.sum_union_inter (s₁ := ZetaLocalZeroCount.zeros (T - 1 / 2))
      (s₂ := ZetaLocalZeroCount.zeros (T + 1 / 2)) (f := multiplicity)
    have hn : 0 ≤ ∑ ρ ∈ ZetaLocalZeroCount.zeros (T - 1 / 2) ∩
        ZetaLocalZeroCount.zeros (T + 1 / 2), multiplicity ρ :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp only [zeros]
    linarith
  have hcn' : (∑ ρ ∈ ZetaLocalZeroCount.zeros (T - 1 / 2), multiplicity ρ) ≤ C * Real.log |T - 1 / 2| := by
    simpa only [multiplicity, Nat.cast_sum] using hcn
  have hcp' : (∑ ρ ∈ ZetaLocalZeroCount.zeros (T + 1 / 2), multiplicity ρ) ≤ C * Real.log |T + 1 / 2| := by
    simpa only [multiplicity, Nat.cast_sum] using hcp
  have hpm := mul_le_mul_of_nonneg_left hp.2 hC.le
  have hnm := mul_le_mul_of_nonneg_left hn.2 hC.le
  nlinarith

theorem exists_height : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ ρ ∈ zeros T, t ≠ ρ.im) ∧
      (∑ ρ ∈ zeros T, multiplicity ρ * HardySupport.LogarithmicHeight.cost (t - ρ.im)) ≤
        C * Real.log T := by
  obtain ⟨C, hC, hcount⟩ := exists_count_bound
  refine ⟨HardySupport.LogarithmicHeight.constant * C,
    mul_pos HardySupport.LogarithmicHeight.constant_pos hC, ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hcost⟩ := HardySupport.LogarithmicHeight.exists_weighted_height
    (zeros T) Complex.im multiplicity T (fun _ _ => Nat.cast_nonneg _) (fun _ hρ => ordinate_bound hρ)
  refine ⟨t, ht, hne, hcost.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hcount T hT) HardySupport.LogarithmicHeight.constant_pos.le).trans_eq (by ring)

end HardyNearZeros.LandauLogarithmicHeight
end
end

/-! ## HardyNearZeros.LandauHorizontalBounds -/
section





/-! A horizontal L1 logarithmic-derivative estimate at a selected height.
This retains one logarithm of T, as required by the Landau--Gonek error.
No GRH or admitted classical input occurs in the proof. -/
noncomputable section
namespace HardyNearZeros.LandauHorizontalBounds
open Set MeasureTheory
open HardySupport.HorizontalPoleIntegral
open LandauLogarithmicHeight

theorem nonvanishing {T t : ℝ} (hT : 5 ≤ T) (ht : |t - T| ≤ 1 / 2)
    (hne : ∀ ρ ∈ zeros T, t ≠ ρ.im) (σ : ℝ) : riemannZeta (point σ t) ≠ 0 := by
  intro hz
  have ht0 : 0 < t := by linarith [(abs_le.mp ht).1]
  have him : (point σ t).im = t := by simp [point]
  have hs := ZetaStripNonvanishing.zero_in_open_strip hz (by rw [him]; exact ht0.ne')
  have hmem : point σ t ∈ ZetaLocalZeroCount.zeros t :=
    (ZetaLocalZeroCount.mem_zeros t _).mpr ⟨hs.1.le, hs.2.le, by rw [him]; norm_num, hz⟩
  exact hne _ (local_subset ht hmem) him.symm

theorem logDerivative_continuous {t : ℝ} (ht : 0 < t)
    (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) :
    Continuous (fun σ : ℝ => logDeriv riemannZeta (point σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro σ
  have hs1 : point σ t ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    norm_num [point] at hi
    linarith
  have hL : AnalyticAt ℂ riemannZeta (point σ t) := by
    apply DifferentiableOn.analyticAt (s := {s : ℂ | s ≠ 1})
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_ne.mem_nhds hs1
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) (point σ t) := hL.deriv.div hL (hne σ)
  exact hlog.continuousAt.comp (f := fun u : ℝ => point u t) (by unfold point; fun_prop)

theorem logNorm_continuous {t : ℝ} (ht : 0 < t)
    (hne : ∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) :
    Continuous (fun σ : ℝ => ‖logDeriv riemannZeta (point σ t)‖) :=
  (logDerivative_continuous ht hne).norm

theorem pole_sum_continuous (S : Finset ℂ) (t : ℝ) (hne : ∀ ρ ∈ S, t ≠ ρ.im) :
    Continuous (fun σ : ℝ => ∑ ρ ∈ S, LandauLogarithmicHeight.multiplicity ρ * ‖(point σ t - ρ)⁻¹‖) := by
  apply continuous_finset_sum
  intro ρ hρ
  exact continuous_const.mul (pole_norm_continuous t ρ (hne ρ hρ))

theorem pole_sum_integral_bound {T t : ℝ} (ht : |t - T| ≤ 1 / 2)
    (hne : ∀ ρ ∈ zeros T, t ≠ ρ.im) :
    (∫ σ in (-1 : ℝ)..2, ∑ ρ ∈ ZetaLocalZeroCount.zeros t,
      LandauLogarithmicHeight.multiplicity ρ * ‖(point σ t - ρ)⁻¹‖) ≤
        4 * (Real.log 4 * (∑ ρ ∈ zeros T, LandauLogarithmicHeight.multiplicity ρ) +
          ∑ ρ ∈ zeros T, LandauLogarithmicHeight.multiplicity ρ * HardySupport.LogarithmicHeight.cost (t - ρ.im)) := by
  have hsub := local_subset ht
  rw [intervalIntegral.integral_finset_sum (fun ρ hρ =>
    ((pole_norm_continuous t ρ (hne ρ (hsub hρ))).intervalIntegrable (-1) 2).const_mul _)]
  have hlocal : (∑ ρ ∈ ZetaLocalZeroCount.zeros t,
      ∫ σ in (-1 : ℝ)..2, LandauLogarithmicHeight.multiplicity ρ * ‖(point σ t - ρ)⁻¹‖) ≤
      ∑ ρ ∈ ZetaLocalZeroCount.zeros t, 4 * LandauLogarithmicHeight.multiplicity ρ *
        (Real.log 4 + HardySupport.LogarithmicHeight.cost (t - ρ.im)) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨hr, hr1, him, _⟩ := (ZetaLocalZeroCount.mem_zeros t ρ).mp hρ
    have hi : |t - ρ.im| ≤ 2 := by rw [abs_sub_comm]; linarith
    have hh := integral_bound (a := -1) (b := 2) (by norm_num) (by norm_num) le_rfl hr hr1
      (hne ρ (hsub hρ)) hi
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by
      unfold LandauLogarithmicHeight.multiplicity
      ring)
  have hsup := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun ρ =>
    4 * LandauLogarithmicHeight.multiplicity ρ * (Real.log 4 + HardySupport.LogarithmicHeight.cost (t - ρ.im))) (by
      intro ρ _ _
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (add_nonneg (Real.log_nonneg (by norm_num)) (HardySupport.LogarithmicHeight.cost_nonneg _)))
  apply hlocal.trans (hsup.trans_eq ?_)
  calc
    _ = ∑ ρ ∈ zeros T, ((4 * Real.log 4) * LandauLogarithmicHeight.multiplicity ρ +
        4 * (LandauLogarithmicHeight.multiplicity ρ * HardySupport.LogarithmicHeight.cost (t - ρ.im))) := by
      apply Finset.sum_congr rfl
      intro ρ _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

theorem integral_bound_from_local {A T t : ℝ} (hT : 5 ≤ T) (ht : |t - T| ≤ 1 / 2)
    (hne : ∀ ρ ∈ zeros T, t ≠ ρ.im)
    (hlocal : ∀ σ : ℝ, |σ| ≤ 2 →
      ‖logDeriv riemannZeta (point σ t) - ∑ ρ ∈ ZetaLocalZeroCount.zeros t,
        ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (point σ t - ρ)‖ ≤ A * Real.log t) :
    (∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ t)‖) ≤
      3 * A * Real.log t + 4 * (Real.log 4 * (∑ ρ ∈ zeros T, LandauLogarithmicHeight.multiplicity ρ) +
        ∑ ρ ∈ zeros T, LandauLogarithmicHeight.multiplicity ρ * HardySupport.LogarithmicHeight.cost (t - ρ.im)) := by
  have ht0 : 0 < t := by linarith [(abs_le.mp ht).1]
  have hsub := local_subset ht
  have hpn := pole_sum_continuous (ZetaLocalZeroCount.zeros t) t (fun _ hρ => hne _ (hsub hρ))
  have hn := logNorm_continuous ht0 (nonvanishing hT ht hne)
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume)
    (g := fun σ : ℝ => A * Real.log t + ∑ ρ ∈ ZetaLocalZeroCount.zeros t,
      LandauLogarithmicHeight.multiplicity ρ * ‖(point σ t - ρ)⁻¹‖) (by norm_num : (-1 : ℝ) ≤ 2)
    (hn.intervalIntegrable (-1) 2)
    ((continuous_const.add hpn).intervalIntegrable (-1) 2) (fun σ hσ => by
      have hσ' : |σ| ≤ 2 := abs_le.mpr ⟨by linarith [hσ.1], hσ.2⟩
      have hh := hlocal σ hσ'
      have hp : ‖∑ ρ ∈ ZetaLocalZeroCount.zeros t,
          ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (point σ t - ρ)‖ ≤
          ∑ ρ ∈ ZetaLocalZeroCount.zeros t, LandauLogarithmicHeight.multiplicity ρ * ‖(point σ t - ρ)⁻¹‖ := by
        apply (norm_sum_le _ _).trans_eq
        apply Finset.sum_congr rfl
        intro ρ _
        simp only [div_eq_mul_inv, norm_mul, Complex.norm_natCast, LandauLogarithmicHeight.multiplicity]
      have htri := norm_add_le
        (logDeriv riemannZeta (point σ t) - ∑ ρ ∈ ZetaLocalZeroCount.zeros t,
          ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (point σ t - ρ))
        (∑ ρ ∈ ZetaLocalZeroCount.zeros t,
          ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (point σ t - ρ))
      rw [sub_add_cancel] at htri
      exact htri.trans (add_le_add hh hp))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hpn.intervalIntegrable (-1) 2),
    intervalIntegral.integral_const] at hmono
  norm_num only [sub_neg_eq_add, show (2 : ℝ) + 1 = 3 by norm_num, smul_eq_mul] at hmono
  have hp := pole_sum_integral_bound ht hne
  linarith

theorem exists_integral_height : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T →
    ∃ t ∈ Ioo (T - 1 / 2) (T + 1 / 2),
      (∀ σ : ℝ, riemannZeta (point σ t) ≠ 0) ∧
      (∫ σ in (-1 : ℝ)..2, ‖logDeriv riemannZeta (point σ t)‖) ≤ C * Real.log T := by
  obtain ⟨A, hA, hlocal⟩ := GammaVerticalConsequences.exists_local_bound
  obtain ⟨B, hB, hcount⟩ := exists_count_bound
  obtain ⟨D, hD, hheight⟩ := exists_height
  refine ⟨6 * A + 4 * Real.log 4 * B + 4 * D, by positivity, ?_⟩
  intro T hT
  obtain ⟨t, ht, hne, hcost⟩ := hheight T hT
  have ht' : |t - T| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hh := shifted_log_bound hT ht'
  have hnonzero := nonvanishing hT ht' hne
  refine ⟨t, ht, hnonzero, ?_⟩
  have hi := integral_bound_from_local hT ht' hne (fun σ hσ => hlocal σ t hσ hh.1 (hnonzero σ))
  have hlog : Real.log t ≤ 2 * Real.log T := by simpa only [abs_of_pos (by linarith : 0 < t)] using hh.2
  have ha := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3 * A by positivity)
  have hb := mul_le_mul_of_nonneg_left (hcount T hT) (show 0 ≤ 4 * Real.log 4 by positivity)
  nlinarith

end HardyNearZeros.LandauHorizontalBounds
end
end

/-! ## HardyNearZeros.LandauReflectedSeries -/
section



/-! The reflected Mangoldt series on the Landau left edge. Its frequencies
are log x + log n, so every nonzero coefficient stays away from resonance.
The bound is independent of both integration endpoints. -/
noncomputable section
namespace HardyNearZeros.LandauReflectedSeries
open MeasureTheory DirichletInterchange HardySupport.OscillatoryIntegral

def power (x t : ℝ) : ℂ := (x : ℂ) ^ verticalPoint (-1) t
def coefficient (n : ℕ) : ℂ := LSeries.term mangoldtCoefficient (2 : ℂ) n
def kernelTerm (x A B : ℝ) (n : ℕ) : ℂ :=
  ((x : ℂ) ^ (-1 : ℂ) * coefficient n) *
    HardySupport.ExponentialKernel.kernel (Real.log x + Real.log (n : ℝ)) A B
def integral (x A B : ℝ) : ℂ :=
  ∫ t in A..B, power x t * negativeZetaLogDerivative (LandauLeftCorrection.reflected t)

theorem power_mul_phase {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    power x t * affinePhase (-1) n t =
      (x : ℂ) ^ (-1 : ℂ) * wave (fun u => (Real.log x + Real.log (n : ℝ)) * u) t := by
  rw [power, LandauRightVertical.power_vertical hx]
  dsimp [affinePhase, wave]
  rw [mul_assoc, ← Complex.exp_add]
  have he : Complex.I * (t : ℂ) * (Real.log x : ℂ) +
      -Complex.I * ((-1 : ℝ) : ℂ) * (t : ℂ) * (Real.log (n : ℝ) : ℂ) =
      Complex.I * (((Real.log x + Real.log (n : ℝ)) * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  norm_num

theorem norm_power_constant {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (-1 : ℂ)‖ = 1 / x := by
  rw [Complex.cpow_neg_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, one_div]

theorem hasSum_kernelTerms {x : ℝ} (hx : 0 < x) (A B : ℝ) :
    HasSum (kernelTerm x A B) (integral x A B) := by
  have hh := hasSum_mangoldt_affine_integrals (sigma := 2) (A := A) (B := B)
    (by norm_num : (1 : ℝ) < 2) 0 (-1)
    ((LandauRightVertical.continuous_power_vertical hx (-1)).intervalIntegrable A B)
  have hr (t : ℝ) : verticalPoint 2 (0 + -1 * t) = LandauLeftCorrection.reflected t := by
    dsimp [verticalPoint, LandauLeftCorrection.reflected]
    push_cast
    ring
  simp_rw [hr] at hh
  convert hh using 1
  funext n
  norm_num only [verticalPoint, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, add_zero]
  change kernelTerm x A B n = coefficient n * ∫ t in A..B, power x t * affinePhase (-1) n t
  simp_rw [power_mul_phase hx]
  rw [intervalIntegral.integral_const_mul]
  unfold kernelTerm HardySupport.ExponentialKernel.kernel
  ring

theorem coefficient_mass :
    Summable (fun n => ‖coefficient n‖) ∧
      (∑' n, ‖coefficient n‖) = mangoldtDirichletMass 2 := by
  have hs := LandauCoefficientMass.summable_amplitude
    (sigma := 2) (x := 1) (by norm_num) (by norm_num)
  have he := LandauCoefficientMass.tsum_amplitude
    (sigma := 2) (x := 1) (by norm_num) (by norm_num)
  constructor
  · change Summable (fun n => LandauCoefficientMass.amplitude 2 1 n) at hs
    simpa [LandauCoefficientMass.amplitude, coefficient] using hs
  · simpa [LandauCoefficientMass.amplitude, coefficient] using he

theorem kernelTerm_bound {x A B : ℝ} (hx : 1 < x) (n : ℕ) :
    ‖kernelTerm x A B n‖ ≤ (2 / (x * Real.log 2)) * ‖coefficient n‖ := by
  by_cases hn0 : n = 0
  · subst n
    simp [kernelTerm, coefficient]
  by_cases hn1 : n = 1
  · subst n
    simp [kernelTerm, coefficient, LSeries.term_of_ne_zero, mangoldtCoefficient]
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hf : Real.log 2 ≤ Real.log x + Real.log (n : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn
    linarith [Real.log_pos hx]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hf0 := hlog.trans_le hf
  have hk := HardySupport.ExponentialKernel.norm_kernel_le_inv hf0.ne' A B
  rw [abs_of_pos hf0] at hk
  have hkb := hk.trans (div_le_div_of_nonneg_left (by norm_num) hlog hf)
  rw [kernelTerm, norm_mul, norm_mul, norm_power_constant (by linarith : 0 < x)]
  exact (mul_le_mul_of_nonneg_left hkb (by positivity)).trans_eq (by ring)

theorem bound {x : ℝ} (hx : 1 < x) (A B : ℝ) :
    ‖integral x A B‖ ≤ 2 * mangoldtDirichletMass 2 / (x * Real.log 2) := by
  have hh := tsum_of_norm_bounded
    (coefficient_mass.1.mul_left (2 / (x * Real.log 2))).hasSum (kernelTerm_bound (A := A) (B := B) hx)
  rw [(hasSum_kernelTerms (by linarith : 0 < x) A B).tsum_eq] at hh
  rw [tsum_mul_left, coefficient_mass.2] at hh
  exact hh.trans_eq (by ring)

end HardyNearZeros.LandauReflectedSeries
end
end
