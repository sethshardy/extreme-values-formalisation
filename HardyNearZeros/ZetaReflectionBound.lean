import HardyNearZeros.MangoldtMassExplicit
import HardyNearZeros.ZetaRegularParts
import HardySupport.RegularizedReciprocal
import HardySupport.LocalLogDerivativeDisk
import HardySupport.AnalyticLogOnDisk
import HardySupport.BorelCaratheodory
import HardyNearZeros.ZeroWindowSplit
import HardySupport.LogDerivativePole
import HardyNearZeros.GammaSectorConsequences
import HardySupport.ComplexTangentBound

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ZetaVerticalCenter -/
section


/-! An explicit lower bound on the vertical line Re(s)=3 from the Dirichlet series.

The first term is one, and the remaining absolutely convergent series has
norm at most one half. No zero-free region estimate or RH is assumed.
-/
noncomputable section

namespace HardyNearZeros.ZetaVerticalCenter

theorem real_tail_prefix_le (n : ℕ) :
    (∑ k ∈ Finset.range n, positiveDirichletWeight 3 (k + 1)) ≤ 1 / 2 := by
  have hh := MangoldtMassExplicit.positive_weight_prefix_le (s := 3) (by norm_num) (n + 1)
  have h0 : positiveDirichletWeight 3 0 = 1 := by norm_num [positiveDirichletWeight]
  rw [Finset.sum_range_succ', h0] at hh
  norm_num at hh
  linarith

theorem real_tail_bound : Summable (fun n => positiveDirichletWeight 3 (n + 1)) ∧
    (∑' n, positiveDirichletWeight 3 (n + 1)) ≤ 1 / 2 := by
  refine ⟨(summable_nat_add_iff 1).2 (positiveDirichletWeight_summable (by norm_num)), ?_⟩
  exact Real.tsum_le_of_sum_range_le (fun n => positiveDirichletWeight_nonneg 3 (n + 1))
    real_tail_prefix_le

theorem norm_term_eq {s : ℂ} (hs : s.re = 3) (n : ℕ) :
    ‖1 / (n + 2 : ℂ) ^ s‖ = positiveDirichletWeight 3 (n + 1) := by
  have he : (n + 2 : ℂ) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, norm_div, norm_one,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < n + 2), hs]
  unfold positiveDirichletWeight
  congr 2
  push_cast
  ring

theorem norm_tail_le {s : ℂ} (hs : s.re = 3) :
    ‖∑' n : ℕ, 1 / (n + 2 : ℂ) ^ s‖ ≤ 1 / 2 := by
  have hr : 1 < s.re := by rw [hs]; norm_num
  have hsum := Complex.summable_one_div_nat_cpow.2 hr
  have htail : Summable (fun n : ℕ => 1 / (n + 2 : ℂ) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).2 hsum
  calc
    _ ≤ ∑' n : ℕ, ‖1 / (n + 2 : ℂ) ^ s‖ := norm_tsum_le_tsum_norm htail.norm
    _ = ∑' n, positiveDirichletWeight 3 (n + 1) := tsum_congr (norm_term_eq hs)
    _ ≤ _ := real_tail_bound.2

theorem zeta_eq_one_add_tail {s : ℂ} (hs : s.re = 3) :
    riemannZeta s = 1 + ∑' n : ℕ, 1 / (n + 2 : ℂ) ^ s := by
  have hr : 1 < s.re := by rw [hs]; norm_num
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hsum := Complex.summable_one_div_nat_cpow.2 hr
  rw [zeta_eq_tsum_one_div_nat_cpow hr, ← hsum.sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ, Complex.zero_cpow hs0]

theorem half_le_norm_zeta {s : ℂ} (hs : s.re = 3) : 1 / 2 ≤ ‖riemannZeta s‖ := by
  have hh := norm_sub_le (riemannZeta s) (∑' n : ℕ, 1 / (n + 2 : ℂ) ^ s)
  have he : riemannZeta s - (∑' n : ℕ, 1 / (n + 2 : ℂ) ^ s) = 1 := by
    rw [zeta_eq_one_add_tail hs]
    ring
  rw [he, norm_one] at hh
  linarith [norm_tail_le hs]

end HardyNearZeros.ZetaVerticalCenter
end
end

/-! ## HardyNearZeros.ZetaDiskZeroCount -/
section





/-! An unconditional logarithmic bound for actual zeta zeros in local disks.

The polynomial boundary bound, centre lower bound and finite analytic orders
are proved for the actual zeta function. No growth or counting certificate
is assumed. Multiplicities are Mathlib's analytic vanishing orders.
-/
noncomputable section

namespace HardyNearZeros.ZetaDiskZeroCount

def center (T : ℝ) : ℂ := 3 + (T : ℂ) * Complex.I

theorem disk_ne_one {T : ℝ} (hT : 4 ≤ |T|) {z : ℂ}
    (hz : z ∈ Metric.closedBall (center T) (11 / 4)) : z ≠ 1 := by
  intro he
  subst z
  have hd : ‖(1 : ℂ) - center T‖ ≤ 11 / 4 := hz
  have him : |T| ≤ ‖(1 : ℂ) - center T‖ := by
    simpa [center, Complex.mul_im] using Complex.abs_im_le_norm ((1 : ℂ) - center T)
  linarith

theorem disk_analytic {T : ℝ} (hT : 4 ≤ |T|) :
    AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (center T) (11 / 4)) := by
  intro z hz
  exact ZetaLocalMultiplicity.analyticOn_compl_one z (by simpa using disk_ne_one hT hz)

theorem center_lower (T : ℝ) : 1 / 2 ≤ ‖riemannZeta (center T)‖ :=
  ZetaVerticalCenter.half_le_norm_zeta (by simp [center, Complex.mul_re])

theorem weighted_disk_bound {T : ℝ} (hT : 4 ≤ |T|) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ Metric.closedBall (center T) (21 / 8) ∧ riemannZeta z = 0) :
    ((∑ z ∈ S, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) * Real.log (22 / 21) ≤
      Real.log (24 * |T|) := by
  have hhalf := center_lower T
  have hc : riemannZeta (center T) ≠ 0 := by intro he; rw [he, norm_zero] at hhalf; linarith
  have horder : ∀ z ∈ S, analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro z hz
    exact ZetaLocalMultiplicity.order_ne_top (disk_ne_one hT
      (Metric.closedBall_subset_closedBall (by norm_num : (21 / 8 : ℝ) ≤ 11 / 4) (hS z hz).1))
  have hj := HardySupport.JensenFiniteZeros.weighted_count_le
    (by norm_num : (0 : ℝ) < 21 / 8) (by norm_num : (21 / 8 : ℝ) < 11 / 4)
    (disk_analytic hT) hc (by linarith : (1 : ℝ) ≤ 12 * |T|)
    (fun z hz => ZetaPositiveGrowth.norm_zeta_le_disk hT (Metric.sphere_subset_closedBall hz))
    S hS horder
  norm_num only [show (11 / 4 : ℝ) / (21 / 8) = 22 / 21 by norm_num] at hj
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub] at hlog
  rw [show 24 * |T| = (12 * |T|) * 2 by ring,
    Real.log_mul (by positivity : 12 * |T| ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

theorem exists_disk_count_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ∀ S : Finset ℂ,
    (∀ z ∈ S, z ∈ Metric.closedBall (center T) (21 / 8) ∧ riemannZeta z = 0) →
      ((∑ z ∈ S, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤ C * Real.log |T| := by
  let C := (1 + 2 * Real.log 24) / Real.log (22 / 21)
  have hl24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have hd : 0 < Real.log (22 / 21) := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T hT S hS
  have hT0 : 0 < |T| := by linarith
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hlT : (1 / 2 : ℝ) ≤ Real.log |T| :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hh := weighted_disk_bound hT S hS
  rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) hT0.ne'] at hh
  have hnum : Real.log 24 + Real.log |T| ≤ (1 + 2 * Real.log 24) * Real.log |T| := by
    nlinarith [mul_le_mul_of_nonneg_left hlT hl24]
  have h := (le_div_iff₀ hd).2 (hh.trans hnum)
  dsimp [C]
  convert h using 1 <;> ring

theorem box_in_disk {T : ℝ} {z : ℂ} (hre : (1 / 2 : ℝ) ≤ z.re) (hre1 : z.re ≤ 1)
    (him : |z.im - T| ≤ 1 / 2) : z ∈ Metric.closedBall (center T) (21 / 8) := by
  have hrea : |z.re - 3| ≤ (5 / 2 : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  have hsqre : (z.re - 3) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
    (sq_le_sq).2 (by norm_num; exact hrea)
  have hsqim : (z.im - T) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    (sq_le_sq).2 (by simpa using him)
  change ‖z - center T‖ ≤ 21 / 8
  rw [Complex.norm_def]
  apply (Real.sqrt_le_iff).2
  refine ⟨by norm_num, ?_⟩
  norm_num only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, center,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, add_zero, zero_add, mul_one] 
  nlinarith

def rightZeros (T : ℝ) : Finset ℂ :=
  (ZetaGlobalFinite.finite_zeros_in_rectangle (1 / 2) 1 (T - 1 / 2) (T + 1 / 2)).toFinset

theorem mem_rightZeros (T : ℝ) (z : ℂ) : z ∈ rightZeros T ↔
    1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - T| ≤ 1 / 2 ∧ riemannZeta z = 0 := by
  simp only [rightZeros, Set.Finite.mem_toFinset]
  change ((1 / 2 ≤ z.re ∧ z.re ≤ 1) ∧ (T - 1 / 2 ≤ z.im ∧ z.im ≤ T + 1 / 2)) ∧
      riemannZeta z = 0 ↔ _
  rw [abs_le]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, ⟨hlo, hhi⟩⟩, hz⟩
    exact ⟨h0, h1, ⟨by linarith, by linarith⟩, hz⟩
  · rintro ⟨h0, h1, ⟨hlo, hhi⟩, hz⟩
    exact ⟨⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩, hz⟩

theorem exists_right_window_count_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ((∑ z ∈ rightZeros T, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤ C * Real.log |T| := by
  obtain ⟨C, hC, hbound⟩ := exists_disk_count_bound
  refine ⟨C, hC, ?_⟩
  intro T hT
  apply hbound T hT
  intro z hz
  obtain ⟨h0, h1, him, hzero⟩ := (mem_rightZeros T z).1 hz
  exact ⟨box_in_disk h0 h1 him, hzero⟩

end HardyNearZeros.ZetaDiskZeroCount
end
end

/-! ## HardyNearZeros.ZetaNormalizedLocalLog -/
section



/-! An unconditional local partial-fraction bound for the actual zeta function
in normalized disk coordinates. This is an intermediate step towards C05,
not a replacement for its fixed ordinate-window statement. -/
noncomputable section
namespace HardyNearZeros.ZetaNormalizedLocalLog
open Metric

def affine (T : ℝ) (w : ℂ) : ℂ := ZetaDiskZeroCount.center T + (11 / 4 : ℂ) * w

def normalized (T : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (affine T w) / riemannZeta (ZetaDiskZeroCount.center T)

theorem affine_mem_disk (T : ℝ) {w : ℂ} (hw : w ∈ closedBall 0 1) :
    affine T w ∈ closedBall (ZetaDiskZeroCount.center T) (11 / 4) := by
  have hn : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
  change ‖affine T w - ZetaDiskZeroCount.center T‖ ≤ 11 / 4
  simp only [affine, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_ofNat]
  nlinarith

theorem center_ne_zero (T : ℝ) : riemannZeta (ZetaDiskZeroCount.center T) ≠ 0 := by
  have hh := ZetaDiskZeroCount.center_lower T
  intro he
  rw [he, norm_zero] at hh
  linarith

theorem analytic {T : ℝ} (hT : 4 ≤ |T|) :
    AnalyticOnNhd ℂ (normalized T) (closedBall 0 1) := by
  intro w hw
  exact ((ZetaDiskZeroCount.disk_analytic hT (affine T w) (affine_mem_disk T hw)).comp
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).div analyticAt_const
      (center_ne_zero T)

theorem at_zero (T : ℝ) : normalized T 0 = 1 := by
  simp only [normalized, affine, mul_zero, add_zero, div_self (center_ne_zero T)]

theorem norm_bound {T : ℝ} (hT : 4 ≤ |T|) {w : ℂ} (hw : w ∈ closedBall 0 1) :
    ‖normalized T w‖ ≤ 24 * |T| := by
  have hhalf := ZetaDiskZeroCount.center_lower T
  have hn : 0 < ‖riemannZeta (ZetaDiskZeroCount.center T)‖ := by linarith
  have hh := ZetaPositiveGrowth.norm_zeta_le_disk hT (affine_mem_disk T hw)
  rw [normalized, norm_div]
  apply (div_le_iff₀ hn).2
  nlinarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 24 * |T|)]

def zeros (T : ℝ) (hT : 4 ≤ |T|) : Finset ℂ :=
  (HardySupport.LocalLogDerivative.finiteSetOfZeros_mono (by norm_num : (21 / 22 : ℝ) < 1)
    (HardySupport.LocalLogDerivativeDisk.finite_zeros (analytic hT)
      (by rw [at_zero]; exact one_ne_zero))).toFinset

theorem mem_zeros {T : ℝ} (hT : 4 ≤ |T|) (w : ℂ) : w ∈ zeros T hT ↔
    ‖w‖ ≤ 21 / 22 ∧ riemannZeta (affine T w) = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, HardySupport.LocalLogDerivative.SetOfZeros,
    Set.mem_setOf_eq, normalized, div_eq_zero_iff, center_ne_zero, or_false]

def errorConstant : ℝ :=
  16 * (21 / 22 : ℝ) ^ 2 / (21 / 22 - 10 / 11) ^ 3 +
    1 / (((87 / 88 : ℝ) ^ 2 / (43 / 44) - 43 / 44) * Real.log ((87 / 88) / (43 / 44)))

theorem errorConstant_pos : 0 < errorConstant := by
  have hlog : 0 < Real.log ((87 / 88 : ℝ) / (43 / 44)) := Real.log_pos (by norm_num)
  unfold errorConstant
  positivity

theorem bound {T : ℝ} (hT : 4 ≤ |T|) {w : ℂ} (hw : ‖w‖ ≤ 10 / 11)
    (hne : riemannZeta (affine T w) ≠ 0) :
    ‖logDeriv (normalized T) w - ∑ ρ ∈ zeros T hT,
      (analyticOrderNatAt (normalized T) ρ : ℂ) / (w - ρ)‖ ≤
        errorConstant * Real.log (24 * |T|) := by
  exact HardySupport.LocalLogDerivativeDisk.bound
    (by linarith : 1 < 24 * |T|) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (21 / 22 : ℝ) < 43 / 44) (by norm_num : (43 / 44 : ℝ) < 87 / 88)
    (by norm_num) (analytic hT) (at_zero T)
    (fun z hz => norm_bound hT (by
      simpa only [mem_closedBall, dist_zero_right] using hz.trans (by norm_num : (87 / 88 : ℝ) ≤ 1)))
    (by simpa only [mem_closedBall, dist_zero_right] using hw)
    (div_ne_zero hne (center_ne_zero T))

theorem exists_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (hT : 4 ≤ |T|) (w : ℂ),
    ‖w‖ ≤ 10 / 11 → riemannZeta (affine T w) ≠ 0 →
    ‖logDeriv (normalized T) w - ∑ ρ ∈ zeros T hT,
      (analyticOrderNatAt (normalized T) ρ : ℂ) / (w - ρ)‖ ≤ C * Real.log |T| := by
  let C := errorConstant * (1 + 2 * Real.log 24)
  have hl24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  refine ⟨C, by dsimp [C]; exact mul_pos errorConstant_pos (by linarith), ?_⟩
  intro T hT w hw hne
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hlT : (1 / 2 : ℝ) ≤ Real.log |T| :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog : Real.log (24 * |T|) ≤ (1 + 2 * Real.log 24) * Real.log |T| := by
    rw [Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) (by linarith : |T| ≠ 0)]
    nlinarith [mul_le_mul_of_nonneg_left hlT hl24]
  exact (bound hT hw hne).trans (by
    dsimp [C]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlog errorConstant_pos.le)

end HardyNearZeros.ZetaNormalizedLocalLog
end
end

/-! ## HardyNearZeros.ZetaDiskLogDerivative -/
section



/-! Unconditional local logarithmic-derivative estimate in the original
zeta coordinates. The zero sum includes exactly the zeros in the closed
disk of radius 21/8 about 3+iT, with their actual analytic multiplicities.
The conversion to C05's ordinate window remains a separate step. -/
noncomputable section
namespace HardyNearZeros.ZetaDiskLogDerivative
open Metric ZetaNormalizedLocalLog

theorem affine_injective (T : ℝ) : Function.Injective (affine T) := by
  intro w v h
  have hh : (11 / 4 : ℂ) * w = (11 / 4 : ℂ) * v := add_left_cancel h
  exact mul_left_cancel₀ (by norm_num : (11 / 4 : ℂ) ≠ 0) hh

def coordinate (T : ℝ) (s : ℂ) : ℂ := (s - ZetaDiskZeroCount.center T) / (11 / 4 : ℂ)

theorem affine_coordinate (T : ℝ) (s : ℂ) : affine T (coordinate T s) = s := by
  dsimp [affine, coordinate]
  field_simp
  <;> ring

theorem multiplicity_eq {T : ℝ} (hT : 4 ≤ |T|) {w : ℂ} (hw : w ∈ closedBall 0 1) :
    analyticOrderNatAt (normalized T) w = (analyticOrderAt riemannZeta (affine T w)).toNat := by
  have ha := ZetaDiskZeroCount.disk_analytic hT (affine T w) (affine_mem_disk T hw)
  have hn := ZetaLocalMultiplicity.order_ne_top (ZetaDiskZeroCount.disk_ne_one hT
    (affine_mem_disk T hw))
  have hh := HardySupport.AffineAnalyticOrder.order_eq (by norm_num : (11 / 4 : ℂ) ≠ 0)
    (center_ne_zero T) ha hn
  exact congrArg ENat.toNat hh

theorem logDeriv_eq {T : ℝ} (hT : 4 ≤ |T|) {w : ℂ} (hw : w ∈ closedBall 0 1) :
    logDeriv (normalized T) w = (11 / 4 : ℂ) * logDeriv riemannZeta (affine T w) := by
  change logDeriv (fun z => riemannZeta (affine T z) *
    (riemannZeta (ZetaDiskZeroCount.center T))⁻¹) w = _
  rw [logDeriv_mul_const _ _ (inv_ne_zero (center_ne_zero T))]
  have hd : HasDerivAt (affine T) (11 / 4 : ℂ) w := by
    simpa only [mul_one, affine] using
      ((hasDerivAt_id w).const_mul (11 / 4 : ℂ)).const_add (ZetaDiskZeroCount.center T)
  change logDeriv (riemannZeta ∘ affine T) w = _
  rw [logDeriv_comp (ZetaDiskZeroCount.disk_analytic hT _
    (affine_mem_disk T hw)).differentiableAt hd.differentiableAt, hd.deriv, mul_comm]

def zeros (T : ℝ) (hT : 4 ≤ |T|) : Finset ℂ :=
  (ZetaNormalizedLocalLog.zeros T hT).image (affine T)

theorem mem_zeros {T : ℝ} (hT : 4 ≤ |T|) (s : ℂ) : s ∈ zeros T hT ↔
    s ∈ closedBall (ZetaDiskZeroCount.center T) (21 / 8) ∧ riemannZeta s = 0 := by
  simp only [zeros, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hh := (ZetaNormalizedLocalLog.mem_zeros hT w).1 hw
    refine ⟨?_, hh.2⟩
    change ‖affine T w - ZetaDiskZeroCount.center T‖ ≤ 21 / 8
    simp only [affine, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_ofNat]
    nlinarith [hh.1]
  · intro hs
    refine ⟨coordinate T s, (ZetaNormalizedLocalLog.mem_zeros hT _).2 ?_, affine_coordinate T s⟩
    rw [affine_coordinate]
    refine ⟨?_, hs.2⟩
    have hn : ‖s - ZetaDiskZeroCount.center T‖ ≤ 21 / 8 := hs.1
    simp only [coordinate, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 4)).2
    linarith

theorem sum_eq {T : ℝ} (hT : 4 ≤ |T|) (w : ℂ) :
    (∑ ρ ∈ ZetaNormalizedLocalLog.zeros T hT,
      (analyticOrderNatAt (normalized T) ρ : ℂ) / (w - ρ)) =
    (11 / 4 : ℂ) * ∑ z ∈ zeros T hT,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (affine T w - z) := by
  classical
  rw [zeros, Finset.sum_image (fun a _ b _ h => affine_injective T h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hr := ((ZetaNormalizedLocalLog.mem_zeros hT ρ).1 hρ).1
  rw [multiplicity_eq hT (by
    simpa only [mem_closedBall, dist_zero_right] using hr.trans (by norm_num : (21 / 22 : ℝ) ≤ 1))]
  rw [show affine T w - affine T ρ = (11 / 4 : ℂ) * (w - ρ) by dsimp [affine]; ring]
  field_simp

theorem exists_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (hT : 4 ≤ |T|) (s : ℂ),
    s ∈ closedBall (ZetaDiskZeroCount.center T) (5 / 2) → riemannZeta s ≠ 0 →
    ‖logDeriv riemannZeta s - ∑ z ∈ zeros T hT,
      ((analyticOrderAt riemannZeta z).toNat : ℂ) / (s - z)‖ ≤ C * Real.log |T| := by
  obtain ⟨C, hC, hbound⟩ := ZetaNormalizedLocalLog.exists_bound
  refine ⟨C / (11 / 4), by positivity, ?_⟩
  intro T hT s hs hne
  have hw : ‖coordinate T s‖ ≤ 10 / 11 := by
    have hn : ‖s - ZetaDiskZeroCount.center T‖ ≤ 5 / 2 := hs
    simp only [coordinate, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 4)).2
    linarith
  have hwu : coordinate T s ∈ closedBall 0 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hw.trans (by norm_num : (10 / 11 : ℝ) ≤ 1)
  have hh := hbound T hT (coordinate T s) hw (by simpa only [affine_coordinate] using hne)
  rw [logDeriv_eq hT hwu, sum_eq hT, affine_coordinate, ← mul_sub, norm_mul] at hh
  norm_num only [norm_div, Complex.norm_ofNat] at hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 11 / 4)).2
  nlinarith [hh]

end HardyNearZeros.ZetaDiskLogDerivative
end
end

/-! ## HardyNearZeros.ZetaQuantitativeHeights -/
section



/-! Logarithmically separated heights for the actual zeta function.

Jensen bounds multiplicities in right-half-strip boxes at both signs of T.
The functional equation reflects left-half-strip zeros into the opposite
box. Only distinct ordinates are counted in this reflection argument;
no equality of reflected analytic multiplicities is assumed.
-/
noncomputable section

namespace HardyNearZeros.ZetaQuantitativeHeights
open ZetaDiskZeroCount ZetaGoodHeights

theorem reflected_zero {z : ℂ} (him : z.im ≠ 0) (hz : riemannZeta z = 0) :
    riemannZeta (1 - z) = 0 := by
  have hn : ∀ n : ℕ, z ≠ -n := by
    intro n he
    apply him
    simpa using congrArg Complex.im he
  have h1 : z ≠ 1 := by
    intro he
    apply him
    simpa using congrArg Complex.im he
  rw [riemannZeta_one_sub hn h1, hz, mul_zero]

theorem ordinates_subset {T : ℝ} (hT : 4 ≤ T) :
    ordinates (T - 1 / 2) (T + 1 / 2) ⊆
      (rightZeros T ∪ rightZeros (-T)).image (fun z : ℂ => |z.im|) := by
  classical
  intro γ hγ
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hγ
  have hm := (Set.Finite.mem_toFinset
    (ZetaGlobalFinite.finite_zeros_in_rectangle 0 1 (T - 1 / 2) (T + 1 / 2))).1 hz
  change ((0 ≤ z.re ∧ z.re ≤ 1) ∧ (T - 1 / 2 ≤ z.im ∧ z.im ≤ T + 1 / 2)) ∧
    riemannZeta z = 0 at hm
  obtain ⟨⟨⟨h0, h1⟩, ⟨hlo, hhi⟩⟩, hzero⟩ := hm
  have him : |z.im - T| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have himpos : 0 < z.im := by linarith
  by_cases hr : 1 / 2 ≤ z.re
  · refine Finset.mem_image.2 ⟨z, Finset.mem_union_left _ ?_, abs_of_pos himpos⟩
    exact (mem_rightZeros T z).2 ⟨hr, h1, him, hzero⟩
  · refine Finset.mem_image.2 ⟨1 - z, Finset.mem_union_right _ ?_, ?_⟩
    · apply (mem_rightZeros (-T) (1 - z)).2
      have him' : |(1 - z).im - (-T)| ≤ 1 / 2 := by
        have he : (1 - z).im - (-T) = -(z.im - T) := by simp; ring
        rw [he, abs_neg]
        exact him
      refine ⟨?_, ?_, him', reflected_zero (ne_of_gt himpos) hzero⟩ <;>
        simp only [Complex.sub_re, Complex.one_re] <;> linarith
    · simpa using abs_of_pos himpos

theorem right_card_le_multiplicities (T : ℝ) :
    (rightZeros T).card ≤ ∑ z ∈ rightZeros T, (analyticOrderAt riemannZeta z).toNat := by
  classical
  calc
    (rightZeros T).card = ∑ _z ∈ rightZeros T, (1 : ℕ) := by simp
    _ ≤ ∑ z ∈ rightZeros T, (analyticOrderAt riemannZeta z).toNat := by
      apply Finset.sum_le_sum
      intro z hz
      have hzero := ((mem_rightZeros T z).1 hz).2.2.2
      have hne : z ≠ 1 := by intro he; exact riemannZeta_one_ne_zero (he ▸ hzero)
      exact ZetaLocalMultiplicity.multiplicity_pos hne hzero

theorem exists_ordinate_count_bound : ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
    ((ordinates (T - 1 / 2) (T + 1 / 2)).card : ℝ) ≤ D * Real.log T := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_right_window_count_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T hT
  have hT0 : 0 ≤ T := by linarith
  have hp := hbound T (by simpa [abs_of_nonneg hT0] using hT)
  have hn := hbound (-T) (by simpa [abs_of_nonneg hT0] using hT)
  have hc : (ordinates (T - 1 / 2) (T + 1 / 2)).card ≤
      (rightZeros T).card + (rightZeros (-T)).card :=
    (Finset.card_le_card (ordinates_subset hT)).trans
      ((Finset.card_image_le).trans (Finset.card_union_le _ _))
  have hcp := right_card_le_multiplicities T
  have hcn := right_card_le_multiplicities (-T)
  have hsum : ((ordinates (T - 1 / 2) (T + 1 / 2)).card : ℝ) ≤
      ((∑ z ∈ rightZeros T, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) +
      ((∑ z ∈ rightZeros (-T), (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) := by
    exact_mod_cast hc.trans (Nat.add_le_add hcp hcn)
  simp only [abs_neg, abs_of_nonneg hT0] at hp hn
  linarith

theorem exists_gap_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 4 ≤ T →
    c / Real.log T ≤ gap (T - 1 / 2) (T + 1 / 2) := by
  obtain ⟨D, hD, hbound⟩ := exists_ordinate_count_bound
  refine ⟨1 / (4 * (D + 2)), by positivity, ?_⟩
  intro T hT
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hlT : (1 / 2 : ℝ) ≤ Real.log T :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hc := hbound T hT
  have hd : 4 * (((ordinates (T - 1 / 2) (T + 1 / 2)).card : ℝ) + 1) ≤
      (4 * (D + 2)) * Real.log T := by nlinarith
  have hrec := one_div_le_one_div_of_le (by positivity) hd
  unfold gap HardySupport.FiniteHeightGap.radius
  rw [show T + 1 / 2 - (T - 1 / 2) = (1 : ℝ) by ring]
  calc
    1 / (4 * (D + 2)) / Real.log T = 1 / ((4 * (D + 2)) * Real.log T) := by rw [div_div]
    _ ≤ _ := hrec

theorem exists_log_separated_height : ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 4 ≤ T →
    ∃ t ∈ Set.Ioo (T - 1 / 2) (T + 1 / 2),
      ∀ z : ℂ, riemannZeta z = 0 → c / Real.log T ≤ |t - z.im| := by
  obtain ⟨c, hc, hbound⟩ := exists_gap_lower_bound
  refine ⟨c, hc, ?_⟩
  intro T hT
  obtain ⟨t, ht, hsep⟩ := exists_separated_height
    (by linarith : 0 < T - 1 / 2) (by linarith : T - 1 / 2 < T + 1 / 2)
  exact ⟨t, ht, fun z hz => (hbound T hT).trans (hsep z hz)⟩

end HardyNearZeros.ZetaQuantitativeHeights
end
end

/-! ## HardyNearZeros.ZetaMultiplicityReflection -/
section



/-! The functional equation preserves actual analytic multiplicities away
from the real axis. Its prefactor is proved analytic and nonvanishing there.
No RH or zero-counting assumption is used. -/
noncomputable section
open Filter
open scoped Topology

namespace HardyNearZeros.ZetaMultiplicityReflection

def prefactor (s : ℂ) : ℂ :=
  2 * Complex.exp (Complex.log (2 * Real.pi) * (-s)) * Complex.Gamma s *
    Complex.cos ((Real.pi : ℂ) * s / 2)

theorem ne_neg_nat {z : ℂ} (him : z.im ≠ 0) (n : ℕ) : z ≠ -(n : ℂ) := by
  intro he
  exact him (by simpa using congrArg Complex.im he)

theorem prefactor_analytic {z : ℂ} (him : z.im ≠ 0) : AnalyticAt ℂ prefactor z := by
  have ho : IsOpen {s : ℂ | s.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  apply DifferentiableOn.analyticOnNhd (s := {s : ℂ | s.im ≠ 0}) ?_ ho z him
  intro s hs
  have hg := Complex.differentiableAt_Gamma s (ne_neg_nat hs)
  have hd : DifferentiableAt ℂ prefactor s := by
    unfold prefactor
    exact ((by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ => 2 * Complex.exp (Complex.log (2 * Real.pi) * (-w))) s).mul hg).mul
      (by fun_prop)
  exact hd.differentiableWithinAt

theorem prefactor_ne_zero {z : ℂ} (him : z.im ≠ 0) : prefactor z ≠ 0 := by
  have harg : ((Real.pi : ℂ) * z / 2).im ≠ 0 := by
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero him) (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.exp_ne_zero _)) (Complex.Gamma_ne_zero (ne_neg_nat him)))
    (ZetaStripNonvanishing.cos_ne_zero_of_im_ne_zero harg)

theorem functional_eq {z : ℂ} (him : z.im ≠ 0) :
    riemannZeta (1 - z) = prefactor z * riemannZeta z := by
  have h1 : z ≠ 1 := by intro he; exact him (by simp [he])
  rw [riemannZeta_one_sub (ne_neg_nat him) h1]
  have hp : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  simp only [prefactor, Complex.cpow_def_of_ne_zero hp]

theorem order_eq {z : ℂ} (him : z.im ≠ 0) :
    analyticOrderAt riemannZeta (1 - z) = analyticOrderAt riemannZeta z := by
  have hz1 : z ≠ 1 := by intro he; exact him (by simp [he])
  have hw1 : 1 - z ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hh
    exact him (neg_eq_zero.mp hh)
  have hz := ZetaLocalMultiplicity.analyticOn_compl_one z (by simpa using hz1)
  have hw := ZetaLocalMultiplicity.analyticOn_compl_one (1 - z) (by simpa using hw1)
  have he : (fun w => riemannZeta (1 - w)) =ᶠ[𝓝 z]
      (fun w => prefactor w * riemannZeta w) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually_ne him] with w hwm
    exact functional_eq hwm
  calc
    analyticOrderAt riemannZeta (1 - z) =
        analyticOrderAt (fun w => riemannZeta (1 - w)) z :=
      (HardySupport.AnalyticReflection.order_one_sub hw (ZetaLocalMultiplicity.order_ne_top hw1)).symm
    _ = analyticOrderAt (prefactor * riemannZeta) z := analyticOrderAt_congr he
    _ = analyticOrderAt prefactor z + analyticOrderAt riemannZeta z :=
      analyticOrderAt_mul (prefactor_analytic him) hz
    _ = analyticOrderAt riemannZeta z := by
      rw [(prefactor_analytic him).analyticOrderAt_eq_zero.2 (prefactor_ne_zero him), zero_add]

theorem multiplicity_eq {z : ℂ} (him : z.im ≠ 0) :
    (analyticOrderAt riemannZeta (1 - z)).toNat = (analyticOrderAt riemannZeta z).toNat :=
  congrArg ENat.toNat (order_eq him)

end HardyNearZeros.ZetaMultiplicityReflection
end
end

/-! ## HardyNearZeros.ZetaLocalZeroCount -/
section



/-! Actual local zero counts throughout the strip, with analytic multiplicity.
This supplies the local counting input, not the Landau--Gonek contour bounds.
-/
noncomputable section

namespace HardyNearZeros.ZetaLocalZeroCount
open ZetaDiskZeroCount

theorem im_ne_zero {T : ℝ} (hT : 4 ≤ |T|) {z : ℂ}
    (him : |z.im - T| ≤ 1 / 2) : z.im ≠ 0 := by
  intro he
  rw [he, zero_sub, abs_neg] at him
  linarith

theorem weighted_window_le {T : ℝ} (hT : 4 ≤ |T|) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - T| ≤ 1 / 2 ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderAt riemannZeta z).toNat) ≤
      (∑ z ∈ rightZeros T, (analyticOrderAt riemannZeta z).toNat) +
      (∑ z ∈ rightZeros (-T), (analyticOrderAt riemannZeta z).toNat) := by
  classical
  let R := S.filter (fun z => 1 / 2 ≤ z.re)
  let L := S.filter (fun z => ¬1 / 2 ≤ z.re)
  let reflect : ℂ → ℂ := fun z => 1 - z
  have hR : R ⊆ rightZeros T := by
    intro z hz
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.1 hz
    obtain ⟨_, h1, him, hzero⟩ := hS z hzS
    exact (mem_rightZeros T z).2 ⟨hzr, h1, him, hzero⟩
  have hL : L.image reflect ⊆ rightZeros (-T) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.1 hz
    obtain ⟨h0, _, him, hzero⟩ := hS z hzS
    apply (mem_rightZeros (-T) (1 - z)).2
    have him' : |(1 - z).im - (-T)| ≤ 1 / 2 := by
      have he : (1 - z).im - (-T) = -(z.im - T) := by simp; ring
      rw [he, abs_neg]
      exact him
    refine ⟨?_, ?_, him', ZetaQuantitativeHeights.reflected_zero (im_ne_zero hT him) hzero⟩ <;>
      simp only [Complex.sub_re, Complex.one_re] <;> linarith
  have hi : ∀ a ∈ L, ∀ b ∈ L, reflect a = reflect b → a = b := by
    intro a _ b _ he
    exact sub_right_inj.mp he
  have heq : (∑ w ∈ L.image reflect, (analyticOrderAt riemannZeta w).toNat) =
      ∑ z ∈ L, (analyticOrderAt riemannZeta z).toNat := by
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro z hz
    exact ZetaMultiplicityReflection.multiplicity_eq (im_ne_zero hT
      (hS z (Finset.mem_filter.1 hz).1).2.2.1)
  have hrle := Finset.sum_le_sum_of_subset (f := fun z => (analyticOrderAt riemannZeta z).toNat) hR
  have hlle := Finset.sum_le_sum_of_subset (f := fun z => (analyticOrderAt riemannZeta z).toNat) hL
  rw [heq] at hlle
  calc
    _ = (∑ z ∈ R, (analyticOrderAt riemannZeta z).toNat) +
        ∑ z ∈ L, (analyticOrderAt riemannZeta z).toNat :=
      (Finset.sum_filter_add_sum_filter_not S (fun z => 1 / 2 ≤ z.re) _).symm
    _ ≤ _ := Nat.add_le_add hrle hlle

theorem exists_weighted_window_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ∀ S : Finset ℂ,
      (∀ z ∈ S, 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - T| ≤ 1 / 2 ∧ riemannZeta z = 0) →
      ((∑ z ∈ S, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤ C * Real.log |T| := by
  obtain ⟨C, hC, hbound⟩ := exists_right_window_count_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T hT S hS
  have hp := hbound T hT
  have hn := hbound (-T) (by simpa using hT)
  rw [abs_neg] at hn
  have hs : ((∑ z ∈ S, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤
      ((∑ z ∈ rightZeros T, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) +
      ((∑ z ∈ rightZeros (-T), (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) := by
    exact_mod_cast weighted_window_le hT S hS
  linarith

def zeros (T : ℝ) : Finset ℂ :=
  (ZetaGlobalFinite.finite_zeros_in_rectangle 0 1 (T - 1 / 2) (T + 1 / 2)).toFinset

theorem mem_zeros (T : ℝ) (z : ℂ) : z ∈ zeros T ↔
    0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - T| ≤ 1 / 2 ∧ riemannZeta z = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset]
  change ((0 ≤ z.re ∧ z.re ≤ 1) ∧ (T - 1 / 2 ≤ z.im ∧ z.im ≤ T + 1 / 2)) ∧
      riemannZeta z = 0 ↔ _
  rw [abs_le]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, ⟨hlo, hhi⟩⟩, hz⟩
    exact ⟨h0, h1, ⟨by linarith, by linarith⟩, hz⟩
  · rintro ⟨h0, h1, ⟨hlo, hhi⟩, hz⟩
    exact ⟨⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩, hz⟩

theorem exists_local_multiplicity_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ((∑ z ∈ zeros T, (analyticOrderAt riemannZeta z).toNat : ℕ) : ℝ) ≤ C * Real.log |T| := by
  obtain ⟨C, hC, hbound⟩ := exists_weighted_window_bound
  exact ⟨C, hC, fun T hT => hbound T hT (zeros T) (fun z hz => (mem_zeros T z).1 hz)⟩

theorem exists_individual_multiplicity_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    riemannZeta z = 0 → 4 ≤ |z.im| →
      ((analyticOrderAt riemannZeta z).toNat : ℝ) ≤ C * Real.log |z.im| := by
  obtain ⟨C, hC, hbound⟩ := exists_weighted_window_bound
  refine ⟨C, hC, ?_⟩
  intro z hz him
  have hn : z.im ≠ 0 := by intro he; norm_num [he] at him
  have hs := ZetaStripNonvanishing.zero_in_open_strip hz hn
  simpa using hbound z.im him {z} (by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst w
    exact ⟨hs.1.le, hs.2.le, by simp, hz⟩)

theorem exists_sample_size_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ |T| →
    ∀ A B : ℝ, T - 1 / 2 ≤ A → B ≤ T + 1 / 2 →
      ∀ Z : ComplexZeroSample A B, Z.IsComplete → (Z.size : ℝ) ≤ C * Real.log |T| := by
  obtain ⟨C, hC, hbound⟩ := exists_weighted_window_bound
  refine ⟨C, hC, ?_⟩
  intro T hT A B hA hB Z hZ
  rw [ZeroSampleSums.complex_size Z hZ]
  apply hbound T hT
  intro z hz
  obtain ⟨h0, h1, hlo, hhi, hzero⟩ := (ZeroSampleSums.mem_complexZeros A B z).1 hz
  exact ⟨h0.le, h1.le, abs_le.2 ⟨by linarith, by linarith⟩, hzero⟩

end HardyNearZeros.ZetaLocalZeroCount
end
end

/-! ## HardyNearZeros.ZetaLogDerivativeReflection -/
section


/-! Differentiate the actual zeta functional equation off the real axis.
This is an exact identity; no quantitative critical-strip bound is asserted.
-/
noncomputable section
open Filter
open scoped Topology

namespace HardyNearZeros.ZetaLogDerivativeReflection
open ZetaMultiplicityReflection

theorem logDeriv_one_sub {z : ℂ} (him : z.im ≠ 0) :
    logDeriv (fun w => riemannZeta (1 - w)) z = -logDeriv riemannZeta (1 - z) := by
  have hn : 1 - z ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hh
    exact him (neg_eq_zero.mp hh)
  rw [show (fun w => riemannZeta (1 - w)) = riemannZeta ∘ (fun w => 1 - w) from rfl,
    logDeriv_comp (differentiableAt_riemannZeta hn) (by fun_prop)]
  rw [show deriv (fun w : ℂ => 1 - w) z = (-1 : ℂ) from
    ((hasDerivAt_id z).const_sub 1).deriv, mul_neg_one]

theorem reflection_eq {z : ℂ} (him : z.im ≠ 0) (hz : riemannZeta z ≠ 0) :
    logDeriv riemannZeta z = -logDeriv riemannZeta (1 - z) - logDeriv prefactor z := by
  have hn : z ≠ 1 := by intro he; exact him (by simp [he])
  have he : (fun w => riemannZeta (1 - w)) =ᶠ[𝓝 z]
      (fun w => prefactor w * riemannZeta w) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually_ne him] with w hw
    exact functional_eq hw
  have hl : logDeriv (fun w => riemannZeta (1 - w)) z =
      logDeriv (fun w => prefactor w * riemannZeta w) z := by
    simp only [logDeriv_apply, he.eq_of_nhds, he.deriv.eq_of_nhds]
  rw [logDeriv_one_sub him, logDeriv_mul z (prefactor_ne_zero him) hz
    (prefactor_analytic him).differentiableAt (differentiableAt_riemannZeta hn)] at hl
  linear_combination -hl

end HardyNearZeros.ZetaLogDerivativeReflection
end
end

/-! ## HardyNearZeros.ZetaLogDerivativeFunctional -/
section



/-! The differentiated functional equation, with all factors explicit.
The Gamma logarithmic derivative is retained exactly, without an asymptotic
estimate or an assumption about Stirling's formula. -/
noncomputable section

namespace HardyNearZeros.ZetaLogDerivativeFunctional
open ZetaMultiplicityReflection
open HardySupport.LogDerivativeElementary

theorem prefactor_logDeriv {z : ℂ} (him : z.im ≠ 0) :
    logDeriv prefactor z = -Complex.log (2 * Real.pi) + logDeriv Complex.Gamma z -
      (Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * z / 2) := by
  have hg := Complex.Gamma_ne_zero (ne_neg_nat him)
  have hdg := Complex.differentiableAt_Gamma z (ne_neg_nat him)
  have harg : (((Real.pi / 2 : ℂ) * z)).im ≠ 0 := by
    have he : (Real.pi / 2 : ℂ) * z = (Real.pi : ℂ) * z / 2 := by ring
    rw [he]
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero him) (by norm_num)
  have hc := ZetaStripNonvanishing.cos_ne_zero_of_im_ne_zero harg
  have he : prefactor = (fun w : ℂ => 2 *
      Complex.exp ((-Complex.log (2 * Real.pi)) * w) * Complex.Gamma w *
      Complex.cos ((Real.pi / 2 : ℂ) * w)) := by
    funext w
    unfold prefactor
    rw [show Complex.log (2 * Real.pi) * (-w) = -Complex.log (2 * Real.pi) * w by ring,
      show (Real.pi : ℂ) * w / 2 = (Real.pi / 2 : ℂ) * w by ring]
  have hpart : 2 * Complex.exp (-Complex.log (2 * Real.pi) * z) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hterm : 2 * Complex.exp (-Complex.log (2 * Real.pi) * z) * Complex.Gamma z ≠ 0 :=
    mul_ne_zero hpart hg
  have hde : DifferentiableAt ℂ
      (fun w : ℂ => 2 * Complex.exp (-Complex.log (2 * Real.pi) * w)) z := by fun_prop
  rw [he, logDeriv_mul
    (f := fun w : ℂ => 2 * Complex.exp (-Complex.log (2 * Real.pi) * w) * Complex.Gamma w)
    (g := fun w : ℂ => Complex.cos ((Real.pi / 2 : ℂ) * w))
    z hterm hc (hde.mul hdg) (by fun_prop),
    logDeriv_mul (f := fun w : ℂ => 2 * Complex.exp (-Complex.log (2 * Real.pi) * w))
      (g := Complex.Gamma) z hpart hg hde hdg,
    logDeriv_const_mul z 2 (by norm_num), exp_linear,
    cos_linear _ _ hc]
  rw [show (Real.pi / 2 : ℂ) * z = (Real.pi : ℂ) * z / 2 by ring]
  ring

theorem reflection_eq {z : ℂ} (him : z.im ≠ 0) (hz : riemannZeta z ≠ 0) :
    logDeriv riemannZeta z = -logDeriv riemannZeta (1 - z) + Complex.log (2 * Real.pi) -
      logDeriv Complex.Gamma z + (Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * z / 2) := by
  rw [ZetaLogDerivativeReflection.reflection_eq him hz, prefactor_logDeriv him]
  ring

end HardyNearZeros.ZetaLogDerivativeFunctional
end
end

/-! ## HardyNearZeros.ZetaReflectionBound -/
section




/-! The functional-equation correction is O(log height) on the bounded
right strip, using only the explicitly supplied C02 sector estimate. -/
noncomputable section
namespace HardyNearZeros.ZetaReflectionBound

def correction (s : ℂ) : ℂ := Complex.log (2 * Real.pi) - logDeriv Complex.Gamma s +
  (Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2)

theorem exists_bound (hΓ : GammaRightStripBound.StirlingEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 → 4 ≤ |s.im| →
      ‖correction s‖ ≤ K * Real.log |s.im| := by
  obtain ⟨G, hG, hgb⟩ := GammaRightStripBound.exists_gamma_bound hΓ
  refine ⟨G + 2 * ‖Complex.log (2 * Real.pi)‖ + 3 * Real.pi, by positivity, ?_⟩
  intro s hlo hhi him
  have hi : 1 ≤ |((Real.pi : ℂ) * s / 2).im| := by
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_gt_three]
  have ht := HardySupport.ComplexTangentBound.norm_le_three hi
  have hp : ‖(Real.pi / 2 : ℂ)‖ = Real.pi / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have htan : ‖(Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤ 3 * Real.pi / 2 := by
    rw [norm_mul, hp]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.pi / 2 by positivity)]
  have hg := hgb s hlo hhi him
  have hh : ‖correction s‖ ≤ ‖Complex.log (2 * Real.pi)‖ +
      ‖logDeriv Complex.Gamma s‖ + ‖(Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ :=
    (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  have hscale := mul_le_mul_of_nonneg_left (GammaRightStripBound.log_height_ge_half him)
    (show 0 ≤ 2 * ‖Complex.log (2 * Real.pi)‖ + 3 * Real.pi by positivity)
  nlinarith [hh, hg, htan, hscale]

theorem reflected_nonzero {s : ℂ} (him : s.im ≠ 0) (hs : riemannZeta s ≠ 0) :
    riemannZeta (1 - s) ≠ 0 := by
  rw [ZetaMultiplicityReflection.functional_eq him]
  exact mul_ne_zero (ZetaMultiplicityReflection.prefactor_ne_zero him) hs

theorem reflection_eq {s : ℂ} (him : s.im ≠ 0) (hs : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = -logDeriv riemannZeta (1 - s) + correction (1 - s) := by
  have hwim : (1 - s).im ≠ 0 := by simpa using neg_ne_zero.mpr him
  have hh := ZetaLogDerivativeFunctional.reflection_eq hwim (reflected_nonzero him hs)
  rw [show 1 - (1 - s) = s by ring] at hh
  dsimp [correction]
  linear_combination hh

end HardyNearZeros.ZetaReflectionBound
end
end
