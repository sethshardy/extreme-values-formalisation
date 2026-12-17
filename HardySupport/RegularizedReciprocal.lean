import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic
import HardySupport.SeriesInterchange

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.JensenFiniteZeros -/
section



/-! A finite multiplicity bound from Mathlib's Jensen formula.

The function, its centre value, boundary majorant and finite orders are
explicit hypotheses. Applications must establish them for the actual function.
-/
noncomputable section

namespace HardySupport.JensenFiniteZeros
open Metric Real MeromorphicOn

def term (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℝ :=
  (divisor f (closedBall c R) z : ℝ) * Real.log (R * ‖c - z‖⁻¹)

theorem divisor_center_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    divisor f (closedBall c R) c = 0 := by
  have hm : c ∈ closedBall c R := by simp [hR.le]
  rw [divisor_apply hf.meromorphicOn hm, (hf c hm).meromorphicOrderAt_eq,
    analyticOrderAt_eq_zero.2 (Or.inr hc)]
  simp

theorem sum_eq_circleAverage_sub {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    (∑ᶠ z, term f c R z) = circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
  have hmabs : MeromorphicOn f (closedBall c |R|) := by
    simpa only [abs_of_pos hR] using hf.meromorphicOn
  have hj := @MeromorphicOn.circleAverage_log_norm c R f hR.ne' hmabs
  rw [abs_of_pos hR] at hj
  have hm : c ∈ closedBall c R := by simp [hR.le]
  rw [divisor_center_zero hR hf hc, Int.cast_zero, zero_mul, add_zero,
    (hf c hm).meromorphicTrailingCoeffAt_of_ne_zero hc] at hj
  exact eq_sub_of_add_eq (by simpa only [term] using hj.symm)

theorem term_nonneg {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (z : ℂ) :
    0 ≤ term f c R z := by
  let D := divisor f (closedBall c R)
  by_cases hz : D z = 0
  · simp [term, D, hz]
  have hzR : z ∈ closedBall c R := D.supportWithinDomain hz
  have hzc : z ≠ c := by
    intro he
    subst z
    exact hz (divisor_center_zero hR hf hc)
  have hd : 0 < ‖c - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc.symm)
  have hdR : ‖c - z‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hzR
  have hlog : 0 ≤ Real.log (R * ‖c - z‖⁻¹) := by
    apply Real.log_nonneg
    simpa only [div_eq_mul_inv] using (le_div_iff₀ hd).2 (by simpa using hdR)
  exact mul_nonneg (by exact_mod_cast hf.divisor_nonneg z) hlog

theorem term_finiteSupport (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (Function.support (term f c R)).Finite := by
  apply ((divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)).subset
  intro z hz
  change divisor f (closedBall c R) z ≠ 0
  intro hzero
  exact hz (by simp [term, hzero])

theorem divisor_eq_order {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hzR : z ∈ closedBall c R)
    (ho : analyticOrderAt f z ≠ ⊤) :
    divisor f (closedBall c R) z = ((analyticOrderAt f z).toNat : ℤ) := by
  rw [divisor_apply hf.meromorphicOn hzR, (hf z hzR).meromorphicOrderAt_eq,
    ← ENat.coe_toNat ho]
  change (((analyticOrderAt f z).toNat : ℤ) : WithTop ℤ).untop₀ =
    ((analyticOrderAt f z).toNat : ℤ)
  rfl

theorem weighted_count_le {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (hM : 1 ≤ M) (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c r ∧ f z = 0)
    (horder : ∀ z ∈ S, analyticOrderAt f z ≠ ⊤) :
    ((∑ z ∈ S, (analyticOrderAt f z).toNat : ℕ) : ℝ) * Real.log (R / r) ≤
      Real.log M - Real.log ‖f c‖ := by
  classical
  have hR : 0 < R := hr.trans hrR
  have hsum : (∑ z ∈ S, ((analyticOrderAt f z).toNat : ℝ) * Real.log (R / r)) ≤
      ∑ z ∈ S, term f c R z := by
    apply Finset.sum_le_sum
    intro z hz
    have hzsmall := (hS z hz).1
    have hzR := closedBall_subset_closedBall hrR.le hzsmall
    have hzc : z ≠ c := by intro he; exact hc (he ▸ (hS z hz).2)
    have hd : 0 < ‖c - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc.symm)
    have hdr : ‖c - z‖ ≤ r := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hzsmall
    unfold term
    rw [divisor_eq_order hf hzR (horder z hz), Int.cast_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hh := Real.log_le_log (div_pos hR hr)
      (div_le_div_of_nonneg_left hR.le hd hdr)
    simpa only [div_eq_mul_inv] using hh
  have hfinite := term_finiteSupport f c R
  let K := S ∪ hfinite.toFinset
  have hsupport : Function.support (term f c R) ⊆ K := by
    intro z hz
    exact Finset.mem_union.2 (Or.inr (Set.Finite.mem_toFinset hfinite |>.2 hz))
  have hsumall : (∑ z ∈ S, term f c R z) ≤ ∑ᶠ z, term f c R z := by
    rw [finsum_eq_sum_of_support_subset (term f c R) hsupport]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
      (fun z _ _ => term_nonneg hR hf hc z)
  have hfsphere : MeromorphicOn f (sphere c |R|) := by
    simpa only [abs_of_pos hR] using (hf.mono sphere_subset_closedBall).meromorphicOn
  have hi : CircleIntegrable (fun z => Real.log ‖f z‖) c R :=
    circleIntegrable_log_norm_meromorphicOn hfsphere
  have havg : circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
    apply circleAverage_mono_on_of_le_circle hi
    intro z hz
    have hz' : z ∈ sphere c R := by simpa only [abs_of_pos hR] using hz
    by_cases hzero : f z = 0
    · simpa [hzero] using Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.2 hzero) (hbound z hz')
  have hh := (hsum.trans hsumall).trans
    ((sum_eq_circleAverage_sub hR hf hc).trans_le (sub_le_sub_right havg _))
  simpa only [Nat.cast_sum, Finset.sum_mul] using hh

end HardySupport.JensenFiniteZeros
end
end

/-! ## HardySupport.RegularizedReciprocal -/
section


/-! Uniform finite lattice bounds with a positive regularising denominator.
The estimate allows the centre to be an integer; no separation assumption is used. -/
noncomputable section
open scoped BigOperators
namespace HardySupport.RegularizedReciprocal

def spike (h : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 / h else 1 / (n : ℝ)

theorem spike_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 ≤ spike h n := by
  unfold spike
  split_ifs <;> positivity

theorem spike_sum_le {U h : ℝ} (hU : 1 ≤ U) (hh : 0 < h) :
    (∑ n ∈ Finset.range (⌊U⌋₊ + 1), spike h n) ≤ 1 / h + 1 + Real.log U := by
  have he : Finset.range (⌊U⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊U⌋₊) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp)]
  have hs : (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, spike h n) = ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, 1 / (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact if_neg (by have := (Finset.mem_Icc.mp hn).1; omega)
  rw [hs]
  simp only [spike, ite_true, ↓reduceIte]
  have hb := HardySupport.reciprocal_sum_le_log (Finset.Icc 1 ⌊U⌋₊) hU (by rfl)
  linarith only [hb]

theorem mapped_sum_le {U h : ℝ} (hU : 1 ≤ U) (hh : 0 < h)
    (s : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℝ)
    (hm : ∀ n ∈ s, m n ≤ ⌊U⌋₊)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, m a = m b → a = b)
    (hf : ∀ n ∈ s, f n ≤ spike h (m n)) :
    (∑ n ∈ s, f n) ≤ 1 / h + 1 + Real.log U := by
  classical
  calc
    _ ≤ ∑ n ∈ s, spike h (m n) := Finset.sum_le_sum hf
    _ = ∑ j ∈ s.image m, spike h j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (⌊U⌋₊ + 1), spike h j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (by have := hm n hn; omega)
      · intro j hj hn
        exact spike_nonneg hh j
    _ ≤ _ := spike_sum_le hU hh

theorem lattice_sum_le {U a h : ℝ} (hU : 1 ≤ U) (ha : 0 ≤ a) (haU : a ≤ U) (hh : 0 < h)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ ⌊U⌋₊) :
    (∑ n ∈ s, 1 / (|a - (n : ℝ)| + h)) ≤ 2 / h + 2 * (1 + Real.log U) := by
  classical
  let k : ℕ := ⌊a⌋₊
  let l := s.filter (fun n => n ≤ k)
  let r := s.filter (fun n => k < n)
  have hk : (k : ℝ) ≤ a := Nat.floor_le ha
  have hkU : k ≤ ⌊U⌋₊ := Nat.floor_mono haU
  have hk1 : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  have hl := mapped_sum_le hU hh l (fun n => k - n) (fun n => 1 / (|a - (n : ℝ)| + h))
    (fun n hn => (Nat.sub_le k n).trans hkU)
    (by intro n hn m hm he; dsimp only at he; have := (Finset.mem_filter.mp hn).2; have := (Finset.mem_filter.mp hm).2; omega)
    (by
      intro n hn
      have hnk := (Finset.mem_filter.mp hn).2
      by_cases hz : k - n = 0
      · rw [spike, if_pos hz]
        exact div_le_div_of_nonneg_left (by norm_num) hh (le_add_of_nonneg_left (abs_nonneg _))
      · rw [spike, if_neg hz]
        have hm0 : (0 : ℝ) < (k - n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        apply div_le_div_of_nonneg_left (by norm_num) hm0
        rw [Nat.cast_sub hnk]
        linarith only [hk, le_abs_self (a - (n : ℝ)), hh])
  have hr := mapped_sum_le hU hh r (fun n => n - (k + 1)) (fun n => 1 / (|a - (n : ℝ)| + h))
    (fun n hn => (Nat.sub_le n _).trans (hs n (Finset.mem_filter.mp hn).1))
    (by intro n hn m hm he; dsimp only at he; have := (Finset.mem_filter.mp hn).2; have := (Finset.mem_filter.mp hm).2; omega)
    (by
      intro n hn
      have hkn : k + 1 ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
      by_cases hz : n - (k + 1) = 0
      · rw [spike, if_pos hz]
        exact div_le_div_of_nonneg_left (by norm_num) hh (le_add_of_nonneg_left (abs_nonneg _))
      · rw [spike, if_neg hz]
        have hm0 : (0 : ℝ) < (n - (k + 1) : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        apply div_le_div_of_nonneg_left (by norm_num) hm0
        rw [Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
        linarith only [hk1, neg_le_abs (a - (n : ℝ)), hh])
  have he : l ∪ r = s := by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_union.mp hn with hn | hn
      · exact (Finset.mem_filter.mp hn).1
      · exact (Finset.mem_filter.mp hn).1
    · intro hn
      by_cases hnk : n ≤ k
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn, hnk⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn, by omega⟩))
  have hd : Disjoint l r := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have := (Finset.mem_filter.mp hn).2
    have := (Finset.mem_filter.mp hm).2
    omega
  rw [← he, Finset.sum_union hd]
  dsimp only at hl hr
  calc
    _ ≤ (1 / h + 1 + Real.log U) + (1 / h + 1 + Real.log U) := add_le_add hl hr
    _ = _ := by ring

theorem scaled_lattice_sum_le {U A d h : ℝ} (hU : 1 ≤ U) (hA : 0 ≤ A)
    (hd : 0 < d) (hAU : A / d ≤ U) (hh : 0 < h)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ ⌊U⌋₊) :
    (∑ n ∈ s, 1 / (|A - d * (n : ℝ)| + h)) ≤ 2 / h + (2 / d) * (1 + Real.log U) := by
  have hb := lattice_sum_le hU (div_nonneg hA hd.le) hAU (div_pos hh hd) s hs
  have he (n : ℕ) : 1 / (|A - d * (n : ℝ)| + h) =
      (1 / d) * (1 / (|A / d - (n : ℝ)| + h / d)) := by
    have ht : A - d * (n : ℝ) = d * (A / d - (n : ℝ)) := by field_simp
    rw [ht, abs_mul, abs_of_pos hd]
    field_simp
    <;> ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 / d by positivity)
  convert hm using 1 <;> field_simp <;> ring

end HardySupport.RegularizedReciprocal
end
end
