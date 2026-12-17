import HardyNearZeros.Numerator1Ranges
import HardyNearZeros.Numerator2ShiftProducts
import HardyNearZeros.Numerator2LocalCurvature

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2RectangularGCD -/
section


/-! Rectangular finite gcd reindexing. The gcd is bounded by the second
index, so the k and n cutoffs need not coincide. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2RectangularGCD
open Numerator1GCD (mul_mem_iff)

theorem fiber {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) {e : ℕ} (he : 0 < e)
    (F : ℕ → ℕ → ℂ) :
    (∑ p ∈ (positiveIntegersUpTo X ×ˢ positiveIntegersUpTo Y).filter
      (fun p : ℕ × ℕ => Nat.gcd p.1 p.2 = e), F p.1 p.2) =
      ∑ j ∈ positiveIntegersUpTo (X / (e : ℝ)),
        ∑ b ∈ positiveIntegersUpTo (Y / (e : ℝ)),
          if Nat.Coprime j b then F (e * j) (e * b) else 0 := by
  classical
  rw [← Finset.sum_product' (positiveIntegersUpTo (X / (e : ℝ)))
    (positiveIntegersUpTo (Y / (e : ℝ)))
    (fun j b => if Nat.Coprime j b then F (e * j) (e * b) else 0), ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun p _ => (e * p.1, e * p.2))
  · intro p hp
    obtain ⟨hp, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hj, hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mul_mem_iff hX he).mpr hj, (mul_mem_iff hY he).mpr hb⟩,
        by simp only [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]⟩
  · intro p hp q hq hh
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.fst hh))
      (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.snd hh))
  · intro p hp
    obtain ⟨hp, hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hj, hb⟩ := Finset.mem_product.mp hp
    have hje : e ∣ p.1 := hg ▸ Nat.gcd_dvd_left p.1 p.2
    have hbe : e ∣ p.2 := hg ▸ Nat.gcd_dvd_right p.1 p.2
    have hjE := Nat.mul_div_cancel' hje
    have hbE := Nat.mul_div_cancel' hbe
    refine ⟨(p.1 / e, p.2 / e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mul_mem_iff hX he).mp (hjE.symm ▸ hj), (mul_mem_iff hY he).mp (hbE.symm ▸ hb)⟩, ?_⟩,
      Prod.ext hjE hbE⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left he
    rw [← Nat.gcd_mul_left, hjE, hbE, hg, mul_one]
  · intro p hp; rfl

theorem sum_gcd {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (F : ℕ → ℕ → ℂ) :
    (∑ k ∈ positiveIntegersUpTo X, ∑ n ∈ positiveIntegersUpTo Y, F k n) =
      ∑ e ∈ positiveIntegersUpTo Y,
        ∑ j ∈ positiveIntegersUpTo (X / (e : ℝ)),
          ∑ b ∈ positiveIntegersUpTo (Y / (e : ℝ)),
            if Nat.Coprime j b then F (e * j) (e * b) else 0 := by
  classical
  have hh : (∑ p ∈ positiveIntegersUpTo X ×ˢ positiveIntegersUpTo Y, F p.1 p.2) =
      ∑ e ∈ positiveIntegersUpTo Y,
        ∑ p ∈ (positiveIntegersUpTo X ×ˢ positiveIntegersUpTo Y).filter
          (fun p : ℕ × ℕ => Nat.gcd p.1 p.2 = e), F p.1 p.2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hk, hn⟩ := Finset.mem_product.mp hp
    have hn0 : 0 < p.2 := (Finset.mem_Icc.mp hn).1
    have hmem : Nat.gcd p.1 p.2 ∈ positiveIntegersUpTo Y := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_right p.1 hn0,
        (Nat.gcd_le_right p.1 hn0).trans (Finset.mem_Icc.mp hn).2⟩
    symm
    rw [Finset.sum_eq_single (Nat.gcd p.1 p.2)]
    · simp
    · intro e he hne; exact if_neg (Ne.symm hne)
    · simp [hmem]
  rw [← Finset.sum_product' (positiveIntegersUpTo X) (positiveIntegersUpTo Y) F, hh]
  apply Finset.sum_congr rfl
  intro e he
  exact fiber hX hY (Finset.mem_Icc.mp he).1 F

end HardyNearZeros.Numerator2RectangularGCD
end
end

/-! ## HardyNearZeros.Numerator2WeightedHarmonic -/
section



/-! P2's weighted harmonic sum. This is a finite prime-product expansion
and an exact reindexing of multiples, with no analytic admission. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2WeightedHarmonic
open Numerator2EulerFactors Numerator2PrimeWeights Numerator2EulerBounds
open Numerator2ShiftFactors Numerator2ShiftProducts

def divisorProduct (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ p ∈ s, (1 + if p ∣ k then a p else 0)

theorem prime_prod_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    (∏ p ∈ s, p) ∣ k ↔ ∀ p ∈ s, p ∣ k := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem id hp) h
  · exact Finset.prod_primes_dvd k (fun p hp => (hs p hp).prime)

theorem conditional_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (a : ℕ → ℝ) (k : ℕ) :
    (∏ p ∈ s, if p ∣ k then a p else 0) =
      if (∏ p ∈ s, p) ∣ k then ∏ p ∈ s, a p else 0 := by
  classical
  by_cases hd : (∏ p ∈ s, p) ∣ k
  · rw [if_pos hd]
    apply Finset.prod_congr rfl
    intro p hp
    exact if_pos ((prime_prod_dvd_iff s hs k).mp hd p hp)
  · rw [if_neg hd]
    have hh : ∃ p ∈ s, ¬p ∣ k := by
      by_contra! hall
      exact hd ((prime_prod_dvd_iff s hs k).mpr hall)
    obtain ⟨p, hp, hpk⟩ := hh
    exact Finset.prod_eq_zero hp (if_neg hpk)

theorem divisorProduct_expansion (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (a : ℕ → ℝ) (k : ℕ) :
    divisorProduct s a k = ∑ t ∈ s.powerset,
      (∏ p ∈ t, a p) * (if (∏ p ∈ t, p) ∣ k then 1 else 0) := by
  classical
  unfold divisorProduct
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t ht
  rw [conditional_prod t (fun p hp => hs p (Finset.mem_powerset.mp ht hp)) a k]
  split_ifs <;> simp

theorem reciprocal_multiples {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) :
    (∑ k ∈ positiveIntegersUpTo X, if d ∣ k then 1 / (k : ℝ) else 0) ≤
      (1 + Real.log X) / (d : ℝ) := by
  classical
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have heq : (∑ k ∈ positiveIntegersUpTo X, if d ∣ k then 1 / (k : ℝ) else 0) =
      ∑ l ∈ positiveIntegersUpTo (X / (d : ℝ)), 1 / ((d : ℝ) * (l : ℝ)) := by
    have hh := congrArg Complex.re (Numerator1Multiples.sum_multiples (by linarith : 0 ≤ X) hd
      (fun k => ((1 / (k : ℝ) : ℝ) : ℂ)))
    simpa only [Complex.re_sum, apply_ite, Complex.ofReal_re, Complex.zero_re, Nat.cast_mul] using hh
  have hsub : positiveIntegersUpTo (X / (d : ℝ)) ⊆ Finset.Icc 1 ⌊X⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (div_le_self (by linarith : 0 ≤ X) hd1))
  rw [heq]
  calc
    _ = (1 / (d : ℝ)) * ∑ l ∈ positiveIntegersUpTo (X / (d : ℝ)), 1 / (l : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [one_div, mul_inv_rev]
      ring
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log X) :=
      mul_le_mul_of_nonneg_left (HardySupport.reciprocal_sum_le_log _ hX hsub) (by positivity)
    _ = _ := by ring

theorem divisorProduct_harmonic_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (a : ℕ → ℝ) (ha : ∀ p ∈ s, 0 ≤ a p) {X : ℝ} (hX : 1 ≤ X) :
    (∑ k ∈ positiveIntegersUpTo X, divisorProduct s a k / (k : ℝ)) ≤
      (1 + Real.log X) * ∏ p ∈ s, (1 + a p / (p : ℝ)) := by
  classical
  have hterm (t : Finset ℕ) (ht : t ∈ s.powerset) :
      (∑ k ∈ positiveIntegersUpTo X,
        (∏ p ∈ t, a p) * (if (∏ p ∈ t, p) ∣ k then 1 else 0) / (k : ℝ)) ≤
      (1 + Real.log X) * ∏ p ∈ t, (a p / (p : ℝ)) := by
    have hts := Finset.mem_powerset.mp ht
    have hd : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => (hs p (hts hp)).pos)
    have ha0 : 0 ≤ ∏ p ∈ t, a p := Finset.prod_nonneg (fun p hp => ha p (hts hp))
    have hh := mul_le_mul_of_nonneg_left (reciprocal_multiples hX hd) ha0
    calc
      _ = (∏ p ∈ t, a p) *
          ∑ k ∈ positiveIntegersUpTo X, if (∏ p ∈ t, p) ∣ k then 1 / (k : ℝ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        split_ifs <;> simp [div_eq_mul_inv]
      _ ≤ (∏ p ∈ t, a p) * ((1 + Real.log X) / ((∏ p ∈ t, p : ℕ) : ℝ)) := hh
      _ = _ := by rw [Finset.prod_div_distrib, Nat.cast_prod]; ring
  calc
    _ = ∑ k ∈ positiveIntegersUpTo X, ∑ t ∈ s.powerset,
        (∏ p ∈ t, a p) * (if (∏ p ∈ t, p) ∣ k then 1 else 0) / (k : ℝ) := by
      simp only [divisorProduct_expansion s hs a, Finset.sum_div]
    _ = ∑ t ∈ s.powerset, ∑ k ∈ positiveIntegersUpTo X,
        (∏ p ∈ t, a p) * (if (∏ p ∈ t, p) ∣ k then 1 else 0) / (k : ℝ) := Finset.sum_comm
    _ ≤ ∑ t ∈ s.powerset, (1 + Real.log X) * ∏ p ∈ t, (a p / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.mul_sum, ← Finset.prod_one_add]

theorem plus_div_le_defect (N : ℝ) {p : ℕ} (hp : p.Prime) :
    plus N p / (p : ℝ) ≤ defect N p := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have heq : defect N p = plus N p / ((p : ℝ) - 1) := by
    rw [defect_eq N hp]
    unfold plus
    rw [div_div]
  rw [heq]
  exact div_le_div_of_nonneg_left (plus_nonneg N p) (by linarith) (by linarith)

theorem reciprocal_budget_le_one {N : ℝ} (hL : 8 ≤ resonatorL N) (Q : ℕ) :
    (∑ p ∈ indices N Q, plus N p / (p : ℝ)) ≤ 1 := by
  have h1 := Finset.sum_le_sum (s := indices N Q)
    (fun p hp => plus_div_le_defect N (prime_of_index hp))
  have h2 := (defect_sum_le N Q).trans (defectBudget_le (by linarith : 2 ≤ resonatorL N))
  have h3 : 4 / resonatorL N ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact h1.trans (h2.trans h3)

theorem reciprocal_product_le_exp {N : ℝ} (hL : 8 ≤ resonatorL N) (Q : ℕ) :
    (∏ p ∈ indices N Q, (1 + plus N p / (p : ℝ))) ≤ Real.exp 1 := by
  calc
    _ ≤ ∏ p ∈ indices N Q, Real.exp (plus N p / (p : ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have ha := plus_nonneg N p
        positivity
      · intro p hp
        linarith [Real.add_one_le_exp (plus N p / (p : ℝ))]
    _ = Real.exp (∑ p ∈ indices N Q, plus N p / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (reciprocal_budget_le_one hL Q)

theorem baseProduct_harmonic_le {N X : ℝ} (hL : 8 ≤ resonatorL N) (hX : 1 ≤ X) (Q : ℕ) :
    (∑ k ∈ positiveIntegersUpTo X, baseProduct N Q k / (k : ℝ)) ≤
      Real.exp 1 * (1 + Real.log X) := by
  have heq (k : ℕ) : baseProduct N Q k = divisorProduct (indices N Q) (plus N) k := by
    classical
    unfold baseProduct divisorProduct
    apply Finset.prod_congr rfl
    intro p hp
    unfold baseFactor
    split_ifs <;> simp
  simp_rw [heq]
  have hh := divisorProduct_harmonic_le (indices N Q) (fun p hp => prime_of_index hp)
    (plus N) (fun p _ => plus_nonneg N p) hX
  have hm := mul_le_mul_of_nonneg_left (reciprocal_product_le_exp hL Q)
    (show 0 ≤ 1 + Real.log X by linarith [Real.log_nonneg hX])
  exact hh.trans (by simpa only [mul_comm] using hm)

end HardyNearZeros.Numerator2WeightedHarmonic
end
end

/-! ## HardyNearZeros.Numerator2CandidateCurvature -/
section




/-! The complete finite P2 candidate's curvature estimate. The local
derivatives are summed using the proved weighted harmonic bound. -/
noncomputable section
open scoped BigOperators Topology
namespace HardyNearZeros.Numerator2CandidateCurvature
open Filter Numerator2Candidate Numerator2ShiftProducts Numerator2WeightedHarmonic
open Numerator2EndpointBounds Numerator2LocalCurvature
open Numerator1PositiveSlice (coprimeIndices)

def curvatureConstant : ℝ := 88 * (Real.exp 1) ^ 2 / Real.pi

theorem curvatureConstant_pos : 0 < curvatureConstant := by
  unfold curvatureConstant
  positivity

theorem upperCutoff_le_height {T c : ℝ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {e : ℕ} (he : 1 ≤ (e : ℝ)) : upperCutoff T c e ≤ T := by
  have hT0 : 0 ≤ T := by linarith
  calc
    _ ≤ (T / Real.pi) ^ (1 - c) := div_le_self (Real.rpow_nonneg (by positivity) _) he
    _ ≤ T ^ (1 - c) := Real.rpow_le_rpow (by positivity)
      (div_le_self hT0 (by linarith [Real.pi_gt_three])) (by linarith)
    _ ≤ T := Real.rpow_le_self_of_one_le hT (by linarith)

theorem positive_indices_mono {X Y : ℝ} (hXY : X ≤ Y) :
    positiveIntegersUpTo X ⊆ positiveIntegersUpTo Y :=
  Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hXY)

theorem weighted_sum_norm_le {N T C : ℝ} (hL : 8 ≤ resonatorL N) (hT : 1 ≤ T)
    (hC : 0 ≤ C) (Q : ℕ) {s : Finset ℕ} (hs : s ⊆ positiveIntegersUpTo T)
    (f : ℕ → ℂ) (hf : ∀ k ∈ s, ‖f k‖ ≤ C * (baseProduct N Q k / (k : ℝ))) :
    ‖∑ k ∈ s, f k‖ ≤ C * (Real.exp 1 * (1 + Real.log T)) := by
  calc
    _ ≤ ∑ k ∈ s, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, C * (baseProduct N Q k / (k : ℝ)) := Finset.sum_le_sum hf
    _ = C * ∑ k ∈ s, baseProduct N Q k / (k : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ∑ k ∈ positiveIntegersUpTo T, baseProduct N Q k / (k : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun k _ _ => div_nonneg (baseProduct_nonneg N Q k) (Nat.cast_nonneg k))
    _ ≤ _ := mul_le_mul_of_nonneg_left (baseProduct_harmonic_le hL hT Q) hC

theorem eventually_block_curvature {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      ∀ d e : ℕ, 1 ≤ (e : ℝ) → ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
        ‖(block N T c d e).second δ‖ ≤ curvatureConstant * T * (Real.log T) ^ 3 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_euler_buffers he,
    eventually_g1_second he hc hc1, eventually_g2_second he hc hc1]
    with T hT hEuler hg1 hg2
  intro N hN hNT d e he1 δ hδ
  obtain ⟨hlogT, hbudget⟩ := hEuler
  obtain ⟨hL, hE, hcap⟩ := hbudget N hN hNT
  let C := 22 * Real.exp 1 / Real.pi * T * (Real.log T) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hupper := upperCutoff_le_height hT.le hc.le hc1.le he1
  have hbulk : bulkCutoff T c e ≤ T :=
    (bulkCutoff_le_upperCutoff (by linarith : 0 ≤ T) hc1.le e).trans hupper
  have hbulk_sub := positive_indices_mono hbulk
  have hhigh_sub : highIndices T c e ⊆ positiveIntegersUpTo T :=
    (Finset.filter_subset _ _).trans (positive_indices_mono hupper)
  have h1 := weighted_sum_norm_le hL hT.le hC (d * e) hbulk_sub
    (fun k => (g1 N T (d * e) k).second δ) (by
      intro k hk
      have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hkcut : (k : ℝ) ≤ bulkCutoff T c e :=
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ ⌊bulkCutoff T c e⌋₊).trans
          (Nat.floor_le (by
            have he0 : 0 < (e : ℝ) := by linarith
            exact (div_pos (Real.rpow_pos_of_pos (by positivity : 0 < T / (2 * Real.pi)) _) he0).le))
      convert hg1 N hN hNT (d * e) e k he1 hk1 hkcut δ hδ using 1
      dsimp [C, upperEndpoint]
      ring)
  have h2 := weighted_sum_norm_le hL hT.le hC (d * e) hhigh_sub
    (fun k => (g2 N T c (d * e) e k).second δ) (by
      intro k hk
      obtain ⟨hk, hlow⟩ := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hkcut : (k : ℝ) ≤ upperCutoff T c e :=
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ ⌊upperCutoff T c e⌋₊).trans
          (Nat.floor_le (by
            have he0 : 0 < (e : ℝ) := by linarith
            exact (div_pos (Real.rpow_pos_of_pos (by positivity : 0 < T / Real.pi) _) he0).le))
      convert hg2 N hN hNT (d * e) e k he1 hk1 hlow.le hkcut δ hδ using 1
      dsimp [C, upperEndpoint]
      ring)
  change ‖(∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e), (g1 N T (d * e) k).second δ) +
    ∑ k ∈ highIndices T c e, (g2 N T c (d * e) e k).second δ‖ ≤ _
  calc
    _ ≤ ‖∑ k ∈ positiveIntegersUpTo (bulkCutoff T c e), (g1 N T (d * e) k).second δ‖ +
        ‖∑ k ∈ highIndices T c e, (g2 N T c (d * e) e k).second δ‖ := norm_add_le _ _
    _ ≤ 2 * (C * (Real.exp 1 * (1 + Real.log T))) := by linarith
    _ ≤ 4 * C * Real.exp 1 * Real.log T := by
      nlinarith [mul_nonneg (mul_nonneg hC (Real.exp_pos 1).le) (show 0 ≤ Real.log T - 1 by linarith)]
    _ = _ := by dsimp [C, curvatureConstant]; ring

theorem model_second_norm_le (N T c δ : ℝ) :
    ‖(model N T c).second δ‖ ≤ ∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
      ∑ e ∈ coprimeIndices N d, resonatorCoeff N e / Real.sqrt (e : ℝ) *
        ‖(block N T c d e).second δ‖ := by
  change ‖-(∑ d ∈ positiveIntegersUpTo N, (((resonatorCoeff N d) ^ 2 : ℝ) : ℂ) *
    ∑ e ∈ coprimeIndices N d, ((resonatorCoeff N e / Real.sqrt (e : ℝ) : ℝ) : ℂ) *
      (block N T c d e).second δ)‖ ≤ _
  rw [norm_neg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (resonatorCoeff_nonneg N e) (Real.sqrt_nonneg _))]

theorem model_curvature_of_block {N T c K δ : ℝ}
    (hblock : ∀ d ∈ positiveIntegersUpTo N, ∀ e ∈ coprimeIndices N d,
      ‖(block N T c d e).second δ‖ ≤ K) :
    ‖(model N T c).second δ‖ ≤ K * resonatorGain N := by
  apply (model_second_norm_le N T c δ).trans
  calc
    _ ≤ ∑ d ∈ positiveIntegersUpTo N, (resonatorCoeff N d) ^ 2 *
        ∑ e ∈ coprimeIndices N d, resonatorCoeff N e / Real.sqrt (e : ℝ) * K := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left (hblock d hd e he)
        (div_nonneg (resonatorCoeff_nonneg N e) (Real.sqrt_nonneg _))
    _ = _ := by
      simp only [resonatorGain, coprimeIndices, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      ring

theorem eventually_model_curvature {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T ^ epsilon ≤ N → N ≤ T →
      ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
        ‖(model N T c).second δ‖ ≤ curvatureConstant * T * (Real.log T) ^ 3 * resonatorGain N := by
  filter_upwards [eventually_block_curvature he hc hc1] with T hb
  intro N hN hNT δ hδ
  apply model_curvature_of_block
  intro d hd e he
  have he1 : 1 ≤ (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  exact hb N hN hNT d e he1 δ hδ

theorem uniform_model_curvature {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → T ^ epsilon ≤ N → N ≤ T →
      ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
        ‖(model N T c).second δ‖ ≤ curvatureConstant * T * (Real.log T) ^ 3 * resonatorGain N := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_model_curvature he hc hc1)
  exact ⟨max 2 T1, le_max_left _ _, fun T N hT hN hNT δ hδ =>
    hT1 T ((le_max_right _ _).trans hT) N hN hNT δ hδ⟩

theorem uniform_model_bounds {epsilon c : ℝ} (he : 0 < epsilon)
    (hc : 0 < c) (hc1 : c < 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ T0 : ℝ, 2 ≤ T0 ∧
      ∀ T N : ℝ, T0 ≤ T → T ^ epsilon ≤ N → N ≤ T ^ (1 - c - epsilon) →
        a * T * (Real.log T) ^ 2 * resonatorGain N ≤ ((model N T c).first 0).im ∧
        ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
          ‖(model N T c).second δ‖ ≤ B * T * (Real.log T) ^ 3 * resonatorGain N := by
  have hh := (Numerator2CandidateSlope.eventually_model_slope he hc hc1).and
    (eventually_model_curvature he hc hc1)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp hh
  refine ⟨c * epsilon / (64 * Real.pi), by positivity, curvatureConstant, curvatureConstant_pos,
    max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hNR
  obtain ⟨hs, hcurv⟩ := hT1 T ((le_max_right _ _).trans hT)
  have hT1' : 1 ≤ T := by linarith [(le_max_left 2 T1).trans hT]
  have hNT := hNR.trans (Real.rpow_le_self_of_one_le hT1' (by linarith : 1 - c - epsilon ≤ 1))
  exact ⟨hs N hN hNR, hcurv N hN hNT⟩

end HardyNearZeros.Numerator2CandidateCurvature
end
end
