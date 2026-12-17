import HardyNearZeros.PrimeProgression
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import HardyNearZeros.LandauSampleRectangle
import HardyNearZeros.Numerator2RankinWeights

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator2ResidueSums -/
section



/-! Exact residue-class splitting for the rational additive phase in P2.
The standard Mathlib additive character supplies periodicity and unit norm. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2ResidueSums

def additivePhase (K q n : ℕ) [NeZero q] : ℂ :=
  ZMod.stdAddChar ((K * n : ℕ) : ZMod q)

def primeWeight (t : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((t : ℂ) * Complex.I)

def reducedSum (K q : ℕ) [NeZero q] (x t : ℝ) : ℂ :=
  ∑ n ∈ (positiveIntegersUpTo x).filter (fun n => Nat.Coprime n q),
    primeWeight t n * additivePhase K q n

def ramanujanSum (K q : ℕ) [NeZero q] : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), additivePhase K q a

theorem additivePhase_norm (K q n : ℕ) [NeZero q] : ‖additivePhase K q n‖ = 1 := by
  exact Circle.norm_coe _

theorem additivePhase_mod (K q n : ℕ) [NeZero q] :
    additivePhase K q (n % q) = additivePhase K q n := by
  unfold additivePhase
  congr 1
  simp

theorem additivePhase_formula (K q n : ℕ) [NeZero q] :
    additivePhase K q n = exponentialPhase ((K : ℝ) * (n : ℝ) / (q : ℝ)) := by
  have hh := ZMod.stdAddChar_coe (N := q) ((K * n : ℕ) : ℤ)
  simp only [Int.cast_natCast] at hh
  rw [additivePhase, hh]
  unfold exponentialPhase
  push_cast
  congr 1
  ring

theorem coprime_mod_iff (q n : ℕ) [NeZero q] :
    Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime]
  simp

theorem residue_partition {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (F w : ℕ → ℂ) :
    (∑ a ∈ Finset.range q, F a * ∑ n ∈ s, if n % q = a then w n else 0) =
      ∑ n ∈ s, F (n % q) * w n := by
  classical
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_eq_single (n % q)]
  · simp
  · intro a ha hne
    simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.mod_lt n hq)))

theorem progression_as_mod {q a : ℕ} (ha : a < q) (x t : ℝ) :
    twistedProgressionSum x t a q =
      ∑ n ∈ positiveIntegersUpTo x, if n % q = a then primeWeight t n else 0 := by
  classical
  simp only [twistedProgressionSum, Finset.sum_filter, Nat.ModEq, Nat.mod_eq_of_lt ha, primeWeight]

theorem reducedSum_residue_split (K q : ℕ) [NeZero q] (x t : ℝ) :
    reducedSum K q x t =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        additivePhase K q a * twistedProgressionSum x t a q := by
  classical
  have hh := residue_partition (NeZero.pos q) (positiveIntegersUpTo x)
    (fun a => if Nat.Coprime a q then additivePhase K q a else 0) (primeWeight t)
  rw [Finset.sum_filter]
  calc
    _ = ∑ n ∈ positiveIntegersUpTo x,
        (if Nat.Coprime (n % q) q then additivePhase K q (n % q) else 0) * primeWeight t n := by
      simp only [reducedSum, Finset.sum_filter, coprime_mod_iff, additivePhase_mod]
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> simp [mul_comm]
    _ = ∑ a ∈ Finset.range q,
        (if Nat.Coprime a q then additivePhase K q a else 0) *
          ∑ n ∈ positiveIntegersUpTo x, if n % q = a then primeWeight t n else 0 := hh.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← progression_as_mod (Finset.mem_range.mp ha)]
      split_ifs <;> simp

theorem primeWeight_norm {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖primeWeight t n‖ = ArithmeticFunction.vonMangoldt n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
    simpa only [TwistCalculus.phase, Complex.ofReal_natCast] using TwistCalculus.phase_norm t hn0
  simp only [primeWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hh, mul_one]

end HardyNearZeros.Numerator2ResidueSums
end
end

/-! ## HardyNearZeros.Numerator2CharacterOrthogonality -/
section


/-! Finite character orthogonality and the exact contribution of multiples.
These are arithmetic identities, independent of the classical analytic inputs. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2CharacterOrthogonality
open Numerator2ResidueSums

theorem range_sum_eq_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ a ∈ Finset.range q, f a) = ∑ a : ZMod q, f a := by
  classical
  apply Finset.sum_bij (s := Finset.range q) (t := Finset.univ)
    (fun (a : ℕ) _ => (a : ZMod q))
  · intro a ha; exact Finset.mem_univ _
  · intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using h
  · intro a ha
    exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
  · intro a ha; rfl

theorem full_phase_sum (K q : ℕ) [NeZero q] :
    (∑ a ∈ Finset.range q, additivePhase K q a) = if q ∣ K then (q : ℂ) else 0 := by
  classical
  simp only [additivePhase, Nat.cast_mul]
  rw [range_sum_eq_zmod q (fun a => ZMod.stdAddChar ((K : ZMod q) * a))]
  simpa only [mul_comm, ZMod.card, ZMod.natCast_eq_zero_iff, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift (K : ZMod q) (ZMod.isPrimitive_stdAddChar q)

theorem phase_cancel {q d : ℕ} [NeZero q] (hd : d ∣ q) (K a : ℕ) :
    additivePhase K q (d * a) =
      @additivePhase K (q / d) a ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd)
        (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)))⟩ := by
  letI : NeZero (q / d) := ⟨Nat.ne_of_gt (Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos q) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)))⟩
  rw [additivePhase_formula, additivePhase_formula]
  congr 1
  have he : (q : ℝ) = (d : ℝ) * (q / d : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'
  rw [he, Nat.cast_mul]
  field_simp

theorem sum_multiples {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) (f : ℕ → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), f a) =
      ∑ b ∈ Finset.range (q / d), f (d * b) := by
  classical
  have hd0 := Nat.pos_of_dvd_of_pos hd hq
  symm
  apply Finset.sum_bij (fun b _ => d * b)
  · intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d b⟩
    calc
      d * b < d * (q / d) := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hd0
      _ = q := Nat.mul_div_cancel' hd
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd0 hab
  · intro a ha
    obtain ⟨ha, hda⟩ := Finset.mem_filter.mp ha
    refine ⟨a / d, Finset.mem_range.mpr ?_, Nat.mul_div_cancel' hda⟩
    apply (Nat.mul_lt_mul_left hd0).mp
    simpa [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hd] using Finset.mem_range.mp ha
  · intro a ha; rfl

theorem multiples_phase_sum {q d : ℕ} [NeZero q] (hd : d ∣ q) (K : ℕ) :
    (∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), additivePhase K q a) =
      if q / d ∣ K then ((q / d : ℕ) : ℂ) else 0 := by
  classical
  letI : NeZero (q / d) := ⟨Nat.ne_of_gt (Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos q) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)))⟩
  rw [sum_multiples (NeZero.pos q) hd]
  simp_rw [phase_cancel hd]
  exact full_phase_sum K (q / d)

end HardyNearZeros.Numerator2CharacterOrthogonality
end
end

/-! ## HardyNearZeros.Numerator2PrimePowerWindow -/
section



/-! The non-coprime residue classes in P2. In a half-open interval (Y,X]
with X<=2Y, each prime contributes at most one prime power. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2PrimePowerWindow
open Numerator2ResidueSums

theorem power_gap {p a b : ℕ} (hp : p.Prime) (hab : a < b) :
    2 * (p : ℝ) ^ a ≤ (p : ℝ) ^ b := by
  have hh := pow_le_pow_right₀ (show (1 : ℕ) ≤ p from hp.one_lt.le) (Nat.succ_le_of_lt hab)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hhR : (p : ℝ) ^ (a + 1) ≤ (p : ℝ) ^ b := by exact_mod_cast hh
  rw [pow_succ] at hhR
  nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith) (pow_nonneg (Nat.cast_nonneg p) a)]

theorem power_unique {p a b : ℕ} (hp : p.Prime) {Y X : ℝ}
    (haY : Y < (p : ℝ) ^ a) (haX : (p : ℝ) ^ a ≤ X)
    (hbY : Y < (p : ℝ) ^ b) (hbX : (p : ℝ) ^ b ≤ X) (hXY : X ≤ 2 * Y) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · nlinarith [power_gap hp hab]
  · nlinarith [power_gap hp hba]

theorem minFac_injective {Y X : ℝ} (hXY : X ≤ 2 * Y) {m n : ℕ}
    (hm : IsPrimePow m) (hn : IsPrimePow n) (hmY : Y < (m : ℝ)) (hmX : (m : ℝ) ≤ X)
    (hnY : Y < (n : ℝ)) (hnX : (n : ℝ) ≤ X) (he : m.minFac = n.minFac) : m = n := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff m).mp hm
  obtain ⟨q, b, hq, hb, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  rw [hp.pow_minFac ha.ne', hq.pow_minFac hb.ne'] at he
  subst q
  push_cast at hmY hmX hnY hnX
  have hh := power_unique hp hmY hmX hnY hnX hXY
  rw [hh]

theorem minFac_mem_primeFactors {n q : ℕ} (hn : IsPrimePow n) (hq : 0 < q)
    (hcop : ¬Nat.Coprime n q) : n.minFac ∈ q.primeFactors := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  rw [hp.pow_minFac ha.ne']
  have hnot : ¬Nat.Coprime p q := fun hh => hcop (hh.pow_left a)
  have hdiv : p ∣ q := by
    by_contra hh
    exact hnot (hp.coprime_iff_not_dvd.mpr hh)
  exact Nat.mem_primeFactors.mpr ⟨hp, hdiv, hq.ne'⟩

theorem prime_log_sum_le {q : ℕ} (hq : 0 < q) :
    (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
  have hprod : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hprodR : 0 < ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hprod
  have he := Real.log_prod q.primeFactors (fun p => (p : ℝ)) (fun p hp => by
    change (p : ℝ) ≠ 0
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← Nat.cast_prod] at he
  rw [← he]
  exact Real.log_le_log hprodR (by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

theorem primePower_mass_le (s : Finset ℕ) {Y X : ℝ} {q : ℕ} (hq : 0 < q) (hXY : X ≤ 2 * Y)
    (hs : ∀ n ∈ s, Y < (n : ℝ) ∧ (n : ℝ) ≤ X ∧ IsPrimePow n ∧ ¬Nat.Coprime n q) :
    (∑ n ∈ s, ArithmeticFunction.vonMangoldt n) ≤ Real.log (q : ℝ) := by
  classical
  have hinj : ∀ m ∈ s, ∀ n ∈ s, m.minFac = n.minFac → m = n := by
    intro m hm n hn he
    exact minFac_injective hXY (hs m hm).2.2.1 (hs n hn).2.2.1
      (hs m hm).1 (hs m hm).2.1 (hs n hn).1 (hs n hn).2.1 he
  have hsub : s.image Nat.minFac ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact minFac_mem_primeFactors (hs n hn).2.2.1 hq (hs n hn).2.2.2
  calc
    _ = ∑ p ∈ s.image Nat.minFac, Real.log (p : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      exact if_pos (hs n hn).2.2.1
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ _ := prime_log_sum_le hq

end HardyNearZeros.Numerator2PrimePowerWindow
end
end

/-! ## HardyNearZeros.Numerator2ProgressionApplication -/
section



/-! Applying the already checked progression theorem to P2's reduced
residue classes. Only the GRH specialisations use C09. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2ProgressionApplication
open Numerator2ResidueSums

def progressionMain (q : ℕ) (x t : ℝ) : ℂ :=
  (x : ℂ) ^ (1 + (t : ℂ) * Complex.I) / ((q.totient : ℂ) * (1 + (t : ℂ) * Complex.I))

def reducedInterval (K q : ℕ) [NeZero q] (Y X t : ℝ) : ℂ :=
  ∑ n ∈ ((positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)).filter (fun n => Nat.Coprime n q),
    primeWeight t n * additivePhase K q n

theorem reducedInterval_eq_sub (K q : ℕ) [NeZero q] {Y X : ℝ} (hYX : Y ≤ X) (t : ℝ) :
    reducedInterval K q Y X t = reducedSum K q X t - reducedSum K q Y t := by
  classical
  simp only [reducedInterval, reducedSum, Finset.sum_filter]
  have hsub : positiveIntegersUpTo Y ⊆ positiveIntegersUpTo X :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hYX)
  exact eq_sub_iff_add_eq.mpr
    (Finset.sum_sdiff (f := fun n => if Nat.Coprime n q then primeWeight t n * additivePhase K q n else 0) hsub)

theorem reduced_error_transfer (K q : ℕ) [NeZero q] (x t : ℝ) (z : ℂ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ a ∈ Finset.range q, Nat.Coprime a q →
      ‖twistedProgressionSum x t a q - z‖ ≤ E) :
    ‖reducedSum K q x t - ramanujanSum K q * z‖ ≤ (q : ℝ) * E := by
  classical
  have heq : reducedSum K q x t - ramanujanSum K q * z =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        additivePhase K q a * (twistedProgressionSum x t a q - z) := by
    simp only [reducedSum_residue_split, ramanujanSum, Finset.sum_mul, mul_sub,
      Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖additivePhase K q a * (twistedProgressionSum x t a q - z)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), E := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, additivePhase_norm, one_mul]
      exact h a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) * E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((Finset.card_filter_le (Finset.range q) (fun a => Nat.Coprime a q)).trans_eq (Finset.card_range q))) hE

theorem grh_reduced_prefix (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (K : ℕ) (x t : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.sqrt x →
      ‖reducedSum K q x t - ramanujanSum K q * progressionMain q x t‖ ≤
        C * (q : ℝ) * (1 + |t|) * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hAP⟩ := PrimeProgression.primes_in_progressions hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ K x t hx hqx
  have he := reduced_error_transfer K q x t (progressionMain q x t)
    (show 0 ≤ C * (1 + |t|) * Real.sqrt x * (Real.log x) ^ 2 by positivity)
    (fun a _ ha => hAP x t a q hx (NeZero.pos q) ha hqx)
  convert he using 1; ring

theorem grh_reduced_interval (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (K : ℕ) (Y X t : ℝ), 2 ≤ Y → Y ≤ X → (q : ℝ) ≤ Real.sqrt Y →
      ‖reducedInterval K q Y X t - ramanujanSum K q * (progressionMain q X t - progressionMain q Y t)‖ ≤
        C * (q : ℝ) * (1 + |t|) * Real.sqrt X * (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hprefix⟩ := grh_reduced_prefix hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ K Y X t hY hYX hqY
  have hX : 2 ≤ X := hY.trans hYX
  have hqX := hqY.trans (Real.sqrt_le_sqrt hYX)
  have hlog := Real.log_le_log (by linarith : 0 < Y) hYX
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hsmall : C * (q : ℝ) * (1 + |t|) * Real.sqrt Y * (Real.log Y) ^ 2 ≤
      C * (q : ℝ) * (1 + |t|) * Real.sqrt X * (Real.log X) ^ 2 := by
    gcongr
  have hx := hprefix q K X t hX hqX
  have hy := (hprefix q K Y t hY hqY).trans hsmall
  have heq : reducedInterval K q Y X t - ramanujanSum K q *
      (progressionMain q X t - progressionMain q Y t) =
      (reducedSum K q X t - ramanujanSum K q * progressionMain q X t) -
        (reducedSum K q Y t - ramanujanSum K q * progressionMain q Y t) := by
    rw [reducedInterval_eq_sub K q hYX t]
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans (by nlinarith only [hx, hy])

theorem main_negative_twist {q : ℕ} {Y X : ℝ} (hY : 0 < Y) (hX : 0 < X) (δ : ℝ) :
    progressionMain q X (-δ) - progressionMain q Y (-δ) =
      Numerator2Prefactor.value X Y δ / (q.totient : ℂ) := by
  have he : 1 + ((-δ : ℝ) : ℂ) * Complex.I = 1 - Complex.I * (δ : ℂ) := by
    push_cast
    ring
  rw [progressionMain, progressionMain, he, Numerator2Prefactor.value_eq_cpow hX hY δ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem grh_coprime_additive_interval (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (K : ℕ) (Y X δ : ℝ), 2 ≤ Y → Y ≤ X → (q : ℝ) ≤ Real.sqrt Y →
      ‖reducedInterval K q Y X (-δ) -
        ramanujanSum K q * (Numerator2Prefactor.value X Y δ / (q.totient : ℂ))‖ ≤
        C * (q : ℝ) * (1 + |δ|) * Real.sqrt X * (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hinterval⟩ := grh_reduced_interval hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ K Y X δ hY hYX hq
  have hh := hinterval q K Y X (-δ) hY hYX hq
  rw [main_negative_twist (by linarith) (by linarith)] at hh
  simpa only [abs_neg] using hh

end HardyNearZeros.Numerator2ProgressionApplication
end
end

/-! ## HardyNearZeros.Numerator2AdditiveInterval -/
section



/-! The full rationally twisted prime interval used by P2, including the
non-coprime classes. Its analytic estimate depends only on C09 under GRH. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2AdditiveInterval
open Numerator2ResidueSums Numerator2ProgressionApplication Numerator2PrimePowerWindow

def fullInterval (K q : ℕ) [NeZero q] (Y X t : ℝ) : ℂ :=
  ∑ n ∈ (positiveIntegersUpTo X) \ (positiveIntegersUpTo Y),
    primeWeight t n * additivePhase K q n

def nonCoprimeSum (K q : ℕ) [NeZero q] (Y X t : ℝ) : ℂ :=
  ∑ n ∈ ((positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)).filter (fun n => ¬Nat.Coprime n q),
    primeWeight t n * additivePhase K q n

theorem interval_member_bounds {Y X : ℝ} (hX : 0 ≤ X) {n : ℕ}
    (hn : n ∈ (positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)) :
    0 < n ∧ Y < (n : ℝ) ∧ (n : ℝ) ≤ X := by
  obtain ⟨hnX, hnY⟩ := Finset.mem_sdiff.mp hn
  have hn1 := (Finset.mem_Icc.mp hnX).1
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hh
    exact hnY (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (le_of_not_gt hh)⟩)
  · exact (by exact_mod_cast (Finset.mem_Icc.mp hnX).2 : (n : ℝ) ≤ ⌊X⌋₊).trans (Nat.floor_le hX)

theorem interval_indices_eq {Y X : ℝ} (hY : 0 ≤ Y) (hX : 0 ≤ X) :
    (positiveIntegersUpTo X) \ (positiveIntegersUpTo Y) =
      (positiveIntegersUpTo X).filter (fun n : ℕ => Y < (n : ℝ)) := by
  classical
  ext n
  constructor
  · intro hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1, (interval_member_bounds hX hn).2.1⟩
  · intro hn
    obtain ⟨hnX, hnY⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_sdiff.mpr ⟨hnX, ?_⟩
    intro hn
    have hle : (n : ℝ) ≤ Y :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY)
    linarith

theorem fullInterval_explicit (K q : ℕ) [NeZero q] {Y X : ℝ}
    (hY : 0 ≤ Y) (hX : 0 ≤ X) (δ : ℝ) :
    fullInterval K q Y X (-δ) =
      ∑ n ∈ (positiveIntegersUpTo X).filter (fun n : ℕ => Y < (n : ℝ)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(δ : ℂ) * Complex.I) *
          exponentialPhase ((K : ℝ) * (n : ℝ) / (q : ℝ)) := by
  simp only [fullInterval, interval_indices_eq hY hX, primeWeight,
    additivePhase_formula, Complex.ofReal_neg]

theorem nonCoprime_mass_le {q : ℕ} [NeZero q] {Y X : ℝ} (hX : 0 ≤ X) (hXY : X ≤ 2 * Y) :
    (∑ n ∈ ((positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤ Real.log (q : ℝ) := by
  classical
  let s := ((positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)).filter (fun n => ¬Nat.Coprime n q)
  have heq : (∑ n ∈ s.filter IsPrimePow, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ s, ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hnp : ¬IsPrimePow n := fun hh => hnot (Finset.mem_filter.mpr ⟨hn, hh⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  change (∑ n ∈ s, ArithmeticFunction.vonMangoldt n) ≤ _
  rw [← heq]
  apply primePower_mass_le _ (NeZero.pos q) hXY
  intro n hn
  obtain ⟨hn, hpow⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn, hcop⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn0, hnY, hnX⟩ := interval_member_bounds hX hn
  exact ⟨hnY, hnX, hpow, hcop⟩

theorem nonCoprime_norm_le (K q : ℕ) [NeZero q] {Y X : ℝ}
    (hX : 0 ≤ X) (hXY : X ≤ 2 * Y) (t : ℝ) :
    ‖nonCoprimeSum K q Y X t‖ ≤ Real.log (q : ℝ) := by
  calc
    _ ≤ ∑ n ∈ ((positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)).filter (fun n => ¬Nat.Coprime n q),
        ‖primeWeight t n * additivePhase K q n‖ := norm_sum_le _ _
    _ = ∑ n ∈ ((positiveIntegersUpTo X) \ (positiveIntegersUpTo Y)).filter (fun n => ¬Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, additivePhase_norm, mul_one,
        primeWeight_norm (interval_member_bounds hX (Finset.mem_filter.mp hn).1).1]
    _ ≤ _ := nonCoprime_mass_le hX hXY

theorem fullInterval_split (K q : ℕ) [NeZero q] (Y X t : ℝ) :
    fullInterval K q Y X t = reducedInterval K q Y X t + nonCoprimeSum K q Y X t := by
  classical
  simp only [fullInterval, reducedInterval, nonCoprimeSum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hh : Nat.Coprime n q <;> simp [hh]

theorem grh_additive_prime_interval (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (K : ℕ) (Y X δ : ℝ),
      4 ≤ Y → Y ≤ X → X ≤ 2 * Y → (q : ℝ) ≤ Real.sqrt Y →
      ‖fullInterval K q Y X (-δ) -
        ramanujanSum K q * (Numerator2Prefactor.value X Y δ / (q.totient : ℂ))‖ ≤
        C * (q : ℝ) * (1 + |δ|) * Real.sqrt X * (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hAP⟩ := grh_coprime_additive_interval hGRH
  refine ⟨C + 1, by positivity, ?_⟩
  intro q _ K Y X δ hY hYX hXY hq
  have hX : 4 ≤ X := hY.trans hYX
  have hX0 : 0 ≤ X := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog := LandauEndpointCorrection.log_height_ge_one hX
  have hsqrt : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hd : 1 ≤ 1 + |δ| := by linarith [abs_nonneg δ]
  have hprod := mul_le_mul (mul_le_mul hd hsqrt (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith : 0 ≤ 1 + |δ|)) (show 1 ≤ (Real.log X) ^ 2 by nlinarith)
    (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (1 + |δ|) * Real.sqrt X)
  norm_num only [one_mul] at hprod
  have hqbound : (q : ℝ) ≤ (q : ℝ) * (1 + |δ|) * Real.sqrt X * (Real.log X) ^ 2 := by
    convert mul_le_mul_of_nonneg_left hprod hq0.le using 1 <;> ring
  have hlogq : Real.log (q : ℝ) ≤ (q : ℝ) := (Real.log_le_sub_one_of_pos hq0).trans (by linarith)
  have hbad := (nonCoprime_norm_le K q hX0 hXY (-δ)).trans (hlogq.trans hqbound)
  have hgood := hAP q K Y X δ (by linarith) hYX hq
  have heq : fullInterval K q Y X (-δ) -
      ramanujanSum K q * (Numerator2Prefactor.value X Y δ / (q.totient : ℂ)) =
      (reducedInterval K q Y X (-δ) -
        ramanujanSum K q * (Numerator2Prefactor.value X Y δ / (q.totient : ℂ))) +
          nonCoprimeSum K q Y X (-δ) := by rw [fullInterval_split]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (by nlinarith only [hgood, hbad])

end HardyNearZeros.Numerator2AdditiveInterval
end
end

/-! ## HardyNearZeros.Numerator2RamanujanDivisors -/
section


/-! Möbius inversion for the actual finite Ramanujan sum. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2RamanujanDivisors
open Numerator2ResidueSums Numerator2CharacterOrthogonality

theorem divisors_gcd {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (Nat.gcd a q).divisors = q.divisors.filter (fun d => d ∣ a) := by
  classical
  have hg : Nat.gcd a q ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hq))
  ext d
  constructor
  · intro h
    obtain ⟨ha, hdq⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors h)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdq, hq⟩, ha⟩
  · intro h
    obtain ⟨hdq, ha⟩ := Finset.mem_filter.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ha (Nat.dvd_of_mem_divisors hdq), hg⟩

theorem moebius_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if n = 1 then 1 else 0 := by
  have hh := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  change ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n = (1 : ArithmeticFunction ℂ) n at hh
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hh
  simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using hh

theorem coprime_indicator {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime a q then 1 else 0 := by
  classical
  rw [← Finset.sum_filter, ← divisors_gcd hq]
  rw [moebius_sum]

theorem ramanujan_multiples (K q : ℕ) [NeZero q] :
    ramanujanSum K q = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), additivePhase K q a := by
  classical
  calc
    _ = ∑ a ∈ Finset.range q,
        (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) *
          additivePhase K q a := by
      simp only [coprime_indicator (NeZero.ne q), ramanujanSum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = ∑ a ∈ Finset.range q, ∑ d ∈ q.divisors,
        (if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) * additivePhase K q a := by
      simp only [Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp

theorem ramanujan_quotient_formula (K q : ℕ) [NeZero q] :
    ramanujanSum K q = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      (if q / d ∣ K then ((q / d : ℕ) : ℂ) else 0) := by
  rw [ramanujan_multiples]
  apply Finset.sum_congr rfl
  intro d hd
  rw [multiples_phase_sum (Nat.dvd_of_mem_divisors hd)]

theorem ramanujan_divisor_formula (K q : ℕ) [NeZero q] :
    ramanujanSum K q = ∑ d ∈ (Nat.gcd K q).divisors,
      (ArithmeticFunction.moebius (q / d) : ℂ) * (d : ℂ) := by
  classical
  rw [ramanujan_quotient_formula, divisors_gcd (NeZero.ne q), Finset.sum_filter]
  have hh := Nat.sum_div_divisors q (fun d =>
    (ArithmeticFunction.moebius (q / d) : ℂ) * (if d ∣ K then (d : ℂ) else 0))
  calc
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / (q / d)) : ℂ) *
        (if q / d ∣ K then ((q / d : ℕ) : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (NeZero.ne q)]
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if d ∣ K then (d : ℂ) else 0) := hh
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> simp

end HardyNearZeros.Numerator2RamanujanDivisors
end
end

/-! ## HardyNearZeros.Numerator2RamanujanEvaluation -/
section


/-! The squarefree Ramanujan formula at the frequency used in Proposition 2.
All equalities concern the actual finite additive-character sum. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.Numerator2RamanujanEvaluation
open Numerator2ResidueSums Numerator2RamanujanDivisors

theorem totient_squarefree {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℂ) = ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) := by
  have hh : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]
  rw [hh, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]

theorem moebius_weighted_divisors {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ)) =
      (ArithmeticFunction.moebius n : ℂ) * (n.totient : ℂ) := by
  classical
  have hh := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
    (ArithmeticFunction.id : ArithmeticFunction ℂ)
    ArithmeticFunction.isMultiplicative_id.natCast hn
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply] at hh
  rw [← hh]
  calc
    _ = ∏ p ∈ n.primeFactors,
        (ArithmeticFunction.moebius p : ℂ) * ((p : ℂ) - 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
      push_cast
      ring
    _ = (∏ p ∈ n.primeFactors, (ArithmeticFunction.moebius p : ℂ)) *
        ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) := Finset.prod_mul_distrib
    _ = _ := by
      rw [← totient_squarefree hn]
      have hm := ArithmeticFunction.isMultiplicative_moebius.intCast.prod_primeFactors
        (R := ℂ) hn
      simpa only [ArithmeticFunction.intCoe_apply] using
        congrArg (fun z : ℂ => z * (n.totient : ℂ)) hm

theorem moebius_quotient {q d : ℕ} (hq : Squarefree q) (hd : d ∣ q) :
    ArithmeticFunction.moebius (q / d) =
      ArithmeticFunction.moebius q * ArithmeticFunction.moebius d := by
  have hsf : Squarefree (d * (q / d)) := by rwa [Nat.mul_div_cancel' hd]
  have hcop := Nat.coprime_of_squarefree_mul hsf
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [Nat.mul_div_cancel' hd] at hm
  have hs := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hq.squarefree_of_dvd hd)
  calc
    _ = ArithmeticFunction.moebius d ^ 2 * ArithmeticFunction.moebius (q / d) := by rw [hs, one_mul]
    _ = (ArithmeticFunction.moebius d * ArithmeticFunction.moebius (q / d)) *
        ArithmeticFunction.moebius d := by ring
    _ = _ := by rw [← hm]

theorem ramanujan_squarefree (K q : ℕ) [NeZero q] (hq : Squarefree q) :
    ramanujanSum K q = (ArithmeticFunction.moebius q : ℂ) *
      (ArithmeticFunction.moebius (Nat.gcd K q) : ℂ) * ((Nat.gcd K q).totient : ℂ) := by
  rw [ramanujan_divisor_formula]
  have hg := hq.squarefree_of_dvd (Nat.gcd_dvd_right K q)
  calc
    _ = ∑ d ∈ (Nat.gcd K q).divisors, (ArithmeticFunction.moebius q : ℂ) *
        ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [moebius_quotient hq ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right K q)),
        Int.cast_mul, mul_assoc]
    _ = (ArithmeticFunction.moebius q : ℂ) *
        ∑ d ∈ (Nat.gcd K q).divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) :=
      (Finset.mul_sum ..).symm
    _ = _ := by rw [moebius_weighted_divisors hg, mul_assoc]

theorem gcd_frequency {m q : ℕ} (hm : Nat.Coprime m q) (K : ℕ) :
    Nat.gcd (K * m) q = Nat.gcd K q := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact (hm.symm.of_dvd_left (Nat.gcd_dvd_right (K * m) q)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left (K * m) q)
    · exact Nat.gcd_dvd_right (K * m) q
  · exact Nat.dvd_gcd ((Nat.gcd_dvd_left K q).trans (dvd_mul_right K m)) (Nat.gcd_dvd_right K q)

theorem ramanujan_paper_frequency (K m q : ℕ) [NeZero q] (hq : Squarefree q)
    (hm : Nat.Coprime m q) :
    ramanujanSum (K * m) q = (ArithmeticFunction.moebius q : ℂ) *
      (ArithmeticFunction.moebius (Nat.gcd K q) : ℂ) * ((Nat.gcd K q).totient : ℂ) := by
  rw [ramanujan_squarefree (K * m) q hq, gcd_frequency hm]

theorem ramanujan_normalised (K q : ℕ) [NeZero q] (hq : Squarefree q) :
    ramanujanSum K q / (q.totient : ℂ) =
      (ArithmeticFunction.moebius (q / Nat.gcd K q) : ℂ) /
        ((q / Nat.gcd K q).totient : ℂ) := by
  have hd := Nat.gcd_dvd_right K q
  have hsf : Squarefree ((q / Nat.gcd K q) * Nat.gcd K q) := by
    rwa [Nat.div_mul_cancel hd]
  have hcop := Nat.coprime_of_squarefree_mul hsf
  have ht : q.totient = (q / Nat.gcd K q).totient * (Nat.gcd K q).totient := by
    conv_lhs => rw [← Nat.div_mul_cancel hd]
    exact Nat.totient_mul hcop
  have hg0 : ((Nat.gcd K q).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero
      (hq.squarefree_of_dvd hd).ne_zero)).ne'
  rw [ramanujan_squarefree K q hq, ← Int.cast_mul, ← moebius_quotient hq hd,
    ht, Nat.cast_mul]
  field_simp

theorem ramanujan_reindexed (j e b m : ℕ) [NeZero (e * b)]
    (hs : Squarefree (e * b)) (hj : Nat.Coprime j b) (hm : Nat.Coprime m (e * b)) :
    ramanujanSum ((e * j) * m) (e * b) / ((e * b).totient : ℂ) =
      (ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ) := by
  have he : 0 < e := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (e * b)))
  rw [ramanujan_normalised _ _ hs, gcd_frequency hm, Nat.gcd_mul_left,
    hj.gcd_eq_one, mul_one, Nat.mul_div_cancel_left b he]

end HardyNearZeros.Numerator2RamanujanEvaluation
end
end

/-! ## HardyNearZeros.Numerator2RamanujanInterval -/
section



/-! The prime-interval estimate with the evaluated P2 main coefficient.
The uniform constant and interval hypotheses are preserved explicitly. -/
noncomputable section
namespace HardyNearZeros.Numerator2RamanujanInterval
open Numerator2ResidueSums Numerator2AdditiveInterval Numerator2RamanujanEvaluation

def mainCoefficient (K q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) * (ArithmeticFunction.moebius (Nat.gcd K q) : ℂ) *
    ((Nat.gcd K q).totient : ℂ) / (q.totient : ℂ)

theorem evaluated_main (K m q : ℕ) [NeZero q] (hs : Squarefree q)
    (hm : Nat.Coprime m q) (X Y δ : ℝ) :
    ramanujanSum (K * m) q * (Numerator2Prefactor.value X Y δ / (q.totient : ℂ)) =
      mainCoefficient K q * Numerator2Prefactor.value X Y δ := by
  rw [ramanujan_paper_frequency K m q hs hm]
  unfold mainCoefficient
  ring

theorem grh_paper_prime_interval (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (K m : ℕ) (Y X δ : ℝ),
      Squarefree q → Nat.Coprime m q →
      4 ≤ Y → Y ≤ X → X ≤ 2 * Y → (q : ℝ) ≤ Real.sqrt Y →
      ‖fullInterval (K * m) q Y X (-δ) -
        mainCoefficient K q * Numerator2Prefactor.value X Y δ‖ ≤
        C * (q : ℝ) * (1 + |δ|) * Real.sqrt X * (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hinterval⟩ := grh_additive_prime_interval hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ K m Y X δ hs hm hY hYX hXY hq
  have hh := hinterval q (K * m) Y X δ hY hYX hXY hq
  rwa [evaluated_main K m q hs hm] at hh

theorem coefficient_reindexed (j e b : ℕ) [NeZero (e * b)]
    (hs : Squarefree (e * b)) (hj : Nat.Coprime j b) :
    mainCoefficient (e * j) (e * b) =
      (ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ) := by
  have hh := ramanujan_reindexed j e b 1 hs hj (Nat.coprime_one_left _)
  simpa only [mul_one, ramanujan_squarefree _ _ hs, mainCoefficient] using hh

end HardyNearZeros.Numerator2RamanujanInterval
end
end

/-! ## HardyNearZeros.Numerator2PrimeIntervalRanges -/
section



/-! Geometric hypotheses for both P2 prime intervals. The eventual margin
is proved uniformly in N from N ≤ T^(c/4), with a threshold depending on c. -/
noncomputable section
namespace HardyNearZeros.Numerator2PrimeIntervalRanges
open Filter
open scoped Topology

def bulkLower (A k m q : ℝ) : ℝ := A * q / (k * m)
def highLower (c k m q : ℝ) : ℝ := k ^ (c / (1 - c)) * q / m
def intervalUpper (A k m q : ℝ) : ℝ := 2 * A * q / (k * m)

def Admissible (q Y X : ℝ) : Prop :=
  4 ≤ Y ∧ Y ≤ X ∧ X ≤ 2 * Y ∧ q ≤ Real.sqrt Y

theorem power_margin_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 0 ≤ N → N ≤ T ^ (c / 4) →
      4 * N ^ 2 ≤ (T / (2 * Real.pi)) ^ c := by
  have hlim := (tendsto_rpow_atTop (by linarith : 0 < c / 2)).eventually_ge_atTop
    (4 * (2 * Real.pi) ^ c)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim] with T hT hpow
  intro N hN hNT
  have hNsq : N ^ 2 ≤ T ^ (c / 2) := by
    calc
      _ ≤ (T ^ (c / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ hN hNT 2
      _ = T ^ (c / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
        congr 1
        ring
  have hTpow : T ^ c = T ^ (c / 2) * T ^ (c / 2) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  rw [Real.div_rpow hT.le (by positivity), le_div_iff₀ (by positivity : 0 < (2 * Real.pi) ^ c)]
  rw [hTpow]
  nlinarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hT.le (c / 2))]

theorem index_margin {A c N m q : ℝ} (hm : 1 ≤ m)
    (hmN : m ≤ N) (hqN : q ≤ N) (hmargin : 4 * N ^ 2 ≤ A ^ c) :
    4 * q * m ≤ A ^ c := by
  have hh := mul_le_mul hqN hmN (by linarith : 0 ≤ m) (by linarith : 0 ≤ N)
  nlinarith

theorem square_margin {q Y : ℝ} (hq : 1 ≤ q) (hY : 4 * q ≤ Y) (hs : q ^ 2 ≤ Y) :
    4 ≤ Y ∧ q ≤ Real.sqrt Y := by
  refine ⟨by linarith, ?_⟩
  exact (Real.le_sqrt (by linarith) (by linarith)).mpr hs

theorem bulk_ranges {A c k m q : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hcut : k ≤ A ^ (1 - c)) (hmargin : 4 * q * m ≤ A ^ c) :
    4 ≤ bulkLower A k m q ∧ bulkLower A k m q ≤ intervalUpper A k m q ∧
      intervalUpper A k m q ≤ 2 * bulkLower A k m q ∧
      q ≤ Real.sqrt (bulkLower A k m q) := by
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  have hprod : A ^ c * k ≤ A := by
    calc
      _ ≤ A ^ c * A ^ (1 - c) := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg hA.le c)
      _ = A := by rw [← Real.rpow_add hA, show c + (1 - c) = 1 by ring, Real.rpow_one]
  have hY : 4 * q ^ 2 ≤ bulkLower A k m q := by
    rw [bulkLower, le_div_iff₀ (mul_pos hk hm0)]
    nlinarith [mul_le_mul_of_nonneg_right hmargin hk.le,
      mul_le_mul_of_nonneg_right hprod hq0.le]
  have hY4 : 4 * q ≤ bulkLower A k m q := by nlinarith
  obtain ⟨hfour, hsqrt⟩ := square_margin hq hY4 (by nlinarith)
  have he : intervalUpper A k m q = 2 * bulkLower A k m q := by
    unfold intervalUpper bulkLower
    ring
  exact ⟨hfour, by rw [he]; linarith, he.le, hsqrt⟩

theorem high_power_bounds {A c k : ℝ} (hA : 0 < A) (hk : 0 < k) (hc : c < 1)
    (hlo : A ^ (1 - c) ≤ k) (hhi : k ≤ (2 * A) ^ (1 - c)) :
    A ≤ k * k ^ (c / (1 - c)) ∧ k * k ^ (c / (1 - c)) ≤ 2 * A := by
  have hd : 0 < 1 - c := sub_pos.mpr hc
  have hhlo := Real.rpow_le_rpow (Real.rpow_nonneg hA.le (1 - c)) hlo
    (by positivity : 0 ≤ 1 / (1 - c))
  have hhhi := Real.rpow_le_rpow hk.le hhi (by positivity : 0 ≤ 1 / (1 - c))
  have he : (1 - c) * (1 / (1 - c)) = 1 := by field_simp [hd.ne']
  rw [← Real.rpow_mul hA.le, he, Real.rpow_one] at hhlo
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * A), he, Real.rpow_one] at hhhi
  have hpow : k ^ (1 / (1 - c)) = k * k ^ (c / (1 - c)) := by
    calc
      _ = k ^ (1 + c / (1 - c)) := by congr 1; field_simp [hd.ne']; ring
      _ = k ^ (1 : ℝ) * k ^ (c / (1 - c)) := Real.rpow_add hk _ _
      _ = _ := by rw [Real.rpow_one]
  exact ⟨by rwa [hpow] at hhlo, by rwa [hpow] at hhhi⟩

theorem high_ranges {A c k m q : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hm : 1 ≤ m) (hq : 1 ≤ q) (hc0 : 0 < c) (hc : c < 1)
    (hlo : A ^ (1 - c) ≤ k) (hhi : k ≤ (2 * A) ^ (1 - c))
    (hmargin : 4 * q * m ≤ A ^ c) :
    4 ≤ highLower c k m q ∧ highLower c k m q ≤ intervalUpper A k m q ∧
      intervalUpper A k m q ≤ 2 * highLower c k m q ∧
      q ≤ Real.sqrt (highLower c k m q) := by
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  have hd : 0 < 1 - c := sub_pos.mpr hc
  have hpow : A ^ c ≤ k ^ (c / (1 - c)) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hA.le (1 - c)) hlo
      (by positivity : 0 ≤ c / (1 - c))
    rw [← Real.rpow_mul hA.le] at hh
    convert hh using 1
    congr 1
    field_simp [hd.ne']
  have hY : 4 * q ^ 2 ≤ highLower c k m q := by
    rw [highLower, le_div_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_right (hmargin.trans hpow) hq0.le]
  have hY4 : 4 * q ≤ highLower c k m q := by nlinarith
  obtain ⟨hfour, hsqrt⟩ := square_margin hq hY4 (by nlinarith)
  obtain ⟨hpklo, hpkhi⟩ := high_power_bounds hA hk hc hlo hhi
  refine ⟨hfour, ?_, ?_, hsqrt⟩
  · rw [highLower, intervalUpper, div_le_div_iff₀ hm0 (mul_pos hk hm0)]
    nlinarith [mul_le_mul_of_nonneg_right hpkhi (mul_nonneg hq0.le hm0.le)]
  · rw [highLower, intervalUpper]
    apply (div_le_iff₀ (mul_pos hk hm0)).mpr
    have he : 2 * (k ^ (c / (1 - c)) * q / m) * (k * m) =
        2 * (k * k ^ (c / (1 - c))) * q := by field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hpklo hq0.le]

theorem eventually_paper_ranges {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 0 ≤ N → N ≤ T ^ (c / 4) →
      ∀ (k m q : ℕ), 0 < k → 0 < m → 0 < q → (m : ℝ) ≤ N → (q : ℝ) ≤ N →
      (((k : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c) →
        Admissible q (bulkLower (T / (2 * Real.pi)) k m q)
          (intervalUpper (T / (2 * Real.pi)) k m q)) ∧
       ((T / (2 * Real.pi)) ^ (1 - c) < (k : ℝ) →
        (k : ℝ) ≤ (T / Real.pi) ^ (1 - c) →
        Admissible q (highLower c k m q) (intervalUpper (T / (2 * Real.pi)) k m q))) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), power_margin_eventually hc0] with T hT hmargin
  intro N hN hNT k m q hk hm hq hmN hqN
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hA : 0 < T / (2 * Real.pi) := by positivity
  have hidx := index_margin hmR hmN hqN (hmargin N hN hNT)
  refine ⟨fun hcut => bulk_ranges hA hkR hmR hqR hcut hidx, ?_⟩
  intro hlo hhi
  have he : 2 * (T / (2 * Real.pi)) = T / Real.pi := by field_simp
  exact high_ranges hA hkR hmR hqR hc0 hc1 hlo.le (by rwa [he]) hidx

theorem paper_endpoints (T k m q : ℝ) :
    bulkLower (T / (2 * Real.pi)) k m q = T * q / (2 * Real.pi * k * m) ∧
      intervalUpper (T / (2 * Real.pi)) k m q = T * q / (Real.pi * k * m) := by
  unfold bulkLower intervalUpper
  constructor <;> ring

end HardyNearZeros.Numerator2PrimeIntervalRanges
end
end

/-! ## HardyNearZeros.Numerator2PaperPrimeIntervals -/
section


/-! Application to both intervals in the paper's proof of Proposition 2.
There is one absolute progression constant; thresholds depend only on c.
No zero-sum evaluation or numerator approximation is assumed here. -/
noncomputable section
namespace HardyNearZeros.Numerator2PaperPrimeIntervals
open Filter Numerator2PrimeIntervalRanges Numerator2RamanujanInterval
open Numerator2AdditiveInterval
open scoped Topology

def error (K m q : ℕ) [NeZero q] (Y X δ : ℝ) : ℝ :=
  ‖fullInterval (K * m) q Y X (-δ) - mainCoefficient K q * Numerator2Prefactor.value X Y δ‖

def errorBound (C : ℝ) (q : ℕ) (X δ : ℝ) : ℝ :=
  C * (q : ℝ) * (1 + |δ|) * Real.sqrt X * (Real.log X) ^ 2

theorem eventually_paper_prime_intervals (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ c : ℝ, 0 < c → c < 1 →
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 0 ≤ N → N ≤ T ^ (c / 4) →
      ∀ (q : ℕ) [NeZero q] (K m : ℕ) (δ : ℝ), 0 < K → 0 < m →
        (m : ℝ) ≤ N → (q : ℝ) ≤ N → Squarefree q → Nat.Coprime m q →
      (((K : ℝ) ≤ (T / (2 * Real.pi)) ^ (1 - c) →
        error K m q (bulkLower (T / (2 * Real.pi)) K m q)
          (intervalUpper (T / (2 * Real.pi)) K m q) δ ≤
        errorBound C q (intervalUpper (T / (2 * Real.pi)) K m q) δ) ∧
       ((T / (2 * Real.pi)) ^ (1 - c) < (K : ℝ) →
        (K : ℝ) ≤ (T / Real.pi) ^ (1 - c) →
        error K m q (highLower c K m q) (intervalUpper (T / (2 * Real.pi)) K m q) δ ≤
        errorBound C q (intervalUpper (T / (2 * Real.pi)) K m q) δ)) := by
  obtain ⟨C, hC, hinterval⟩ := grh_paper_prime_interval hGRH
  refine ⟨C, hC, ?_⟩
  intro c hc0 hc1
  filter_upwards [eventually_paper_ranges hc0 hc1] with T hrange
  intro N hN hNT q _ K m δ hK hm hmN hqN hs hcop
  obtain ⟨hbulk, hhigh⟩ := hrange N hN hNT K m q hK hm (NeZero.pos q) hmN hqN
  constructor
  · intro hKbulk
    obtain ⟨hY, hYX, hXY, hq⟩ := hbulk hKbulk
    exact hinterval q K m _ _ δ hs hcop hY hYX hXY hq
  · intro hlo hhi
    obtain ⟨hY, hYX, hXY, hq⟩ := hhigh hlo hhi
    exact hinterval q K m _ _ δ hs hcop hY hYX hXY hq

theorem small_shift_errorBound {C : ℝ} (hC : 0 ≤ C) (q : ℕ) {X δ : ℝ}
    (hδ : |δ| ≤ 1) :
    errorBound C q X δ ≤ 2 * C * (q : ℝ) * Real.sqrt X * (Real.log X) ^ 2 := by
  unfold errorBound
  have hh := mul_le_mul_of_nonneg_left (show 1 + |δ| ≤ 2 by linarith)
    (mul_nonneg hC (Nat.cast_nonneg q))
  have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg (Real.sqrt_nonneg X) (sq_nonneg (Real.log X)))
  nlinarith only [hh']

end HardyNearZeros.Numerator2PaperPrimeIntervals
end
end
