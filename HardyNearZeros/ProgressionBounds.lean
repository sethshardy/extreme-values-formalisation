import HardyNearZeros.ClassicalInputs
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ProgressionCharacters -/
section




/-! Character orthogonality in the proof of the paper's primes-in-progressions
result (manuscript lines 416--436). The finite identities and error transfer
are independent of the classical inputs; only the final GRH specialization
uses C09. No twisted progression estimate is assumed. -/

noncomputable section
open scoped BigOperators
namespace HardyNearZeros.ProgressionCharacters

def progressionSum (s : Finset ℕ) (w : ℕ → ℂ) (a q : ℕ) : ℂ :=
  ∑ n ∈ s.filter (fun n => Nat.ModEq q n a), w n

def characterSum {q : ℕ} (s : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ s, w n * χ (n : ZMod q)

/-- Mathlib orthogonality, applied to an arbitrary finite weighted sum. -/
theorem weighted_orthogonality {q : ℕ} [NeZero q] (a : ℕ)
    (ha : Nat.Coprime a q) (s : Finset ℕ) (w : ℕ → ℂ) :
    (q.totient : ℂ) * progressionSum s w a q =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * characterSum s w χ := by
  classical
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  unfold progressionSum characterSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    (if n ≡ a [MOD q] then (q.totient : ℂ) * w n else 0) =
        w n * (if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
      simp only [ZMod.natCast_eq_natCast_iff]
      by_cases h : n ≡ a [MOD q]
      · simp [h, h.symm, mul_comm]
      · simp [h, show ¬a ≡ n [MOD q] from fun h' => h h'.symm]
    _ = w n * ∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau]
    _ = _ := by simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- Averaging over characters loses no factor of phi(q) in a uniform error. -/
theorem norm_character_average_le {q : ℕ} [NeZero q] (a : ℕ)
    (f : DirichletCharacter ℂ q → ℂ) (E : ℝ) (h : ∀ χ, ‖f χ‖ ≤ E) :
    ‖(∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * f χ) /
      (q.totient : ℂ)‖ ≤ E := by
  classical
  have hp : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ ((a : ZMod q)⁻¹) * f χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ q, E := by
      apply Finset.sum_le_sum
      intro χ _
      calc
        _ = ‖χ ((a : ZMod q)⁻¹)‖ * ‖f χ‖ := norm_mul _ _
        _ ≤ 1 * ‖f χ‖ := mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
        _ ≤ E := by simpa using h χ
    _ = _ := by simp [hc, mul_comm]

/-- The principal character contributes exactly z/phi(q); every other
character contributes only its error, uniformly in the residue class. -/
theorem progression_error_le {q : ℕ} [NeZero q] (a : ℕ)
    (ha : Nat.Coprime a q) (s : Finset ℕ) (w : ℕ → ℂ) (z : ℂ) (E : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q,
      ‖characterSum s w χ - (if χ = 1 then z else 0)‖ ≤ E) :
    ‖progressionSum s w a q - z / (q.totient : ℂ)‖ ≤ E := by
  classical
  have hp : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hau : IsUnit ((a : ZMod q)⁻¹) := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    rw [← hu, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hm : (∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * (if χ = 1 then z else 0)) = z := by
    simp [mul_ite, MulChar.one_apply hau]
  have he : progressionSum s w a q - z / (q.totient : ℂ) =
      (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) *
          (characterSum s w χ - (if χ = 1 then z else 0))) / (q.totient : ℂ) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hm, ← weighted_orthogonality a ha s w, sub_div]
    field_simp
  rw [he]
  exact norm_character_average_le a _ E h

/-- The untwisted arithmetic-progression estimate derived from C09, with
one absolute constant for all moduli and reduced residue classes. -/
theorem grh_progression_psi : GRH → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (a : ℕ) (x : ℝ), Nat.Coprime a q → 2 ≤ x →
      ‖progressionSum (positiveIntegersUpTo x)
          (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) a q -
        (x : ℂ) / (q.totient : ℂ)‖ ≤
          C * Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2 := by
  classical
  intro hGRH
  obtain ⟨C, hC, h⟩ := ClassicalInputs.grh_character_psi hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ a x ha hx
  apply progression_error_le a ha
  intro χ
  by_cases hχ : χ = 1 <;>
    simpa [characterSum, ClassicalInputs.characterPsi, ClassicalInputs.characterMain, hχ]
      using h q χ x hx

end HardyNearZeros.ProgressionCharacters
end
end

/-! ## HardyNearZeros.ProgressionBounds -/
section


/-! Uniform prefix bounds needed for partial summation. The modulus is
restricted only at the outer endpoint x; all inner cutoffs 1 <= u <= x are
covered, including the range below 2 where C09 does not apply. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.ProgressionBounds
open ProgressionCharacters

def psi (u : ℝ) (a q : ℕ) : ℂ :=
  progressionSum (positiveIntegersUpTo u) (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) a q

theorem psi_eq_zero_below_two (a q : ℕ) {u : ℝ} (hu : 1 ≤ u) (hu2 : u < 2) :
    psi u a q = 0 := by
  classical
  have hf : ⌊u⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by linarith : 0 ≤ u)).mpr
    constructor <;> norm_num <;> assumption
  simp [psi, progressionSum, positiveIntegersUpTo, hf, Finset.sum_filter]

theorem log_modulus_cutoff_le {q : ℕ} [NeZero q] {x u : ℝ}
    (hx : 2 ≤ x) (hq : (q : ℝ) ≤ Real.sqrt x) (hu : 1 ≤ u) (hux : u ≤ x) :
    0 ≤ Real.log ((q : ℝ) * u) ∧ Real.log ((q : ℝ) * u) ≤ 2 * Real.log x := by
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hs : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hprod : 1 ≤ (q : ℝ) * u := by nlinarith
  refine ⟨Real.log_nonneg hprod, ?_⟩
  have hprod2 : (q : ℝ) * u ≤ x ^ 2 := by
    calc
      _ ≤ x * x := mul_le_mul (hq.trans hs) hux (by linarith) (by linarith)
      _ = _ := by ring
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < (q : ℝ) * u) hprod2

/-- One constant works simultaneously for all inner cutoffs, residues,
moduli up to sqrt(x), and x >= 2. This is exactly the uniformity needed
when partial summation introduces an integral over 1 <= u <= x. -/
theorem grh_uniform_prefix : GRH → ∃ K : ℝ, 0 < K ∧
    ∀ (q : ℕ) [NeZero q] (a : ℕ) (x : ℝ), Nat.Coprime a q → 2 ≤ x →
      (q : ℝ) ≤ Real.sqrt x → ∀ u ∈ Set.Icc 1 x,
        ‖psi u a q - (u : ℂ) / (q.totient : ℂ)‖ ≤
          K * (Real.log x) ^ 2 * Real.sqrt u := by
  intro hGRH
  obtain ⟨C, hC, h⟩ := grh_progression_psi hGRH
  refine ⟨4 * C + 8, by positivity, ?_⟩
  intro q _ a x ha hx hq u hu
  have hlx : 1 / 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have h2 := Real.log_two_gt_d9
    linarith
  by_cases hu2 : 2 ≤ u
  · have hh := h q a u ha hu2
    obtain ⟨hl0, hl1⟩ := log_modulus_cutoff_le hx hq hu.1 hu.2
    have hl2 : (Real.log ((q : ℝ) * u)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
    calc
      _ ≤ C * Real.sqrt u * (Real.log ((q : ℝ) * u)) ^ 2 := hh
      _ ≤ C * Real.sqrt u * (4 * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (Real.log x)) (Real.sqrt_nonneg u)]
  · have huLt : u < 2 := lt_of_not_ge hu2
    rw [psi_eq_zero_below_two a q hu.1 huLt, zero_sub, norm_neg, norm_div,
      Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hu.1] : 0 ≤ u)]
    have hp1 : 1 ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu.1
    have hb : 2 ≤ (4 * C + 8) * (Real.log x) ^ 2 := by
      have hsq : 1 / 4 ≤ (Real.log x) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hC.le (sq_nonneg (Real.log x))]
    calc
      _ ≤ u := (div_le_iff₀ (by linarith : 0 < (q.totient : ℝ))).mpr (by nlinarith [hu.1])
      _ ≤ 2 * Real.sqrt u := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg u)

end HardyNearZeros.ProgressionBounds
end
end
