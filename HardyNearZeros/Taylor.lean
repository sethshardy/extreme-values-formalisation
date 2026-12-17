import HardyNearZeros.Definitions
import HardySupport.CoprimeGain
import HardySupport.SqrtWeights

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.FiniteResonance -/
section


/-!
# Finite weighted resonance and first-order error bookkeeping

All declarations with proof bodies in this file are PROOF DRAFTS, not checked
results. There are no admitted analytic estimates hidden in these lemmas.
-/

noncomputable section
namespace HardyNearZeros

section Finite
variable {iota : Type*} (s : Finset iota) (w : iota -> Real) (f : iota -> Complex)

def weightedSum : Complex := s.sum fun j => (w j : Complex) * f j

def weightMass : Real := s.sum w

theorem norm_weightedSum_le (hw : ∀ j ∈ s, 0 <= w j) :
    ‖weightedSum s w f‖ <= s.sum (fun j => w j * ‖f j‖) := by
  unfold weightedSum
  calc
    ‖s.sum (fun j => (w j : Complex) * f j)‖ <=
        s.sum (fun j => ‖(w j : Complex) * f j‖) := norm_sum_le _ _
    _ = s.sum (fun j => w j * ‖f j‖) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj)]

theorem norm_weightedSum_le_bound (hw : ∀ j ∈ s, 0 <= w j)
    {M : Real} (hf : ∀ j ∈ s, ‖f j‖ <= M) :
    ‖weightedSum s w f‖ <= M * weightMass s w := by
  calc
    ‖weightedSum s w f‖ <= s.sum (fun j => w j * ‖f j‖) :=
      norm_weightedSum_le s w f hw
    _ <= s.sum (fun j => w j * M) :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hf j hj) (hw j hj))
    _ = M * weightMass s w := by
      simp only [weightMass, Finset.mul_sum, mul_comm]

/-- A witness version of the paper's ratio inequality; strict positivity of the
denominator is an explicit hypothesis, not silently assumed. -/
theorem exists_norm_ge_weighted_ratio
    (hw : ∀ j ∈ s, 0 <= w j) (hD : 0 < weightMass s w) :
    ∃ j ∈ s, ‖weightedSum s w f‖ / weightMass s w <= ‖f j‖ := by
  classical
  have hs : s.Nonempty := by
    by_contra h
    have hempty : s = Finset.empty := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty] at hD
    change (0 : ℝ) < 0 at hD
    exact (lt_irrefl 0) hD
  obtain hsmax := s.exists_max_image (fun j => ‖f j‖) hs
  rcases hsmax with ⟨j, hj, hmax⟩
  refine ⟨j, hj, (div_le_iff₀ hD).2 ?_⟩
  exact norm_weightedSum_le_bound s w f hw hmax

end Finite

/-- The imaginary parts share a sign, so their useful lower bound survives. -/
theorem no_cancellation {v1 v2 : Complex} {A : Real}
    (h1 : A <= v1.im) (h2 : 0 <= v2.im) : A <= ‖v1 + v2‖ := by
  calc
    A <= (v1 + v2).im := by simp only [Complex.add_im]; linarith
    _ <= ‖v1 + v2‖ := Complex.im_le_norm _

/-- Robust replacement for a scalar 'one intermediate xi' Taylor formula.
Only a norm bound for the remainder is needed. -/
theorem first_order_lower_bound
    {S M0 Md v : Complex} {delta A E0 Ed B : Real}
    (hv : A <= ‖v‖)
    (h0 : ‖M0‖ <= E0)
    (hd : ‖S - Md‖ <= Ed)
    (ht : ‖Md - M0 - delta • v‖ <= B * delta ^ 2) :
    |delta| * A - (E0 + Ed + B * delta ^ 2) <= ‖S‖ := by
  have hdecomp : delta • v =
      S - (S - Md) - (Md - M0 - delta • v) - M0 := by abel
  have htriangle : ‖delta • v‖ <= ‖S‖ + Ed + B * delta ^ 2 + E0 := by
    calc
      ‖delta • v‖ =
          ‖S - (S - Md) - (Md - M0 - delta • v) - M0‖ :=
        congrArg norm hdecomp
      _ <= ‖S - (S - Md) - (Md - M0 - delta • v)‖ + ‖M0‖ :=
        norm_sub_le _ _
      _ <= (‖S - (S - Md)‖ + ‖Md - M0 - delta • v‖) + ‖M0‖ :=
        add_le_add_right (norm_sub_le _ _) _
      _ <= ((‖S‖ + ‖S - Md‖) + ‖Md - M0 - delta • v‖) + ‖M0‖ :=
        add_le_add_right (add_le_add_right (norm_sub_le _ _) _) _
      _ <= ‖S‖ + Ed + B * delta ^ 2 + E0 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hv (abs_nonneg delta)
  rw [norm_smul, Real.norm_eq_abs] at htriangle
  linarith

/-- Lower bound after absorbing one quarter of the main term in each error. -/
theorem first_order_lower_bound_absorbed
    {S M0 Md v : Complex} {delta A E0 Ed B : Real}
    (hv : A <= ‖v‖)
    (h0 : ‖M0‖ <= E0)
    (hd : ‖S - Md‖ <= Ed)
    (ht : ‖Md - M0 - delta • v‖ <= B * delta ^ 2)
    (hquad : B * delta ^ 2 <= |delta| * A / 4)
    (herr : E0 + Ed <= |delta| * A / 4) :
    |delta| * A / 2 <= ‖S‖ := by
  have h := first_order_lower_bound hv h0 hd ht
  linarith

/-- This is the exact zero-sample specialization of the weighted ratio lemma. -/
theorem exists_zero_ge_resonance_ratio
    {T : Real} (Z : ZeroSample T) (N delta : Real)
    (hD : 0 < Z.denominator N delta) :
    ∃ j : Fin Z.size,
      ‖Z.numerator N delta‖ / Z.denominator N delta <=
        ‖shiftedZeta (Z.ordinate j) delta‖ := by
  obtain ⟨j, _, hj⟩ := exists_norm_ge_weighted_ratio
    Finset.univ (Z.weight N delta) (fun j => shiftedZeta (Z.ordinate j) delta)
    (fun j _ => Z.weight_nonneg N delta j) hD
  exact ⟨j, hj⟩

end HardyNearZeros
end
end

/-! ## HardyNearZeros.ResonatorAlgebra -/
section




/-!
# Exact finite identities for the paper's actual resonator

These finite identities have no hypothesis supplying an asymptotic estimate
or an analytic construction.
The definitions in Definitions.lean are retained, not replaced by abstract data.
-/

noncomputable section
namespace HardyNearZeros

/-- The explicit guard at zero agrees with the general squarefree extension. -/
theorem resonatorCoeff_eq_sfCoeff (N : Real) (n : Nat) :
    resonatorCoeff N n = HardySupport.sfCoeff (primeCoeff N) n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  · simp [resonatorCoeff, HardySupport.sfCoeff, hn]

theorem resonatorPrimes_prime (N : Real) :
    ∀ p ∈ resonatorPrimes N, p.Prime := by
  classical
  intro p hp
  exact (Finset.mem_filter.mp hp).2

/-- The finite prime set really contains the support; this is not assumed. -/
theorem primeCoeff_eq_zero_of_not_mem (N : Real) (p : Nat)
    (hp : p ∉ resonatorPrimes N) : primeCoeff N p = 0 := by
  classical
  unfold primeCoeff
  split_ifs with h
  · exfalso
    apply hp
    apply Finset.mem_filter.mpr
    refine ⟨?_, h.1⟩
    exact Finset.mem_Icc.mpr ⟨h.1.one_lt.le, Nat.le_floor h.2.2⟩
  · rfl

theorem resonatorCoeff_mul_of_coprime (N : Real) {m n : Nat}
    (hmn : Nat.Coprime m n) :
    resonatorCoeff N (m * n) = resonatorCoeff N m * resonatorCoeff N n := by
  simp only [resonatorCoeff_eq_sfCoeff,
    HardySupport.sfCoeff_mul_of_coprime _ hmn]

theorem resonatorCoeff_prime_pow (N : Real) {p k : Nat}
    (hp : p.Prime) (hk : 2 <= k) : resonatorCoeff N (p ^ k) = 0 := by
  rw [resonatorCoeff_eq_sfCoeff]
  exact HardySupport.sfCoeff_prime_pow _ hp hk

/-- Exact denominator-completion error, before any asymptotic prime estimates.
This is the finite form of the Rankin step at manuscript lines 757-759. -/
theorem resonator_mass_rankin {N sigma : Real}
    (hN : 0 < N) (hsigma : 0 <= sigma) :
    0 <= eulerMass N - (positiveIntegersUpTo N).sum
      (fun n => (resonatorCoeff N n) ^ 2) ∧
    eulerMass N - (positiveIntegersUpTo N).sum
      (fun n => (resonatorCoeff N n) ^ 2) <=
      N ^ (-sigma) * (resonatorPrimes N).prod
        (fun p => 1 + (primeCoeff N p) ^ 2 * (p : Real) ^ sigma) := by
  simpa only [eulerMass, positiveIntegersUpTo, resonatorCoeff_eq_sfCoeff] using
    HardySupport.sfCoeff_square_rankin (primeCoeff N) (resonatorPrimes N)
      (resonatorPrimes_prime N) (primeCoeff_eq_zero_of_not_mem N) hN hsigma

/-- Identify the genuine double sum, including its original real cutoffs and
coprimality condition, with the generic two-weight gain. -/
theorem resonatorGain_eq_coprimeGain (N : Real) :
    resonatorGain N = HardySupport.coprimeGain
      (fun p => (primeCoeff N p) ^ 2)
      (fun p => primeCoeff N p / Real.sqrt (p : Real)) N := by
  classical
  unfold resonatorGain HardySupport.coprimeGain
  simp only [positiveIntegersUpTo, HardySupport.sfCoeff_sq,
    HardySupport.sfCoeff_div_sqrt, <- resonatorCoeff_eq_sfCoeff]
  apply Finset.sum_congr rfl
  intro d _
  have hfilter :
      (Finset.Icc 1 (Nat.floor (N / (d : Real)))).filter
        (fun m => Nat.Coprime m d) =
      (Finset.Icc 1 (Nat.floor (N / (d : Real)))).filter
        (fun m => Nat.Coprime d m) := by
    ext m
    simp only [Finset.mem_filter, Nat.coprime_comm]
  rw [hfilter]

/-- Complete numerator Euler product. -/
def gainProduct (N : Real) : Real :=
  (resonatorPrimes N).prod
    (fun p => 1 + (primeCoeff N p) ^ 2 + primeCoeff N p / Real.sqrt (p : Real))

/-- Exact error quantity to be estimated in the analytic part of Rankin's trick.
Naming this expression is not an assertion that it is small. -/
def gainRankinError (N sigma : Real) : Real :=
  N ^ (-sigma) * (resonatorPrimes N).prod (fun p =>
    1 + ((primeCoeff N p) ^ 2 + primeCoeff N p / Real.sqrt (p : Real)) *
      (p : Real) ^ sigma)

/-- The full finite Rankin step for the coprime sum at manuscript lines 255-257.
No exponential smallness of the error is assumed or claimed. -/
theorem resonator_gain_rankin {N sigma : Real}
    (hN : 0 < N) (hsigma : 0 <= sigma) :
    0 <= gainProduct N - resonatorGain N ∧
    gainProduct N - resonatorGain N <= gainRankinError N sigma := by
  rw [resonatorGain_eq_coprimeGain]
  exact HardySupport.coprimeGain_rankin
    (fun p => (primeCoeff N p) ^ 2)
    (fun p => primeCoeff N p / Real.sqrt (p : Real))
    (resonatorPrimes N) (resonatorPrimes_prime N)
    (fun p hp => by dsimp; rw [primeCoeff_eq_zero_of_not_mem N p hp]; ring)
    (fun p hp => by dsimp; rw [primeCoeff_eq_zero_of_not_mem N p hp]; simp)
    (fun p => sq_nonneg _)
    (fun p => div_nonneg (primeCoeff_nonneg N p) (Real.sqrt_nonneg _)) hN hsigma

/-- An explicit finite sufficient condition for the paper's factor 1/2.
This lemma is NOT a proof that the displayed error condition eventually holds. -/
theorem half_gainProduct_le_of_rankin_error {N sigma : Real}
    (hN : 0 < N) (hsigma : 0 <= sigma)
    (herr : gainRankinError N sigma <= gainProduct N / 2) :
    gainProduct N / 2 <= resonatorGain N := by
  have h := (resonator_gain_rankin hN hsigma).2
  linarith

end HardyNearZeros
end
end

/-! ## HardyNearZeros.Taylor -/
section


/-!
# Quadratic remainder for a complex-valued function of a real variable

The proof uses the mean-value INEQUALITY twice, rather than the invalid assertion
that a complex vector-valued remainder equals a second derivative at one point.
Both signs of delta are handled on [-|delta|, |delta|]. No continuity of the
second derivative is assumed; actual first and second derivatives suffice.
-/

noncomputable section
namespace HardyNearZeros

theorem quadratic_remainder
    (f f' f'' : Real -> Complex) (delta B : Real) (hB : 0 <= B)
    (hf : ∀ x : Real, |x| <= |delta| -> HasDerivAt f (f' x) x)
    (hf' : ∀ x : Real, |x| <= |delta| -> HasDerivAt f' (f'' x) x)
    (hbound : ∀ x : Real, |x| <= |delta| -> ‖f'' x‖ <= B) :
    ‖f delta - f 0 - delta • f' 0‖ <= B * delta ^ 2 := by
  let s : Set Real := Set.Icc (-|delta|) |delta|
  have hs : Convex Real s := convex_Icc _ _
  have hzero : (0 : Real) ∈ s := by
    constructor <;> linarith [abs_nonneg delta]
  have hdelta : delta ∈ s := abs_le.mp (le_refl |delta|)
  have habs : ∀ x ∈ s, |x| <= |delta| := by
    intro x hx
    exact abs_le.mpr hx
  have hderivVariation : ∀ x ∈ s, ‖f' x - f' 0‖ <= B * |delta| := by
    intro x hx
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf' y (habs y hy)).hasDerivWithinAt)
      (fun y hy => hbound y (habs y hy)) hs hzero hx
    calc
      ‖f' x - f' 0‖ <= B * |x| := by
        simpa only [sub_zero, Real.norm_eq_abs] using h
      _ <= B * |delta| := mul_le_mul_of_nonneg_left (habs x hx) hB
  let r : Real -> Complex := fun x => f x - f 0 - x • f' 0
  have hr : ∀ x ∈ s, HasDerivWithinAt r (f' x - f' 0) s x := by
    intro x hx
    have h := ((hf x (habs x hx)).sub_const (f 0)).sub
      ((hasDerivAt_id x).smul_const (f' 0))
    have h' : HasDerivAt r (f' x - f' 0) x := by
      simpa [r] using h
    exact h'.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hr hderivVariation hs hzero hdelta
  calc
    ‖f delta - f 0 - delta • f' 0‖ <= B * |delta| * |delta| := by
      simpa [r, Real.norm_eq_abs] using h
    _ = B * delta ^ 2 := by rw [mul_assoc, ← pow_two, sq_abs]

end HardyNearZeros
end
end
