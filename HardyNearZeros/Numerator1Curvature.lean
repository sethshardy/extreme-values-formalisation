import HardyNearZeros.MertensInterval
import HardyNearZeros.Definitions
import HardySupport.MultiplicativeMoments

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.Numerator1PrimeInput -/
section


/-!
# The uniform weighted Mangoldt input for Proposition 1

Revision 11 source, repaired on Lean/Mathlib 4.24.0 in the local continuation.
See scripts/verify_prime_input.ps1 and validation/local-prime-core-status.json.
This proves a quantitative version of the innermost lower bound at manuscript
lines 508--512, including a threshold independent of m and N. It does not
identify a finite main term with the actual zero numerator.
-/
noncomputable section
namespace HardyNearZeros
namespace Numerator1PrimeInput
open Filter
open scoped Topology

def cutoff (T c m : Real) : Real := (T / (2 * Real.pi)) ^ c / m

theorem cutoff_log {T m : Real} (c : Real) (hT : 0 < T) (hm : 0 < m) :
    Real.log (cutoff T c m) =
      c * (Real.log T - Real.log (2 * Real.pi)) - Real.log m := by
  unfold cutoff
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos (div_pos hT (by positivity)) _))
      (ne_of_gt hm), Real.log_rpow (div_pos hT (by positivity)),
    Real.log_div (ne_of_gt hT) (by positivity)]

/-- An explicit cutoff bound. The only additional premises here are elementary
height inequalities, which the final theorem discharges uniformly. -/
theorem moment_at_cutoff {T c epsilon m : Real}
    (hT : 1 < T) (he : 0 < epsilon) (hm : 0 < m)
    (hmT : m <= T ^ (c - epsilon))
    (hlarge : 128 <= (epsilon / 2) * Real.log T)
    (hbuffer : c * Real.log (2 * Real.pi) <= (epsilon / 2) * Real.log T) :
    (epsilon ^ 2 / 64) * (Real.log T) ^ 2 <=
      MangoldtLogMoment.moment (cutoff T c m) := by
  have hT0 : 0 < T := by linarith
  have hx : 0 < cutoff T c m :=
    div_pos (Real.rpow_pos_of_pos (div_pos hT0 (by positivity)) _) hm
  have hmlog := Real.log_le_log hm hmT
  rw [Real.log_rpow hT0] at hmlog
  have hlower : (epsilon / 2) * Real.log T <= Real.log (cutoff T c m) := by
    rw [cutoff_log c hT0 hm]
    nlinarith
  have hmain := MangoldtLogMoment.moment_lower hx (hlarge.trans hlower)
  have hsq : ((epsilon / 2) * Real.log T) ^ 2 <=
      (Real.log (cutoff T c m)) ^ 2 := by
    nlinarith
  have hscale : (epsilon ^ 2 / 64) * (Real.log T) ^ 2 =
      ((epsilon / 2) * Real.log T) ^ 2 / 16 := by ring
  rw [hscale]
  exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans hmain

/-- The height threshold is chosen before m, so the lower estimate is uniform
throughout 0 < m <= T^(c-epsilon). No RH or GRH is used. -/
theorem eventually_moment_at_cutoff (c : Real) {epsilon : Real} (he : 0 < epsilon) :
    ∀ᶠ T : Real in atTop, forall m : Real,
      0 < m -> m <= T ^ (c - epsilon) ->
        (epsilon ^ 2 / 64) * (Real.log T) ^ 2 <=
          MangoldtLogMoment.moment (cutoff T c m) := by
  have hlarge : ∀ᶠ T : Real in atTop, 256 / epsilon <= Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hbuffer : ∀ᶠ T : Real in atTop,
      (2 * c * Real.log (2 * Real.pi)) / epsilon <= Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : Real), hlarge, hbuffer] with T hT hL hB
  intro m hm hmT
  have hL' := (div_le_iff₀ he).mp hL
  have hB' := (div_le_iff₀ he).mp hB
  exact moment_at_cutoff hT he hm hmT (by nlinarith) (by nlinarith)

/-- Explicit threshold formulation, convenient for the paper's quantifiers. -/
theorem uniform_moment_at_cutoff (c : Real) {epsilon : Real} (he : 0 < epsilon) :
    Exists (fun T0 : Real => 2 <= T0 ∧
      forall T m : Real, T0 <= T -> 0 < m -> m <= T ^ (c - epsilon) ->
        (epsilon ^ 2 / 64) * (Real.log T) ^ 2 <=
          MangoldtLogMoment.moment (cutoff T c m)) := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_moment_at_cutoff c he)
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T m hT hm hmT
  exact hT1 T ((le_max_right _ _).trans hT) m hm hmT

end Numerator1PrimeInput
end HardyNearZeros
end
end

/-! ## HardyNearZeros.Numerator1PositiveSlice -/
section



/-!
# The n'=1 positive slice in the first numerator's main term

Revision 11. UNCOMPILED SOURCE. This is ONLY the slice at manuscript line 508,
not the whole M1 and not an approximation theorem for a zeta numerator.
No proposed correction to the empty range at line 502 is silently applied:
the positive slice is stated explicitly, as in line 508.
-/
noncomputable section
namespace HardyNearZeros
namespace Numerator1PositiveSlice
open Filter
open scoped Topology

def phase (n : Nat) (t : Real) : Complex :=
  Complex.exp ((-Complex.I * (Real.log (n : Real) : Complex)) * (t : Complex))

/-- Minus sum Lambda(n)/n * n^(-it), over positive integers up to X. -/
def kernel (X t : Real) : Complex :=
  (positiveIntegersUpTo X).sum (fun n =>
    (-(ArithmeticFunction.vonMangoldt n / (n : Real) : Real) : Complex) * phase n t)

def kernelD1 (X t : Real) : Complex :=
  (positiveIntegersUpTo X).sum (fun n =>
    (Complex.I *
      ((ArithmeticFunction.vonMangoldt n * Real.log (n : Real) / (n : Real) : Real) : Complex)) *
        phase n t)

theorem hasDerivAt_phase (n : Nat) (t : Real) :
    HasDerivAt (phase n)
      ((-Complex.I * (Real.log (n : Real) : Complex)) * phase n t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul
    (-Complex.I * (Real.log (n : Real) : Complex))).cexp
  unfold phase
  simpa only [id_eq, Complex.ofReal_one, one_mul, mul_one, mul_comm] using h

theorem hasDerivAt_kernel (X t : Real) :
    HasDerivAt (kernel X) (kernelD1 X t) t := by
  unfold kernel kernelD1
  apply HasDerivAt.fun_sum
  intro n hn
  have h := (hasDerivAt_phase n t).const_mul
    (-(ArithmeticFunction.vonMangoldt n / (n : Real) : Real) : Complex)
  convert h using 1 <;> push_cast <;> ring

/-- This is a statement about the actual derivative, not a named surrogate. -/
theorem im_deriv_kernel_zero (X : Real) :
    (deriv (kernel X) 0).im = MangoldtLogMoment.moment X := by
  rw [(hasDerivAt_kernel X 0).deriv]
  simp only [kernelD1, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Complex.im_sum, Complex.I_mul_im, Complex.ofReal_re,
    positiveIntegersUpTo, MangoldtLogMoment.moment]

def coprimeIndices (N : Real) (d : Nat) : Finset Nat := by
  classical
  exact (positiveIntegersUpTo (N / (d : Real))).filter (fun m => Nat.Coprime m d)

def value (N T c t : Real) : Complex :=
  ((T / (2 * Real.pi) : Real) : Complex) *
    (positiveIntegersUpTo N).sum (fun d =>
      (((resonatorCoeff N d) ^ 2 : Real) : Complex) *
        (coprimeIndices N d).sum (fun m =>
          ((resonatorCoeff N m / Real.sqrt (m : Real) : Real) : Complex) *
            kernel (Numerator1PrimeInput.cutoff T c (m : Real)) t))

def first (N T c t : Real) : Complex :=
  ((T / (2 * Real.pi) : Real) : Complex) *
    (positiveIntegersUpTo N).sum (fun d =>
      (((resonatorCoeff N d) ^ 2 : Real) : Complex) *
        (coprimeIndices N d).sum (fun m =>
          ((resonatorCoeff N m / Real.sqrt (m : Real) : Real) : Complex) *
            kernelD1 (Numerator1PrimeInput.cutoff T c (m : Real)) t))

theorem hasDerivAt_value (N T c t : Real) :
    HasDerivAt (value N T c) (first N T c t) t := by
  unfold value first
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro d hd
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro m hm
  exact (hasDerivAt_kernel (Numerator1PrimeInput.cutoff T c (m : Real)) t).const_mul _

/-- Exact derivative identity with the original positive weights. -/
theorem im_deriv_value_zero (N T c : Real) :
    (deriv (value N T c) 0).im =
      (T / (2 * Real.pi)) *
        (positiveIntegersUpTo N).sum (fun d =>
          (resonatorCoeff N d)^2 *
            (coprimeIndices N d).sum (fun m =>
              (resonatorCoeff N m / Real.sqrt (m : Real)) *
                MangoldtLogMoment.moment (Numerator1PrimeInput.cutoff T c (m : Real)))) := by
  rw [(hasDerivAt_value N T c 0).deriv]
  simp only [first, kernelD1, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero, zero_add,
    positiveIntegersUpTo, MangoldtLogMoment.moment]

/-- The real bounds on every member of the actual inner finite set. -/
theorem inner_bounds {N : Real} {d m : Nat} (hN : 0 <= N)
    (hd : d ∈ positiveIntegersUpTo N) (hm : m ∈ coprimeIndices N d) :
    0 < (m : Real) ∧ (m : Real) <= N := by
  have hd1 : (1 : Real) <= d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
  have hd0 : (0 : Real) < d := by linarith
  have hmi := (Finset.mem_filter.mp hm).1
  have hm1 : (1 : Real) <= m := by exact_mod_cast (Finset.mem_Icc.mp hmi).1
  have hmcut : (m : Real) <= N / (d : Real) :=
    (show (m : Real) <= (Nat.floor (N / (d : Real)) : Real) by
      exact_mod_cast (Finset.mem_Icc.mp hmi).2).trans
        (Nat.floor_le (div_nonneg hN hd0.le))
  refine ⟨by linarith, hmcut.trans ?_⟩
  apply (div_le_iff₀ hd0).mpr
  nlinarith [mul_nonneg hN (sub_nonneg.mpr hd1)]

/-- Weighted assembly for this slice only. It makes no claim about omitted
positive terms, the opposite-frequency correction, or approximation errors. -/
theorem slope_lower_from_moment {N T c K : Real}
    (hT : 0 <= T)
    (hlocal : forall d, d ∈ positiveIntegersUpTo N ->
      forall m, m ∈ coprimeIndices N d ->
        K <= MangoldtLogMoment.moment (Numerator1PrimeInput.cutoff T c (m : Real))) :
    (T / (2 * Real.pi)) * K * resonatorGain N <=
      (deriv (value N T c) 0).im := by
  rw [im_deriv_value_zero]
  have hs : K * resonatorGain N <=
      (positiveIntegersUpTo N).sum (fun d =>
        (resonatorCoeff N d)^2 *
          (coprimeIndices N d).sum (fun m =>
            (resonatorCoeff N m / Real.sqrt (m : Real)) *
              MangoldtLogMoment.moment (Numerator1PrimeInput.cutoff T c (m : Real)))) := by
    unfold resonatorGain
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hi := Finset.sum_le_sum (s := coprimeIndices N d) (fun m hm =>
      mul_le_mul_of_nonneg_left (hlocal d hd m hm)
        (div_nonneg (resonatorCoeff_nonneg N m) (Real.sqrt_nonneg (m : Real))))
    have hi' : K * (coprimeIndices N d).sum
        (fun m => resonatorCoeff N m / Real.sqrt (m : Real)) <=
        (coprimeIndices N d).sum (fun m =>
          (resonatorCoeff N m / Real.sqrt (m : Real)) *
            MangoldtLogMoment.moment (Numerator1PrimeInput.cutoff T c (m : Real))) := by
      simpa only [Finset.mul_sum, mul_comm] using hi
    have hh := mul_le_mul_of_nonneg_left hi' (sq_nonneg (resonatorCoeff N d))
    simpa only [coprimeIndices, mul_left_comm, mul_assoc] using hh
  have hh := mul_le_mul_of_nonneg_left hs
    (div_nonneg hT (mul_pos (by norm_num : (0 : Real) < 2) Real.pi_pos).le)
  simpa only [mul_assoc] using hh

/-- The threshold is independent of N and every summation index. No RH, GRH,
prime lower bound, or local numerical height condition is assumed here. -/
theorem eventually_slope_lower (c : Real) {epsilon : Real} (he : 0 < epsilon) :
    ∀ᶠ T : Real in atTop, forall N : Real,
      0 <= N -> N <= T ^ (c - epsilon) ->
        (epsilon ^ 2 / (128 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N <=
          (deriv (value N T c) 0).im := by
  filter_upwards [Numerator1PrimeInput.eventually_moment_at_cutoff c he,
    eventually_gt_atTop (0 : Real)] with T hmoment hT
  intro N hN hNrange
  have h := slope_lower_from_moment (c := c) hT.le (K := epsilon ^ 2 / 64 * (Real.log T)^2)
    (fun d hd m hm =>
      hmoment (m : Real) (inner_bounds hN hd hm).1
        ((inner_bounds hN hd hm).2.trans hNrange))
  convert h using 1
  field_simp [ne_of_gt Real.pi_pos]
  <;> ring

/-- Explicit uniform threshold for the actual positive slice, not for M1. -/
theorem uniform_slope_lower (c : Real) {epsilon : Real} (he : 0 < epsilon) :
    Exists (fun T0 : Real => 2 <= T0 ∧
      forall T N : Real, T0 <= T -> 0 <= N -> N <= T ^ (c - epsilon) ->
        (epsilon ^ 2 / (128 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N <=
          (deriv (value N T c) 0).im) := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_slope_lower c he)
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hNrange
  exact hT1 T ((le_max_right _ _).trans hT) N hN hNrange

end Numerator1PositiveSlice
end HardyNearZeros
end
end

/-! ## HardyNearZeros.Numerator1PositiveMainTerm -/
section


/-!
# The two positive contributions to the first numerator main term

This finite candidate includes all n' and the tapered range, using Mathlib's
finite-sum calculus, order comparison, and real-power lemmas. Its bulk range
is the one used at manuscript line 508. Equality with the empty printed range
at line 502 is not asserted. Reindexing the explicit formula, the opposite
frequency correction and approximation errors are still separate obligations.
-/

noncomputable section
namespace HardyNearZeros
namespace Numerator1PositiveMainTerm
open Filter
open scoped Topology
open Numerator1PositiveSlice (phase coprimeIndices)

def weight (N : Real) (n : Nat) : Real := resonatorCoeff N n / Real.sqrt (n : Real)

theorem weight_nonneg (N : Real) (n : Nat) : 0 ≤ weight N n :=
  div_nonneg (resonatorCoeff_nonneg N n) (Real.sqrt_nonneg _)

@[simp] theorem weight_one (N : Real) : weight N 1 = 1 := by
  simp [weight]

def nIndices (N : Real) (d m : Nat) : Finset Nat :=
  (coprimeIndices N d).filter (fun n => Nat.Coprime n m)

theorem one_mem_nIndices {N : Real} {d m : Nat} (hm : m ∈ coprimeIndices N d) :
    1 ∈ nIndices N d m := by
  have hmi := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hbound : 1 ≤ Nat.floor (N / (d : Real)) := hmi.1.trans hmi.2
  simp [nIndices, coprimeIndices, positiveIntegersUpTo, hbound]

def weightedKernel (X : Real) (n : Nat) (a : Nat → Real) (t : Real) : Complex :=
  (positiveIntegersUpTo X).sum (fun l =>
    ((-(a l * ArithmeticFunction.vonMangoldt (l * n) / (l : Real)) : Real) : Complex) *
      phase (l * n) t)

def weightedFirst (X : Real) (n : Nat) (a : Nat → Real) (t : Real) : Complex :=
  (positiveIntegersUpTo X).sum (fun l =>
    (Complex.I * ((a l * ArithmeticFunction.vonMangoldt (l * n) *
      Real.log ((l * n : Nat) : Real) / (l : Real) : Real) : Complex)) * phase (l * n) t)

def weightedMoment (X : Real) (n : Nat) (a : Nat → Real) : Real :=
  (positiveIntegersUpTo X).sum (fun l =>
    a l * ArithmeticFunction.vonMangoldt (l * n) *
      Real.log ((l * n : Nat) : Real) / (l : Real))

theorem hasDerivAt_weightedKernel (X : Real) (n : Nat) (a : Nat → Real) (t : Real) :
    HasDerivAt (weightedKernel X n a) (weightedFirst X n a t) t := by
  unfold weightedKernel weightedFirst
  apply HasDerivAt.fun_sum
  intro l hl
  have h := (Numerator1PositiveSlice.hasDerivAt_phase (l * n) t).const_mul
    (((-(a l * ArithmeticFunction.vonMangoldt (l * n) / (l : Real)) : Real) : Complex))
  convert h using 1 <;> push_cast <;> ring

theorem im_weightedFirst_zero (X : Real) (n : Nat) (a : Nat → Real) :
    (weightedFirst X n a 0).im = weightedMoment X n a := by
  simp only [weightedFirst, weightedMoment, phase, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, Complex.im_sum, Complex.I_mul_im, Complex.ofReal_re]

theorem weightedMoment_nonneg {X : Real} (n : Nat) {a : Nat → Real}
    (ha : ∀ l ∈ positiveIntegersUpTo X, 0 ≤ a l) :
    0 ≤ weightedMoment X n a := by
  apply Finset.sum_nonneg
  intro l hl
  exact div_nonneg
    (mul_nonneg (mul_nonneg (ha l hl) ArithmeticFunction.vonMangoldt_nonneg)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg l)

theorem weightedMoment_one (X : Real) :
    weightedMoment X 1 (fun _ => 1) = MangoldtLogMoment.moment X := by
  simp only [weightedMoment, Nat.mul_one, one_mul, positiveIntegersUpTo,
    MangoldtLogMoment.moment]

def upperCutoff (T c : Real) (m : Nat) : Real := (T / Real.pi) ^ c / (m : Real)

def taper (T c : Real) (m l : Nat) : Real :=
  if Numerator1PrimeInput.cutoff T c (m : Real) < (l : Real) then
    T / Real.pi - ((l : Real) * (m : Real)) ^ (1 / c)
  else 0

theorem taper_nonneg {T c : Real} {m : Nat} (hT : 0 ≤ T) (hc : 0 < c)
    (hm : 0 < (m : Real)) {l : Nat} (hl : l ∈ positiveIntegersUpTo (upperCutoff T c m)) :
    0 ≤ taper T c m l := by
  unfold taper
  split_ifs with h
  · have hbase : 0 ≤ T / Real.pi := div_nonneg hT Real.pi_pos.le
    have hcut : 0 ≤ upperCutoff T c m := div_nonneg (Real.rpow_nonneg hbase _) hm.le
    have hlcut : (l : Real) ≤ upperCutoff T c m :=
      (show (l : Real) ≤ (Nat.floor (upperCutoff T c m) : Real) by
        exact_mod_cast (Finset.mem_Icc.mp hl).2).trans (Nat.floor_le hcut)
    have hprod : (l : Real) * (m : Real) ≤ (T / Real.pi) ^ c :=
      (le_div_iff₀ hm).mp hlcut
    have hpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg l) hm.le)
      hprod (le_of_lt (one_div_pos.mpr hc))
    rw [one_div, Real.rpow_rpow_inv hbase (ne_of_gt hc)] at hpow
    simpa only [one_div] using sub_nonneg.mpr hpow
  · exact le_rfl

def mainKernel (T c : Real) (m n : Nat) (t : Real) : Complex :=
  ((T / (2 * Real.pi) : Real) : Complex) *
      weightedKernel (Numerator1PrimeInput.cutoff T c (m : Real)) n (fun _ => 1) t +
    weightedKernel (upperCutoff T c m) n (taper T c m) t

def mainFirst (T c : Real) (m n : Nat) (t : Real) : Complex :=
  ((T / (2 * Real.pi) : Real) : Complex) *
      weightedFirst (Numerator1PrimeInput.cutoff T c (m : Real)) n (fun _ => 1) t +
    weightedFirst (upperCutoff T c m) n (taper T c m) t

def mainMoment (T c : Real) (m n : Nat) : Real :=
  (T / (2 * Real.pi)) *
      weightedMoment (Numerator1PrimeInput.cutoff T c (m : Real)) n (fun _ => 1) +
    weightedMoment (upperCutoff T c m) n (taper T c m)

theorem hasDerivAt_mainKernel (T c : Real) (m n : Nat) (t : Real) :
    HasDerivAt (mainKernel T c m n) (mainFirst T c m n t) t := by
  exact ((hasDerivAt_weightedKernel _ _ _ _).const_mul _).add
    (hasDerivAt_weightedKernel _ _ _ _)

theorem im_mainFirst_zero (T c : Real) (m n : Nat) :
    (mainFirst T c m n 0).im = mainMoment T c m n := by
  simp only [mainFirst, mainMoment, Complex.add_im, Complex.im_ofReal_mul,
    im_weightedFirst_zero]

theorem mainMoment_nonneg {T c : Real} {m : Nat} (hT : 0 ≤ T) (hc : 0 < c)
    (hm : 0 < (m : Real)) (n : Nat) : 0 ≤ mainMoment T c m n := by
  exact add_nonneg
    (mul_nonneg (div_nonneg hT (by positivity))
      (weightedMoment_nonneg n (fun _ _ => by norm_num)))
    (weightedMoment_nonneg n (fun _ hl => taper_nonneg hT hc hm hl))

theorem mainMoment_one_ge {T c : Real} {m : Nat} (hT : 0 ≤ T) (hc : 0 < c)
    (hm : 0 < (m : Real)) :
    (T / (2 * Real.pi)) * MangoldtLogMoment.moment
      (Numerator1PrimeInput.cutoff T c (m : Real)) ≤ mainMoment T c m 1 := by
  unfold mainMoment
  rw [weightedMoment_one]
  exact le_add_of_nonneg_right
    (weightedMoment_nonneg 1 (fun _ hl => taper_nonneg hT hc hm hl))

def value (N T c t : Real) : Complex :=
  (positiveIntegersUpTo N).sum (fun d =>
    (((resonatorCoeff N d) ^ 2 : Real) : Complex) *
      (coprimeIndices N d).sum (fun m => ((weight N m : Real) : Complex) *
        (nIndices N d m).sum (fun n => ((weight N n : Real) : Complex) *
          mainKernel T c m n t)))

def first (N T c t : Real) : Complex :=
  (positiveIntegersUpTo N).sum (fun d =>
    (((resonatorCoeff N d) ^ 2 : Real) : Complex) *
      (coprimeIndices N d).sum (fun m => ((weight N m : Real) : Complex) *
        (nIndices N d m).sum (fun n => ((weight N n : Real) : Complex) *
          mainFirst T c m n t)))

theorem hasDerivAt_value (N T c t : Real) :
    HasDerivAt (value N T c) (first N T c t) t := by
  unfold value first
  apply HasDerivAt.fun_sum
  intro d hd
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro m hm
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro n hn
  exact (hasDerivAt_mainKernel T c m n t).const_mul _

theorem im_deriv_value_zero (N T c : Real) :
    (deriv (value N T c) 0).im =
      (positiveIntegersUpTo N).sum (fun d => (resonatorCoeff N d) ^ 2 *
        (coprimeIndices N d).sum (fun m => weight N m *
          (nIndices N d m).sum (fun n => weight N n * mainMoment T c m n))) := by
  rw [(hasDerivAt_value N T c 0).deriv]
  simp only [first, Complex.im_sum, Complex.im_ofReal_mul, im_mainFirst_zero]

theorem slope_ge_positiveSlice {N T c : Real} (hT : 0 ≤ T) (hc : 0 < c) :
    (deriv (Numerator1PositiveSlice.value N T c) 0).im ≤
      (deriv (value N T c) 0).im := by
  have hslice : (deriv (Numerator1PositiveSlice.value N T c) 0).im =
      (positiveIntegersUpTo N).sum (fun d => (resonatorCoeff N d) ^ 2 *
        (coprimeIndices N d).sum (fun m => weight N m *
          ((T / (2 * Real.pi)) * MangoldtLogMoment.moment
            (Numerator1PrimeInput.cutoff T c (m : Real))))) := by
    rw [Numerator1PositiveSlice.im_deriv_value_zero]
    simp only [Finset.mul_sum, weight]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hslice, im_deriv_value_zero]
  apply Finset.sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg N m)
  have hm0 : 0 < (m : Real) := by
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hs := Finset.single_le_sum (s := nIndices N d m) (a := 1)
    (fun n _ => mul_nonneg (weight_nonneg N n) (mainMoment_nonneg hT hc hm0 n))
    (one_mem_nIndices hm)
  exact (mainMoment_one_ge hT hc hm0).trans (by simpa only [weight_one, one_mul] using hs)

theorem eventually_slope_lower {c : Real} (hc : 0 < c) {epsilon : Real}
    (he : 0 < epsilon) :
    ∀ᶠ T : Real in atTop, ∀ N : Real, 0 ≤ N → N ≤ T ^ (c - epsilon) →
      (epsilon ^ 2 / (128 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        (deriv (value N T c) 0).im := by
  filter_upwards [Numerator1PositiveSlice.eventually_slope_lower c he,
    eventually_ge_atTop (0 : Real)] with T hs hT
  intro N hN hrange
  exact (hs N hN hrange).trans (slope_ge_positiveSlice hT hc)

theorem uniform_slope_lower {c : Real} (hc : 0 < c) {epsilon : Real}
    (he : 0 < epsilon) :
    ∃ T0 : Real, 2 ≤ T0 ∧ ∀ T N : Real, T0 ≤ T → 0 ≤ N → N ≤ T ^ (c - epsilon) →
      (epsilon ^ 2 / (128 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        (deriv (value N T c) 0).im := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_slope_lower hc he)
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hrange
  exact hT1 T ((le_max_right _ _).trans hT) N hN hrange

end Numerator1PositiveMainTerm
end HardyNearZeros
end
end

/-! ## HardyNearZeros.Numerator1Correction -/
section


/-!
# The opposite-frequency finite correction in Proposition 1

This is the prime-divisor expression at manuscript lines 543--555. The
derivatives and explicit losses below concern this actual finite expression.
Its connection to the explicit formula and the eventual absorption of its
loss remain separate steps.
-/
noncomputable section
namespace HardyNearZeros
namespace Numerator1Correction
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (weight weight_nonneg)

def primeLogCap (N : Real) : Real := (Real.log (resonatorL N)) ^ 2

def primeLogMoment (m k : Nat) : Real :=
  m.primeFactors.sum (fun p => (Real.log (p : Real)) ^ k)

theorem primeLogMoment_nonneg (m k : Nat) : 0 ≤ primeLogMoment m k :=
  Finset.sum_nonneg (fun p _ => pow_nonneg (Real.log_natCast_nonneg p) k)

theorem squarefree_of_resonatorCoeff_ne_zero {N : Real} {m : Nat}
    (hr : resonatorCoeff N m ≠ 0) : Squarefree m := by
  by_contra hs
  simp [resonatorCoeff, hs] at hr

theorem primeCoeff_ne_zero_of_resonatorCoeff_ne_zero {N : Real} {m p : Nat}
    (hr : resonatorCoeff N m ≠ 0) (hp : p ∈ m.primeFactors) : primeCoeff N p ≠ 0 := by
  have hm0 : m ≠ 0 := by intro h; subst m; simp at hr
  have hs := squarefree_of_resonatorCoeff_ne_zero hr
  have hprod : m.primeFactors.prod (primeCoeff N) ≠ 0 := by
    simpa only [resonatorCoeff, if_neg hm0, if_pos hs] using hr
  exact Finset.prod_ne_zero_iff.mp hprod p hp

theorem log_prime_le_cap {N : Real} {m p : Nat}
    (hr : resonatorCoeff N m ≠ 0) (hp : p ∈ m.primeFactors) :
    Real.log (p : Real) ≤ primeLogCap N := by
  have hp0 := primeCoeff_ne_zero_of_resonatorCoeff_ne_zero hr hp
  have hsupport : p.Prime ∧ (resonatorL N) ^ 2 ≤ (p : Real) ∧
      (p : Real) ≤ primeCutoff N := by
    by_contra h
    simp [primeCoeff, h] at hp0
  have h := Real.log_le_log (by exact_mod_cast hsupport.1.pos) hsupport.2.2
  simpa only [primeCutoff, Real.log_exp, primeLogCap] using h

theorem sum_log_primeFactors {m : Nat} (hm : Squarefree m) :
    m.primeFactors.sum (fun p => Real.log (p : Real)) = Real.log (m : Real) := by
  have h := Real.log_prod m.primeFactors (fun p => (p : Real)) (fun p hp => by
    change (p : Real) ≠ 0
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm] at h
  exact h.symm

theorem primeLogMoment_le {N : Real} {m : Nat} (hr : resonatorCoeff N m ≠ 0)
    (k : Nat) : primeLogMoment m (k + 1) ≤
      (primeLogCap N) ^ k * Real.log (m : Real) := by
  have h := Finset.sum_le_sum (s := m.primeFactors) (fun p hp =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_natCast_nonneg p) (log_prime_le_cap hr hp) k)
      (Real.log_natCast_nonneg p))
  simpa only [primeLogMoment, pow_succ, ← Finset.mul_sum,
    sum_log_primeFactors (squarefree_of_resonatorCoeff_ne_zero hr)] using h

theorem weighted_primeLogMoment_le (N : Real) (m k : Nat) :
    weight N m * primeLogMoment m (k + 1) ≤
      weight N m * ((primeLogCap N) ^ k * Real.log (m : Real)) := by
  by_cases hr : resonatorCoeff N m = 0
  · simp [weight, hr]
  · exact mul_le_mul_of_nonneg_left (primeLogMoment_le hr k) (weight_nonneg N m)

def phase (p : Nat) (t : Real) : Complex :=
  Complex.exp ((Complex.I * (Real.log (p : Real) : Complex)) * (t : Complex))

theorem hasDerivAt_phase (p : Nat) (t : Real) :
    HasDerivAt (phase p) ((Complex.I * (Real.log (p : Real) : Complex)) * phase p t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul
    (Complex.I * (Real.log (p : Real) : Complex))).cexp
  unfold phase
  simpa only [id_eq, Complex.ofReal_one, one_mul, mul_one, mul_comm] using h

theorem norm_phase (p : Nat) (t : Real) : ‖phase p t‖ = 1 := by
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, Real.exp_zero]

def kernel (m : Nat) (t : Real) : Complex :=
  -(m.primeFactors.sum (fun p => (Real.log (p : Real) : Complex) * phase p t))

def kernelFirst (m : Nat) (t : Real) : Complex :=
  -(m.primeFactors.sum (fun p =>
    (Complex.I * ((Real.log (p : Real)) ^ 2 : Real)) * phase p t))

def kernelSecond (m : Nat) (t : Real) : Complex :=
  m.primeFactors.sum (fun p => (((Real.log (p : Real)) ^ 3 : Real) : Complex) * phase p t)

theorem hasDerivAt_kernel (m : Nat) (t : Real) :
    HasDerivAt (kernel m) (kernelFirst m t) t := by
  unfold kernel kernelFirst
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro p hp
  convert (hasDerivAt_phase p t).const_mul (Real.log (p : Real) : Complex) using 1
  push_cast
  ring

theorem hasDerivAt_kernelFirst (m : Nat) (t : Real) :
    HasDerivAt (kernelFirst m) (kernelSecond m t) t := by
  have h := (HasDerivAt.fun_sum (u := m.primeFactors) (fun p _ =>
    (hasDerivAt_phase p t).const_mul
      (Complex.I * (((Real.log (p : Real)) ^ 2 : Real) : Complex)))).neg
  unfold kernelFirst kernelSecond
  convert h using 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem im_kernelFirst_zero (m : Nat) : (kernelFirst m 0).im = -primeLogMoment m 2 := by
  simp only [kernelFirst, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Complex.neg_im, Complex.im_sum, Complex.I_mul_im, Complex.ofReal_re,
    primeLogMoment]

theorem norm_kernelSecond_le (m : Nat) (t : Real) :
    ‖kernelSecond m t‖ ≤ primeLogMoment m 3 := by
  unfold kernelSecond primeLogMoment
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro p hp
  simp only [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg p) 3), le_refl]

def mass (N : Real) (k : Nat) : Real :=
  (positiveIntegersUpTo N).sum (fun d => (resonatorCoeff N d) ^ 2 *
    (coprimeIndices N d).sum (fun m => weight N m * primeLogMoment m k))

theorem mass_nonneg (N : Real) (k : Nat) : 0 ≤ mass N k := by
  apply Finset.sum_nonneg
  intro d hd
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun m _ =>
    mul_nonneg (weight_nonneg N m) (primeLogMoment_nonneg m k)))

theorem mass_le {N : Real} (hN : 0 ≤ N) (k : Nat) :
    mass N (k + 1) ≤ (primeLogCap N) ^ k * Real.log N * resonatorGain N := by
  let C := (primeLogCap N) ^ k * Real.log N
  have hterm : ∀ d ∈ positiveIntegersUpTo N, ∀ m ∈ coprimeIndices N d,
      weight N m * primeLogMoment m (k + 1) ≤ weight N m * C := by
    intro d hd m hm
    have hmb := Numerator1PositiveSlice.inner_bounds hN hd hm
    have hl := Real.log_le_log hmb.1 hmb.2
    have hp : 0 ≤ (primeLogCap N) ^ k := pow_nonneg (sq_nonneg _) _
    exact (weighted_primeLogMoment_le N m k).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp) (weight_nonneg N m))
  calc
    _ ≤ (positiveIntegersUpTo N).sum (fun d => (resonatorCoeff N d) ^ 2 *
        (coprimeIndices N d).sum (fun m => weight N m * C)) := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m hm => hterm d hd m hm))
        (sq_nonneg _)
    _ = _ := by
      unfold resonatorGain
      simp only [Finset.mul_sum, weight, coprimeIndices]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [C]
      ring

def assemble (f : Nat → Real → Complex) (N T t : Real) : Complex :=
  ((T / (2 * Real.pi) : Real) : Complex) *
    (positiveIntegersUpTo N).sum (fun d => (((resonatorCoeff N d) ^ 2 : Real) : Complex) *
      (coprimeIndices N d).sum (fun m => ((weight N m : Real) : Complex) * f m t))

def value := assemble kernel
def first := assemble kernelFirst
def second := assemble kernelSecond

theorem hasDerivAt_assemble (f g : Nat → Real → Complex)
    (hf : ∀ m t, HasDerivAt (f m) (g m t) t) (N T t : Real) :
    HasDerivAt (assemble f N T) (assemble g N T t) t := by
  unfold assemble
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro d hd
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro m hm
  exact (hf m t).const_mul _

theorem hasDerivAt_value (N T t : Real) : HasDerivAt (value N T) (first N T t) t :=
  hasDerivAt_assemble kernel kernelFirst hasDerivAt_kernel N T t

theorem hasDerivAt_first (N T t : Real) : HasDerivAt (first N T) (second N T t) t :=
  hasDerivAt_assemble kernelFirst kernelSecond hasDerivAt_kernelFirst N T t

theorem im_deriv_value_zero (N T : Real) :
    (deriv (value N T) 0).im = -(T / (2 * Real.pi)) * mass N 2 := by
  rw [(hasDerivAt_value N T 0).deriv]
  simp only [first, assemble, Complex.im_ofReal_mul, Complex.im_sum,
    im_kernelFirst_zero, mul_neg, Finset.sum_neg_distrib, mass]
  ring

theorem im_deriv_value_nonpos {T : Real} (hT : 0 ≤ T) (N : Real) :
    (deriv (value N T) 0).im ≤ 0 := by
  rw [im_deriv_value_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hT (by positivity)))
    (mass_nonneg N 2)

theorem slope_loss_le {N T : Real} (hN : 0 ≤ N) (hT : 0 ≤ T) :
    |(deriv (value N T) 0).im| ≤
      (T / (2 * Real.pi)) * primeLogCap N * Real.log N * resonatorGain N := by
  rw [abs_of_nonpos (im_deriv_value_nonpos hT N), im_deriv_value_zero, neg_mul, neg_neg]
  have h := mul_le_mul_of_nonneg_left (mass_le hN 1)
    (div_nonneg hT (by positivity : (0 : Real) ≤ 2 * Real.pi))
  simpa only [pow_one, mul_assoc] using h

theorem norm_assemble_le (f : Nat → Real → Complex) (N : Real) {T : Real}
    (hT : 0 ≤ T) (t : Real) (k : Nat)
    (hf : ∀ m, ‖f m t‖ ≤ primeLogMoment m k) :
    ‖assemble f N T t‖ ≤ (T / (2 * Real.pi)) * mass N k := by
  have hi : ∀ d, ‖(coprimeIndices N d).sum
      (fun m => ((weight N m : Real) : Complex) * f m t)‖ ≤
      (coprimeIndices N d).sum (fun m => weight N m * primeLogMoment m k) := by
    intro d
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg N m)]
    exact mul_le_mul_of_nonneg_left (hf m) (weight_nonneg N m)
  unfold assemble
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hT (by positivity))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hT (by positivity))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hi d) (sq_nonneg _)

theorem second_bound {N T : Real} (hN : 0 ≤ N) (hT : 0 ≤ T) (t : Real) :
    ‖second N T t‖ ≤
      (T / (2 * Real.pi)) * (primeLogCap N) ^ 2 * Real.log N * resonatorGain N := by
  have h := (norm_assemble_le kernelSecond N hT t 3 (fun m => norm_kernelSecond_le m t)).trans
    (mul_le_mul_of_nonneg_left (mass_le hN 2) (div_nonneg hT (by positivity)))
  simpa only [second, mul_assoc] using h

def combined (N T c t : Real) : Complex :=
  Numerator1PositiveMainTerm.value N T c t + value N T t

theorem combined_slope_lower {N T c K : Real} (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hpos : K * resonatorGain N ≤ (deriv (Numerator1PositiveMainTerm.value N T c) 0).im) :
    (K - (T / (2 * Real.pi)) * primeLogCap N * Real.log N) * resonatorGain N ≤
      (deriv (combined N T c) 0).im := by
  have hder := (Numerator1PositiveMainTerm.hasDerivAt_value N T c 0).add
    (hasDerivAt_value N T 0)
  change HasDerivAt (combined N T c) _ 0 at hder
  rw [hder.deriv, Complex.add_im]
  rw [(Numerator1PositiveMainTerm.hasDerivAt_value N T c 0).deriv] at hpos
  have hneg := (abs_le.mp (slope_loss_le hN hT)).1
  rw [(hasDerivAt_value N T 0).deriv] at hneg
  nlinarith

theorem eventually_combined_slope_lower {c epsilon : Real} (hc : 0 < c)
    (he : 0 < epsilon) :
    ∀ᶠ T : Real in Filter.atTop, ∀ N : Real, 0 ≤ N → N ≤ T ^ (c - epsilon) →
      ((epsilon ^ 2 / (128 * Real.pi)) * T * (Real.log T) ^ 2 -
        (T / (2 * Real.pi)) * primeLogCap N * Real.log N) * resonatorGain N ≤
          (deriv (combined N T c) 0).im := by
  filter_upwards [Numerator1PositiveMainTerm.eventually_slope_lower hc he,
    Filter.eventually_ge_atTop (0 : Real)] with T hpos hT
  intro N hN hrange
  exact combined_slope_lower hN hT (hpos N hN hrange)

end Numerator1Correction
end HardyNearZeros
end
end

/-! ## HardyNearZeros.Numerator1Absorption -/
section


/-!
# Uniform absorption of Proposition 1's opposite-frequency correction

This follows the manuscript's comparison of log-prime losses with log T.
The small-N case is retained: (log L)^2 cannot be bounded uniformly near
L = 0, so primes dividing m <= N are bounded directly there.
No explicit formula or approximation to the actual numerator is asserted.
-/
noncomputable section
namespace HardyNearZeros.Numerator1Absorption
open Filter
open scoped Topology
open Numerator1PositiveSlice (coprimeIndices)
open Numerator1PositiveMainTerm (weight weight_nonneg)
open Numerator1Correction

def logPrimeEnvelope (T : ℝ) : ℝ := Real.exp 1 + (Real.log (Real.log T)) ^ 2

theorem logPrimeEnvelope_nonneg (T : ℝ) : 0 ≤ logPrimeEnvelope T :=
  add_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem primeLogCap_le_loglog_sq {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    primeLogCap N ≤ (Real.log (Real.log N)) ^ 2 := by
  have hu : Real.exp 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu0 : 0 < Real.log N := (Real.exp_pos _).trans_le hu
  have hu1 : 1 ≤ Real.log N := he.trans hu
  have hv : 1 ≤ Real.log (Real.log N) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hu
  have hsq : (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) :=
    Real.sq_sqrt (mul_nonneg hu0.le (by linarith))
  have hL0 : 0 ≤ resonatorL N := Real.sqrt_nonneg _
  have hL1 : 1 ≤ resonatorL N := by
    have hh := mul_le_mul hu1 hv (by norm_num : (0 : ℝ) ≤ 1) hu0.le
    nlinarith
  have hLu : resonatorL N ≤ Real.log N := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu0) hu0.le
    nlinarith
  have hl0 := Real.log_nonneg hL1
  have hll := Real.log_le_log (by linarith : 0 < resonatorL N) hLu
  unfold primeLogCap
  nlinarith

theorem log_prime_uniform {N T : ℝ} {m p : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hm : (m : ℝ) ≤ N)
    (hr : resonatorCoeff N m ≠ 0) (hp : p ∈ m.primeFactors) :
    Real.log (p : ℝ) ≤ logPrimeEnvelope T := by
  have hm0 : m ≠ 0 := by intro he; subst m; simp at hr
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hpm : (p : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactors hp)
  by_cases hlarge : Real.exp (Real.exp 1) ≤ N
  · have hu : 0 < Real.log N := by
      have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlarge
      rw [Real.log_exp] at hh
      exact (Real.exp_pos _).trans_le hh
    have hll := Real.log_le_log hu (Real.log_le_log (by linarith : 0 < N) hNT)
    have hv : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by
      have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlarge
      rw [Real.log_exp] at hh
      linarith [Real.add_one_le_exp (1 : ℝ)])
    have hh := (log_prime_le_cap hr hp).trans (primeLogCap_le_loglog_sq hlarge)
    have hs : (Real.log (Real.log N)) ^ 2 ≤ (Real.log (Real.log T)) ^ 2 := by nlinarith
    exact hh.trans (hs.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
  · have hn0 : 0 < N := by linarith
    have hh := (Real.log_le_log hp0 (hpm.trans hm)).trans
      (Real.log_le_log hn0 (le_of_not_ge hlarge))
    rw [Real.log_exp] at hh
    exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem primeLogMoment_le_uniform {N T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hm : (m : ℝ) ≤ N)
    (hr : resonatorCoeff N m ≠ 0) (k : ℕ) :
    primeLogMoment m (k + 1) ≤ (logPrimeEnvelope T) ^ k * Real.log (m : ℝ) := by
  have hh := Finset.sum_le_sum (s := m.primeFactors) (fun p hp =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_natCast_nonneg p) (log_prime_uniform hN hNT hm hr hp) k)
      (Real.log_natCast_nonneg p))
  simpa only [primeLogMoment, pow_succ, ← Finset.mul_sum,
    sum_log_primeFactors (squarefree_of_resonatorCoeff_ne_zero hr)] using hh

theorem mass_le_uniform {N T : ℝ} (hN : 1 ≤ N) (hNT : N ≤ T) (k : ℕ) :
    mass N (k + 1) ≤ (logPrimeEnvelope T) ^ k * Real.log T * resonatorGain N := by
  let C := (logPrimeEnvelope T) ^ k * Real.log T
  have hterm : ∀ d ∈ positiveIntegersUpTo N, ∀ m ∈ coprimeIndices N d,
      weight N m * primeLogMoment m (k + 1) ≤ weight N m * C := by
    intro d hd m hm
    by_cases hr : resonatorCoeff N m = 0
    · simp [weight, hr]
    have hmb := Numerator1PositiveSlice.inner_bounds (by linarith : 0 ≤ N) hd hm
    have hl := Real.log_le_log hmb.1 (hmb.2.trans hNT)
    exact mul_le_mul_of_nonneg_left
      ((primeLogMoment_le_uniform hN hNT hmb.2 hr k).trans
        (mul_le_mul_of_nonneg_left hl (pow_nonneg (logPrimeEnvelope_nonneg T) _)))
      (weight_nonneg N m)
  calc
    _ ≤ (positiveIntegersUpTo N).sum (fun d => (resonatorCoeff N d) ^ 2 *
        (coprimeIndices N d).sum (fun m => weight N m * C)) := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m hm => hterm d hd m hm))
        (sq_nonneg _)
    _ = _ := by
      unfold resonatorGain
      simp only [Finset.mul_sum, weight, coprimeIndices]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [C]
      ring

theorem slope_loss_uniform {N T : ℝ} (hN : 1 ≤ N) (hNT : N ≤ T) :
    |(deriv (value N T) 0).im| ≤
      (T / (2 * Real.pi)) * logPrimeEnvelope T * Real.log T * resonatorGain N := by
  have hT : 0 ≤ T := by linarith
  rw [abs_of_nonpos (im_deriv_value_nonpos hT N), im_deriv_value_zero, neg_mul, neg_neg]
  have hh := mul_le_mul_of_nonneg_left (mass_le_uniform hN hNT 1)
    (div_nonneg hT (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  simpa only [pow_one, mul_assoc] using hh

theorem second_bound_uniform {N T : ℝ} (hN : 1 ≤ N) (hNT : N ≤ T) (t : ℝ) :
    ‖second N T t‖ ≤
      (T / (2 * Real.pi)) * (logPrimeEnvelope T) ^ 2 * Real.log T * resonatorGain N := by
  have hT : 0 ≤ T := by linarith
  have hh := (norm_assemble_le kernelSecond N hT t 3 (fun m => norm_kernelSecond_le m t)).trans
    (mul_le_mul_of_nonneg_left (mass_le_uniform hN hNT 2) (div_nonneg hT (by positivity)))
  simpa only [second, mul_assoc] using hh

theorem logPrimeEnvelope_ratio_tendsto_zero :
    Tendsto (fun T : ℝ => logPrimeEnvelope T / Real.log T) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℝ => (Real.log (Real.log T)) ^ 2 / Real.log T)
      atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, Function.comp_apply] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)).comp Real.tendsto_log_atTop
  have hconst : Tendsto (fun T : ℝ => Real.exp 1 / Real.log T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.exp 1)
  simpa only [logPrimeEnvelope, add_div, add_zero] using hconst.add hpow

theorem eventually_logPrimeEnvelope_small {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ logPrimeEnvelope T ≤ eta * Real.log T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    logPrimeEnvelope_ratio_tendsto_zero.eventually (gt_mem_nhds heta)] with T hT hh
  exact ⟨hT, ((div_lt_iff₀ (Real.log_pos hT)).1 hh).le⟩

theorem eventually_combined_slope_pos {c epsilon : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 < epsilon) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T ^ (c - epsilon) →
      (epsilon ^ 2 / (256 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        (deriv (combined N T c) 0).im := by
  have heta : 0 < epsilon ^ 2 / 128 := div_pos (sq_pos_of_pos he) (by norm_num)
  filter_upwards [Numerator1PositiveMainTerm.eventually_slope_lower hc he,
    eventually_logPrimeEnvelope_small heta] with T hpos henv
  intro N hN hrange
  have hNT : N ≤ T := hrange.trans
    (Real.rpow_le_self_of_one_le henv.1.le (by linarith : c - epsilon ≤ 1))
  have hgain := resonatorGain_nonneg N
  have hcoef : (T / (2 * Real.pi)) * logPrimeEnvelope T * Real.log T ≤
      (epsilon ^ 2 / (256 * Real.pi)) * T * (Real.log T) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left henv.2
      (show 0 ≤ (T / (2 * Real.pi)) * Real.log T from
        mul_nonneg (div_nonneg (by linarith : 0 ≤ T) (by positivity))
          (Real.log_pos henv.1).le)
    calc
      _ = ((T / (2 * Real.pi)) * Real.log T) * logPrimeEnvelope T := by ring
      _ ≤ ((T / (2 * Real.pi)) * Real.log T) * (epsilon ^ 2 / 128 * Real.log T) := hh
      _ = _ := by ring
  have hloss := (abs_le.mp (slope_loss_uniform hN hNT)).1
  have hp := hpos N (by linarith : 0 ≤ N) hrange
  have hd := (Numerator1PositiveMainTerm.hasDerivAt_value N T c 0).add
    (Numerator1Correction.hasDerivAt_value N T 0)
  change HasDerivAt (combined N T c) _ 0 at hd
  rw [hd.deriv, Complex.add_im]
  rw [(Numerator1PositiveMainTerm.hasDerivAt_value N T c 0).deriv] at hp
  rw [(Numerator1Correction.hasDerivAt_value N T 0).deriv] at hloss
  have hh := mul_le_mul_of_nonneg_right hcoef hgain
  have hid : epsilon ^ 2 / (128 * Real.pi) = 2 * (epsilon ^ 2 / (256 * Real.pi)) := by ring
  rw [hid] at hp
  nlinarith

theorem uniform_combined_slope_pos {c epsilon : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 < epsilon) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c - epsilon) →
      (epsilon ^ 2 / (256 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        (deriv (combined N T c) 0).im := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_combined_slope_pos hc hc1 he)
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hrange
  exact hT1 T ((le_max_right _ _).trans hT) N hN hrange

end HardyNearZeros.Numerator1Absorption
end
end

/-! ## HardyNearZeros.Numerator1Coefficient -/
section


/-! Squarefree coefficient identities used in Proposition 1's gcd reindexing.
These refer to the actual resonator coefficient from Definitions.lean. -/
noncomputable section
namespace HardyNearZeros.Numerator1Coefficient

theorem mul_of_coprime (N : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    resonatorCoeff N (m * n) = resonatorCoeff N m * resonatorCoeff N n := by
  classical
  by_cases hm : m = 0
  · subst m
    simp
  by_cases hn : n = 0
  · subst n
    simp
  simp only [resonatorCoeff, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn),
    Nat.squarefree_mul hmn, Nat.primeFactors_mul hm hn,
    Finset.prod_union hmn.disjoint_primeFactors]
  split_ifs <;> simp_all

theorem product_common_factor (N : ℝ) (d m n : ℕ)
    (hm : Nat.Coprime d m) (hn : Nat.Coprime d n) :
    resonatorCoeff N (d * m) * resonatorCoeff N (d * n) =
      (resonatorCoeff N d) ^ 2 * resonatorCoeff N m * resonatorCoeff N n := by
  rw [mul_of_coprime N hm, mul_of_coprime N hn]
  ring

theorem product_common_factor_support (N : ℝ) (d m n : ℕ) :
    resonatorCoeff N (d * m) * resonatorCoeff N (d * n) =
      if Nat.Coprime d m ∧ Nat.Coprime d n then
        (resonatorCoeff N d) ^ 2 * resonatorCoeff N m * resonatorCoeff N n
      else 0 := by
  classical
  by_cases h : Nat.Coprime d m ∧ Nat.Coprime d n
  · rw [if_pos h, product_common_factor N d m n h.1 h.2]
  · rw [if_neg h]
    by_cases hm : resonatorCoeff N (d * m) = 0
    · rw [hm, zero_mul]
    by_cases hn : resonatorCoeff N (d * n) = 0
    · rw [hn, mul_zero]
    exact (h ⟨Nat.coprime_of_squarefree_mul
      (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hm),
      Nat.coprime_of_squarefree_mul
        (Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hn)⟩).elim

end HardyNearZeros.Numerator1Coefficient
end
end

/-! ## HardyNearZeros.Numerator1PositiveSecond -/
section


/-!
# Actual second derivatives of Proposition 1's positive finite candidate

The norm estimate is reduced to an explicit nonnegative finite mass. The n'=1
mass has the required logarithmic upper bound. The prime n' contribution and
the full uniform bound still require separate estimates from the manuscript.
-/
noncomputable section
namespace HardyNearZeros.Numerator1PositiveSecond
open Numerator1PositiveMainTerm
open Numerator1PositiveSlice (phase coprimeIndices)

def weightedSecond (X : ℝ) (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  (positiveIntegersUpTo X).sum (fun l =>
    ((a l * ArithmeticFunction.vonMangoldt (l * n) *
      (Real.log ((l * n : ℕ) : ℝ)) ^ 2 / (l : ℝ) : ℝ) : ℂ) * phase (l * n) t)

def weightedSecondMass (X : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (positiveIntegersUpTo X).sum (fun l =>
    a l * ArithmeticFunction.vonMangoldt (l * n) *
      (Real.log ((l * n : ℕ) : ℝ)) ^ 2 / (l : ℝ))

theorem hasDerivAt_weightedFirst (X : ℝ) (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (weightedFirst X n a) (weightedSecond X n a t) t := by
  unfold weightedFirst weightedSecond
  apply HasDerivAt.fun_sum
  intro l hl
  have hh := (Numerator1PositiveSlice.hasDerivAt_phase (l * n) t).const_mul
    (Complex.I * ((a l * ArithmeticFunction.vonMangoldt (l * n) *
      Real.log ((l * n : ℕ) : ℝ) / (l : ℝ) : ℝ) : ℂ))
  convert hh using 1 <;> push_cast <;> ring_nf <;> simp [Complex.I_sq]

theorem norm_weightedSecond_le {X : ℝ} (n : ℕ) {a : ℕ → ℝ}
    (ha : ∀ l ∈ positiveIntegersUpTo X, 0 ≤ a l) (t : ℝ) :
    ‖weightedSecond X n a t‖ ≤ weightedSecondMass X n a := by
  unfold weightedSecond weightedSecondMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
  have hp : 0 ≤ a l * ArithmeticFunction.vonMangoldt (l * n) *
      (Real.log ((l * n : ℕ) : ℝ)) ^ 2 / (l : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (ha l hl) ArithmeticFunction.vonMangoldt_nonneg)
      (sq_nonneg _)) (Nat.cast_nonneg l)
  have hw : ‖phase (l * n) t‖ = 1 := by
    simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      zero_sub, neg_zero, Real.exp_zero]
  simp only [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, le_refl]

def mainSecond (T c : ℝ) (m n : ℕ) (t : ℝ) : ℂ :=
  ((T / (2 * Real.pi) : ℝ) : ℂ) *
      weightedSecond (Numerator1PrimeInput.cutoff T c (m : ℝ)) n (fun _ => 1) t +
    weightedSecond (upperCutoff T c m) n (taper T c m) t

def mainSecondMass (T c : ℝ) (m n : ℕ) : ℝ :=
  (T / (2 * Real.pi)) *
      weightedSecondMass (Numerator1PrimeInput.cutoff T c (m : ℝ)) n (fun _ => 1) +
    weightedSecondMass (upperCutoff T c m) n (taper T c m)

theorem hasDerivAt_mainFirst (T c : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt (mainFirst T c m n) (mainSecond T c m n t) t :=
  ((hasDerivAt_weightedFirst _ _ _ _).const_mul _).add (hasDerivAt_weightedFirst _ _ _ _)

theorem norm_mainSecond_le {T c : ℝ} {m : ℕ} (hT : 0 ≤ T) (hc : 0 < c)
    (hm : 0 < (m : ℝ)) (n : ℕ) (t : ℝ) :
    ‖mainSecond T c m n t‖ ≤ mainSecondMass T c m n := by
  unfold mainSecond mainSecondMass
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hT (by positivity))]
    exact mul_le_mul_of_nonneg_left (norm_weightedSecond_le n (fun _ _ => by norm_num) t)
      (div_nonneg hT (by positivity))
  · exact norm_weightedSecond_le n (fun l hl => taper_nonneg hT hc hm hl) t

def second (N T c t : ℝ) : ℂ :=
  (positiveIntegersUpTo N).sum (fun d =>
    (((resonatorCoeff N d) ^ 2 : ℝ) : ℂ) *
      (coprimeIndices N d).sum (fun m => ((weight N m : ℝ) : ℂ) *
        (nIndices N d m).sum (fun n => ((weight N n : ℝ) : ℂ) * mainSecond T c m n t)))

def secondMass (N T c : ℝ) : ℝ :=
  (positiveIntegersUpTo N).sum (fun d =>
    (resonatorCoeff N d) ^ 2 *
      (coprimeIndices N d).sum (fun m => weight N m *
        (nIndices N d m).sum (fun n => weight N n * mainSecondMass T c m n)))

theorem hasDerivAt_first (N T c t : ℝ) :
    HasDerivAt (first N T c) (second N T c t) t := by
  unfold first second
  apply HasDerivAt.fun_sum
  intro d hd
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro m hm
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro n hn
  exact (hasDerivAt_mainFirst T c m n t).const_mul _

theorem iterated_deriv_value_eq (N T c t : ℝ) :
    deriv (deriv (value N T c)) t = second N T c t := by
  have he : deriv (value N T c) = first N T c := by
    funext u
    exact (hasDerivAt_value N T c u).deriv
  rw [he, (hasDerivAt_first N T c t).deriv]

theorem norm_second_le {N T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (t : ℝ) :
    ‖second N T c t‖ ≤ secondMass N T c := by
  unfold second secondMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg N m)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg N m)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg N n)]
  have hm0 : 0 < (m : ℝ) := by
    have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact_mod_cast (Nat.zero_lt_one.trans_le hh)
  exact mul_le_mul_of_nonneg_left (norm_mainSecond_le hT hc hm0 n t) (weight_nonneg N n)

theorem reciprocalMass_eq_Icc (n : ℕ) :
    MangoldtLogMoment.reciprocalMass n =
      (Finset.Icc 1 n).sum (fun l => ArithmeticFunction.vonMangoldt l / (l : ℝ)) := by
  induction n with
  | zero => simp [MangoldtLogMoment.reciprocalMass]
  | succ n ih =>
    unfold MangoldtLogMoment.reciprocalMass at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
    simp only [MangoldtLogMoment.coefficient, Nat.cast_add, Nat.cast_one]

theorem reciprocal_sum_upper {X : ℝ} (hX : 0 ≤ X) :
    (positiveIntegersUpTo X).sum (fun l => ArithmeticFunction.vonMangoldt l / (l : ℝ)) ≤
      7 * (1 + Real.log (X + 1)) := by
  rw [positiveIntegersUpTo, ← reciprocalMass_eq_Icc]
  have hh := MangoldtLogMoment.reciprocalMass_upper (Nat.floor X)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (Nat.floor X : ℝ) + 1)
    (add_le_add_right (Nat.floor_le hX) 1)
  exact hh.trans (by nlinarith)

theorem weightedSecondMass_one_upper {X : ℝ} (hX : 1 ≤ X) :
    weightedSecondMass X 1 (fun _ => 1) ≤
      7 * (Real.log X) ^ 2 * (1 + Real.log (X + 1)) := by
  have ht : weightedSecondMass X 1 (fun _ => 1) ≤
      (Real.log X) ^ 2 * (positiveIntegersUpTo X).sum
        (fun l => ArithmeticFunction.vonMangoldt l / (l : ℝ)) := by
    unfold weightedSecondMass
    simp only [Nat.mul_one, one_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl0 : (0 : ℝ) < l := by exact_mod_cast (Nat.zero_lt_one.trans_le hl1)
    have hlX : (l : ℝ) ≤ X :=
      (by exact_mod_cast (Finset.mem_Icc.mp hl).2 : (l : ℝ) ≤ (Nat.floor X : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log hl0 hlX
    have hsq : (Real.log (l : ℝ)) ^ 2 ≤ (Real.log X) ^ 2 := by
      nlinarith [Real.log_natCast_nonneg l, Real.log_nonneg hX]
    have hh := mul_le_mul_of_nonneg_right hsq
      (div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := l)) hl0.le)
    convert hh using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_left (reciprocal_sum_upper (by linarith : 0 ≤ X)) (sq_nonneg (Real.log X))
  exact ht.trans (by nlinarith)

end HardyNearZeros.Numerator1PositiveSecond
end
end

/-! ## HardyNearZeros.Numerator1PrimeEnvelope -/
section


/-!
# The weighted prime sum in Proposition 1's curvature estimate

Primes are bounded by an all-integer harmonic sum, as in the manuscript.
The height threshold is uniform over every 1 <= N <= T, including small N.
-/
noncomputable section
namespace HardyNearZeros.Numerator1PrimeEnvelope
open Filter
open scoped Topology
open Numerator1PositiveMainTerm (weight weight_nonneg)

theorem resonatorCoeff_prime (N : ℝ) {p : ℕ} (hp : p.Prime) :
    resonatorCoeff N p = primeCoeff N p := by
  simp [resonatorCoeff, hp.ne_zero, hp.squarefree, hp]

theorem prime_weight_log_le (N : ℝ) {p : ℕ} (hp : p.Prime) :
    weight N p * Real.log (p : ℝ) ≤ resonatorL N / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [weight, resonatorCoeff_prime N hp]
  unfold primeCoeff
  split_ifs with hs
  · have hsq := Real.sq_sqrt hp0.le
    have hroot := Real.sqrt_pos.mpr hp0
    have he : resonatorL N / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) /
        Real.sqrt (p : ℝ) * Real.log (p : ℝ) = resonatorL N / (p : ℝ) := by
      field_simp
      rw [hsq]
    exact he.le
  · simp only [zero_div, zero_mul]
    exact div_nonneg (Real.sqrt_nonneg _) hp0.le

theorem prime_support_of_weight_ne_zero {N : ℝ} {p : ℕ} (hp : p.Prime)
    (hw : weight N p ≠ 0) :
    (resonatorL N) ^ 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ primeCutoff N := by
  have hc : primeCoeff N p ≠ 0 := by
    intro he
    simp only [weight, resonatorCoeff_prime N hp, he, zero_div, ne_eq, not_true_eq_false] at hw
  by_contra hs
  simp [primeCoeff, hs] at hc

theorem reciprocal_subset_le (s : Finset ℕ) {U : ℝ} (hU : 1 ≤ U)
    (hs : s ⊆ Finset.Icc 1 (Nat.floor U)) :
    s.sum (fun n => 1 / (n : ℝ)) ≤ 1 + Real.log U := by
  calc
    _ ≤ (Finset.Icc 1 (Nat.floor U)).sum (fun n => 1 / (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity)
    _ = (harmonic (Nat.floor U) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [one_div]
    _ ≤ _ := harmonic_floor_le_one_add_log U hU

theorem prime_log_sum_le (N : ℝ) (s : Finset ℕ) {U : ℝ} (hU : 1 ≤ U)
    (hp : ∀ p ∈ s, p.Prime)
    (hbound : ∀ p ∈ s, weight N p ≠ 0 → (p : ℝ) ≤ U) :
    s.sum (fun p => weight N p * Real.log (p : ℝ)) ≤ resonatorL N * (1 + Real.log U) := by
  let s' := s.filter (fun p => weight N p ≠ 0)
  have heq : s.sum (fun p => weight N p * Real.log (p : ℝ)) =
      s'.sum (fun p => weight N p * Real.log (p : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hps
    by_cases hw : weight N p = 0 <;> simp [hw]
  have hsub : s' ⊆ Finset.Icc 1 (Nat.floor U) := by
    intro p hps
    obtain ⟨hps, hw⟩ := Finset.mem_filter.mp hps
    exact Finset.mem_Icc.mpr ⟨(hp p hps).one_lt.le,
      Nat.le_floor (hbound p hps hw)⟩
  rw [heq]
  calc
    _ ≤ s'.sum (fun p => resonatorL N * (1 / (p : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hps
      rw [← div_eq_mul_one_div]
      exact prime_weight_log_le N (hp p (Finset.mem_filter.mp hps).1)
    _ = resonatorL N * s'.sum (fun p => 1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_subset_le s' hU hsub) (Real.sqrt_nonneg _)

theorem resonatorL_le_log {N : ℝ} (hN : 1 ≤ N) : resonatorL N ≤ Real.log N := by
  have hu := Real.log_nonneg hN
  by_cases hz : Real.log N = 0
  · simp [resonatorL, hz]
  have hu0 : 0 < Real.log N := lt_of_le_of_ne hu (Ne.symm hz)
  by_cases hv : 0 ≤ Real.log (Real.log N)
  · have hs : (resonatorL N) ^ 2 = Real.log N * Real.log (Real.log N) :=
      Real.sq_sqrt (mul_nonneg hu hv)
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu0) hu
    have hL : 0 ≤ resonatorL N := Real.sqrt_nonneg _
    nlinarith
  · have hs := mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge hv)
    rw [resonatorL, Real.sqrt_eq_zero_of_nonpos hs]
    exact hu

theorem resonatorL_mono_large {N T : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) (hNT : N ≤ T) :
    resonatorL N ≤ resonatorL T := by
  have hu : Real.exp 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN
  have hu0 : 0 < Real.log N := (Real.exp_pos _).trans_le hu
  have hv : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hl := Real.log_le_log hN0 hNT
  have hll := Real.log_le_log hu0 hl
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hl hll hv (hu0.le.trans hl)

def largeEnvelope (T : ℝ) : ℝ := resonatorL T * (1 + (Real.log (Real.log T)) ^ 2)
def uniformEnvelope (T : ℝ) : ℝ := Real.exp 1 * (1 + Real.exp 1) + largeEnvelope T

theorem largeEnvelope_nonneg (T : ℝ) : 0 ≤ largeEnvelope T :=
  mul_nonneg (Real.sqrt_nonneg _) (by positivity)

theorem prime_log_sum_le_uniformEnvelope {N T : ℝ} (hN : 1 ≤ N) (hNT : N ≤ T)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hs : ∀ p ∈ s, (p : ℝ) ≤ N) :
    s.sum (fun p => weight N p * Real.log (p : ℝ)) ≤ uniformEnvelope T := by
  by_cases hlarge : Real.exp (Real.exp 1) ≤ N
  · have hmain := prime_log_sum_le N s (Real.one_le_exp (sq_nonneg _)) hp
      (fun p hps hw => (prime_support_of_weight_ne_zero (hp p hps) hw).2)
    have hu : 0 < Real.log N := by
      have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlarge
      rw [Real.log_exp] at hh
      exact (Real.exp_pos _).trans_le hh
    have hll := Real.log_le_log hu (Real.log_le_log (by linarith : 0 < N) hNT)
    have hv : 0 ≤ Real.log (Real.log N) := by
      have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) hlarge
      rw [Real.log_exp] at hh
      exact Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hcap := Numerator1Absorption.primeLogCap_le_loglog_sq hlarge
    have hsq : (Real.log (Real.log N)) ^ 2 ≤ (Real.log (Real.log T)) ^ 2 := by nlinarith
    have hh : resonatorL N * (1 + Real.log (primeCutoff N)) ≤ largeEnvelope T := by
      rw [primeCutoff, Real.log_exp]
      apply mul_le_mul (resonatorL_mono_large hlarge hNT)
        (add_le_add_left (hcap.trans hsq) 1)
        (by unfold Numerator1Correction.primeLogCap; positivity) (Real.sqrt_nonneg _)
    exact (hmain.trans hh).trans (le_add_of_nonneg_left (by positivity))
  · have hbound := prime_log_sum_le N s
      (Real.one_le_exp (Real.exp_pos 1).le) hp
      (fun p hps _ => (hs p hps).trans (le_of_not_ge hlarge))
    rw [Real.log_exp] at hbound
    have hlog : Real.log N ≤ Real.exp 1 := by
      simpa only [Real.log_exp] using Real.log_le_log (by linarith : 0 < N) (le_of_not_ge hlarge)
    have hh := mul_le_mul_of_nonneg_right ((resonatorL_le_log hN).trans hlog)
      (show 0 ≤ 1 + Real.exp 1 by positivity)
    exact (hbound.trans hh).trans (le_add_of_nonneg_right (largeEnvelope_nonneg T))

def squareRatio (u : ℝ) : ℝ :=
  Real.log u / u + 2 * (Real.log u) ^ 3 / u + (Real.log u) ^ 5 / u

theorem squareRatio_tendsto_zero : Tendsto squareRatio atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have h3 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 (by norm_num)
  have h5 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 (by norm_num)
  have hh : Tendsto (fun u : ℝ => Real.log u / u + 2 * (Real.log u ^ 3 / u) + Real.log u ^ 5 / u)
      atTop (𝓝 0) := by simpa using (h1.add (h3.const_mul 2)).add h5
  convert hh using 1
  funext u
  unfold squareRatio
  ring

theorem eventually_uniformEnvelope_le_log :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ uniformEnvelope T ≤ Real.log T := by
  have hs := (squareRatio_tendsto_zero.comp Real.tendsto_log_atTop).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hb : ∀ᶠ T : ℝ in atTop, 2 * (Real.exp 1 * (1 + Real.exp 1)) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hv : ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hs, hb, hv, eventually_gt_atTop (1 : ℝ)] with T hs hb hv hT
  simp only [Function.comp_apply] at hs
  have hu : 0 < Real.log T := Real.log_pos hT
  have hsq : (resonatorL T) ^ 2 = Real.log T * Real.log (Real.log T) :=
    Real.sq_sqrt (mul_nonneg hu.le (by linarith))
  have hid : (largeEnvelope T) ^ 2 = squareRatio (Real.log T) * (Real.log T) ^ 2 := by
    unfold largeEnvelope squareRatio
    rw [mul_pow, hsq]
    field_simp
    <;> ring
  have hh := mul_le_mul_of_nonneg_right hs.le (sq_nonneg (Real.log T))
  have hlarge : largeEnvelope T ≤ Real.log T / 2 := by
    have hn := largeEnvelope_nonneg T
    rw [← hid] at hh
    nlinarith
  exact ⟨hT, by unfold uniformEnvelope; linarith⟩

theorem eventually_prime_log_sum_le :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T → ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime) → (∀ p ∈ s, (p : ℝ) ≤ N) →
      s.sum (fun p => weight N p * Real.log (p : ℝ)) ≤ Real.log T := by
  filter_upwards [eventually_uniformEnvelope_le_log] with T hT
  intro N hN hNT s hp hs
  exact (prime_log_sum_le_uniformEnvelope hN hNT s hp hs).trans hT.2

end HardyNearZeros.Numerator1PrimeEnvelope
end
end

/-! ## HardyNearZeros.Numerator1HarmonicAssembly -/
section




/-! The manuscript's unit/prime split for the positive curvature mass. -/
noncomputable section
namespace HardyNearZeros.Numerator1HarmonicAssembly
open Filter
open Numerator1PositiveMainTerm (weight weight_nonneg)

def harmonicMass (X : ℝ) (n : ℕ) : ℝ :=
  (positiveIntegersUpTo X).sum (fun l => ArithmeticFunction.vonMangoldt (l * n) / (l : ℝ))

theorem harmonicMass_nonneg (X : ℝ) (n : ℕ) : 0 ≤ harmonicMass X n :=
  Finset.sum_nonneg (fun l _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg l))

theorem harmonicMass_one_le {X : ℝ} (hX : 0 ≤ X) :
    harmonicMass X 1 ≤ 7 * (1 + Real.log (X + 1)) := by
  simpa only [harmonicMass, Nat.mul_one] using Numerator1PositiveSecond.reciprocal_sum_upper hX

theorem weighted_harmonic_sum_le {X : ℝ} (hX : 0 ≤ X) (N : ℝ) (s : Finset ℕ) :
    s.sum (fun n => weight N n * harmonicMass X n) ≤
      7 * (1 + Real.log (X + 1)) +
        2 * (s.filter Nat.Prime).sum (fun p => weight N p * Real.log (p : ℝ)) := by
  let A := 7 * (1 + Real.log (X + 1))
  have hA : 0 ≤ A := by
    have hh := Real.log_nonneg (show 1 ≤ X + 1 by linarith)
    dsimp [A]
    positivity
  have ht : ∀ n ∈ s, weight N n * harmonicMass X n ≤
      (if n = 1 then A else 0) + 2 * (if n.Prime then weight N n * Real.log (n : ℝ) else 0) := by
    intro n hn
    by_cases h1 : n = 1
    · subst n
      simpa only [Numerator1PositiveMainTerm.weight_one, one_mul, if_pos rfl,
        Nat.not_prime_one, if_false, mul_zero, add_zero] using harmonicMass_one_le hX
    by_cases hr : resonatorCoeff N n = 0
    · simp only [weight, hr, zero_div, zero_mul, if_neg h1]
      split_ifs <;> simp
    have hsf := Numerator1Correction.squarefree_of_resonatorCoeff_ne_zero hr
    by_cases hp : n.Prime
    · have hh := HardySupport.MangoldtPrimeMultiples.prime_multiples_sum_le hp (positiveIntegersUpTo X)
      have hw := mul_le_mul_of_nonneg_left hh (weight_nonneg N n)
      simpa only [harmonicMass, if_neg h1, if_pos hp, zero_add, mul_assoc, mul_left_comm] using hw
    · have hz : harmonicMass X n = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        have hh : ArithmeticFunction.vonMangoldt (l * n) = 0 := by
          by_contra hne
          exact (HardySupport.MangoldtPrimeMultiples.one_or_prime_of_squarefree hsf hne).elim h1 hp
        rw [hh, zero_div]
      simp only [hz, mul_zero, if_neg h1, if_neg hp, zero_add, mul_zero, le_refl]
  have hunit : s.sum (fun n => if n = 1 then A else 0) ≤ A := by
    by_cases h1 : 1 ∈ s
    · simp [h1]
    · simp [h1, hA]
  have hh := Finset.sum_le_sum ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hh
  have hunit' : (s.filter (fun n => n = 1)).sum (fun _ => A) ≤ A := by
    simpa only [Finset.sum_filter] using hunit
  exact hh.trans (add_le_add_right hunit' _)

theorem eventually_harmonic_sum_le :
    ∀ᶠ T : ℝ in atTop, ∀ N X : ℝ, 1 ≤ N → N ≤ T → 0 ≤ X → X ≤ T → ∀ s : Finset ℕ,
      (∀ n ∈ s, (n : ℝ) ≤ N) →
      s.sum (fun n => weight N n * harmonicMass X n) ≤ 23 * Real.log T := by
  filter_upwards [Numerator1PrimeEnvelope.eventually_prime_log_sum_le,
    eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with T hp hT hlT
  intro N X hN hNT hX hXT s hs
  have hprime := hp N hN hNT (s.filter Nat.Prime)
    (fun p hps => (Finset.mem_filter.mp hps).2)
    (fun p hps => hs p (Finset.mem_filter.mp hps).1)
  have hlog : Real.log (X + 1) ≤ 2 * Real.log T := by
    have hh := Real.log_le_log (show 0 < X + 1 by linarith) (show X + 1 ≤ T ^ 2 by nlinarith)
    simpa only [Real.log_pow] using hh
  have hh := weighted_harmonic_sum_le hX N s
  nlinarith

end HardyNearZeros.Numerator1HarmonicAssembly
end
end

/-! ## HardyNearZeros.Numerator1Curvature -/
section


/-!
# Uniform curvature of the finite candidate in Proposition 1

This follows the manuscript's unit/prime split and bounds both the bulk and
taper. It concerns the explicit finite candidate, not the actual zero sum.
-/
noncomputable section
namespace HardyNearZeros.Numerator1Curvature
open Filter
open Numerator1PositiveMainTerm (weight weight_nonneg nIndices upperCutoff taper)
open Numerator1PositiveSecond
open Numerator1HarmonicAssembly
open Numerator1PositiveSlice (coprimeIndices)

theorem weightedSecondMass_le {T X A : ℝ} {n : ℕ} {a : ℕ → ℝ}
    (hT : 1 ≤ T) (hX : 0 ≤ X) (hXT : X ≤ T) (hn : 0 < n) (hnT : (n : ℝ) ≤ T)
    (hA : 0 ≤ A) (ha : ∀ l ∈ positiveIntegersUpTo X, 0 ≤ a l ∧ a l ≤ A) :
    weightedSecondMass X n a ≤ A * (4 * (Real.log T) ^ 2) * harmonicMass X n := by
  unfold weightedSecondMass harmonicMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have hl0 : 0 < l := Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hl).1
  have hlT : (l : ℝ) ≤ T :=
    (show (l : ℝ) ≤ (Nat.floor X : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hl).2).trans
      ((Nat.floor_le hX).trans hXT)
  have hprod : ((l * n : ℕ) : ℝ) ≤ T ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hlT hnT (Nat.cast_nonneg n) (by linarith : 0 ≤ T)]
  have hlog : Real.log ((l * n : ℕ) : ℝ) ≤ 2 * Real.log T := by
    simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast Nat.mul_pos hl0 hn) hprod
  have hs : (Real.log ((l * n : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
    nlinarith [Real.log_natCast_nonneg (l * n), Real.log_nonneg hT]
  have hh := mul_le_mul (ha l hl).2 hs (sq_nonneg _) hA
  have hh' := mul_le_mul_of_nonneg_right hh
    (div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := l * n)) (Nat.cast_nonneg l))
  convert hh' using 1 <;> ring

theorem cutoffs_le {T c : ℝ} {m : ℕ} (hT : 2 * Real.pi ≤ T) (hc1 : c ≤ 1)
    (hm : 1 ≤ (m : ℝ)) :
    (0 ≤ Numerator1PrimeInput.cutoff T c (m : ℝ) ∧
      Numerator1PrimeInput.cutoff T c (m : ℝ) ≤ T) ∧
    (0 ≤ upperCutoff T c m ∧ upperCutoff T c m ≤ T) := by
  have hT0 : 0 ≤ T := by linarith [Real.pi_pos]
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hlo : 1 ≤ T / (2 * Real.pi) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hhi : 1 ≤ T / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_pos])
  have hlow := Real.rpow_le_self_of_one_le hlo hc1
  have hhigh := Real.rpow_le_self_of_one_le hhi hc1
  have hb : T / (2 * Real.pi) ≤ T :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hb' : T / Real.pi ≤ T := (div_le_iff₀ Real.pi_pos).2 (by nlinarith)
  have hm0 : 0 < (m : ℝ) := by linarith
  constructor
  · refine ⟨div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ T / (2 * Real.pi)) _) hm0.le, ?_⟩
    exact (div_le_self (Real.rpow_nonneg (by linarith : 0 ≤ T / (2 * Real.pi)) _) hm).trans
      (hlow.trans hb)
  · refine ⟨div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ T / Real.pi) _) hm0.le, ?_⟩
    exact (div_le_self (Real.rpow_nonneg (by linarith : 0 ≤ T / Real.pi) _) hm).trans
      (hhigh.trans hb')

theorem taper_le {T c : ℝ} (hT : 0 ≤ T) (m l : ℕ) : taper T c m l ≤ T := by
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hh : T / Real.pi ≤ T := (div_le_iff₀ Real.pi_pos).2 (by nlinarith)
  unfold taper
  split_ifs
  · exact (sub_le_self _ (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m)) _)).trans hh
  · exact hT

theorem mainSecondMass_le {T c : ℝ} {m n : ℕ} (hT : 2 * Real.pi ≤ T)
    (hc : 0 < c) (hc1 : c ≤ 1) (hm : 1 ≤ (m : ℝ)) (hn : 0 < n) (hnT : (n : ℝ) ≤ T) :
    mainSecondMass T c m n ≤ T * (4 * (Real.log T) ^ 2) *
      (harmonicMass (Numerator1PrimeInput.cutoff T c (m : ℝ)) n +
        harmonicMass (upperCutoff T c m) n) := by
  have hT0 : 0 ≤ T := by linarith [Real.pi_pos]
  have hT1 : 1 ≤ T := by linarith [Real.one_le_pi_div_two]
  have hh := cutoffs_le hT hc1 hm
  have hlo := weightedSecondMass_le hT1 hh.1.1 hh.1.2 hn hnT (by norm_num : (0 : ℝ) ≤ 1)
    (fun l _ => (show 0 ≤ (1 : ℝ) ∧ 1 ≤ 1 from ⟨by norm_num, le_rfl⟩))
  have hhi := weightedSecondMass_le hT1 hh.2.1 hh.2.2 hn hnT hT0
    (fun l hl => ⟨Numerator1PositiveMainTerm.taper_nonneg hT0 hc (by linarith) hl, taper_le hT0 m l⟩)
  have hb : T / (2 * Real.pi) ≤ T :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith [Real.one_le_pi_div_two])
  have hb0 : 0 ≤ T / (2 * Real.pi) := div_nonneg hT0 (by positivity)
  have hh' := add_le_add (mul_le_mul_of_nonneg_left hlo hb0) hhi
  have hfac := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (show 0 ≤ 4 * (Real.log T) ^ 2 by positivity)
      (harmonicMass_nonneg (Numerator1PrimeInput.cutoff T c (m : ℝ)) n))
  unfold mainSecondMass
  nlinarith

theorem eventually_inner_mass_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T → ∀ (m : ℕ) (s : Finset ℕ),
      1 ≤ (m : ℝ) → (∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ N) →
      s.sum (fun n => weight N n * mainSecondMass T c m n) ≤
        184 * T * (Real.log T) ^ 3 := by
  filter_upwards [eventually_harmonic_sum_le, eventually_ge_atTop (2 * Real.pi)] with T hH hT
  intro N hN hNT m s hm hs
  have hcuts := cutoffs_le hT hc1 hm
  have hlo := hH N (Numerator1PrimeInput.cutoff T c (m : ℝ)) hN hNT hcuts.1.1 hcuts.1.2 s
    (fun n hn => (hs n hn).2)
  have hhi := hH N (upperCutoff T c m) hN hNT hcuts.2.1 hcuts.2.2 s
    (fun n hn => (hs n hn).2)
  have hT0 : 0 ≤ T := by linarith [Real.pi_pos]
  calc
    _ ≤ s.sum (fun n => weight N n * (T * (4 * (Real.log T) ^ 2) *
        (harmonicMass (Numerator1PrimeInput.cutoff T c (m : ℝ)) n +
          harmonicMass (upperCutoff T c m) n))) := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left
        (mainSecondMass_le hT hc hc1 hm (hs n hn).1 ((hs n hn).2.trans hNT)) (weight_nonneg N n)
    _ = T * (4 * (Real.log T) ^ 2) *
        (s.sum (fun n => weight N n * harmonicMass (Numerator1PrimeInput.cutoff T c (m : ℝ)) n) +
          s.sum (fun n => weight N n * harmonicMass (upperCutoff T c m) n)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ ≤ T * (4 * (Real.log T) ^ 2) * (23 * Real.log T + 23 * Real.log T) :=
      mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)
    _ = _ := by ring

theorem eventually_secondMass_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T →
      secondMass N T c ≤ 184 * T * (Real.log T) ^ 3 * resonatorGain N := by
  filter_upwards [eventually_inner_mass_le hc hc1] with T hinner
  intro N hN hNT
  let C := 184 * T * (Real.log T) ^ 3
  calc
    _ ≤ (positiveIntegersUpTo N).sum (fun d => (resonatorCoeff N d) ^ 2 *
        (coprimeIndices N d).sum (fun m => weight N m * C)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg N m)
      apply hinner N hN hNT m (nIndices N d m)
      · exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      · intro n hn
        have hb := Numerator1PositiveSlice.inner_bounds (by linarith : 0 ≤ N) hd
          (Finset.mem_filter.mp hn).1
        exact ⟨by exact_mod_cast hb.1, hb.2⟩
    _ = _ := by
      unfold resonatorGain
      simp only [Finset.mul_sum, weight, coprimeIndices]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [C]
      ring

theorem eventually_positive_curvature_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T → ∀ t : ℝ,
      ‖deriv (deriv (Numerator1PositiveMainTerm.value N T c)) t‖ ≤
        184 * T * (Real.log T) ^ 3 * resonatorGain N := by
  filter_upwards [eventually_secondMass_le hc hc1, eventually_ge_atTop (0 : ℝ)] with T hmass hT
  intro N hN hNT t
  rw [iterated_deriv_value_eq]
  exact (norm_second_le hT hc t).trans (hmass N hN hNT)

theorem iterated_deriv_combined_eq (N T c t : ℝ) :
    deriv (deriv (Numerator1Correction.combined N T c)) t =
      second N T c t + Numerator1Correction.second N T t := by
  have he : deriv (Numerator1Correction.combined N T c) =
      fun u => Numerator1PositiveMainTerm.first N T c u + Numerator1Correction.first N T u := by
    funext u
    exact ((Numerator1PositiveMainTerm.hasDerivAt_value N T c u).add
      (Numerator1Correction.hasDerivAt_value N T u)).deriv
  rw [he]
  exact ((hasDerivAt_first N T c t).add (Numerator1Correction.hasDerivAt_first N T t)).deriv

theorem eventually_combined_curvature_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ T → ∀ t : ℝ,
      ‖deriv (deriv (Numerator1Correction.combined N T c)) t‖ ≤
        185 * T * (Real.log T) ^ 3 * resonatorGain N := by
  filter_upwards [eventually_secondMass_le hc hc1,
    Numerator1Absorption.eventually_logPrimeEnvelope_small (by norm_num : (0 : ℝ) < 1)]
    with T hmass henv
  intro N hN hNT t
  have hT0 : 0 ≤ T := by linarith [henv.1]
  have hlog : 0 ≤ Real.log T := (Real.log_pos henv.1).le
  have henv' : Numerator1Absorption.logPrimeEnvelope T ≤ Real.log T := by
    simpa only [one_mul] using henv.2
  have hsq := pow_le_pow_left₀ (Numerator1Absorption.logPrimeEnvelope_nonneg T) henv' 2
  have hb : T / (2 * Real.pi) ≤ T :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith [Real.one_le_pi_div_two])
  have hcoef := mul_le_mul hb hsq (sq_nonneg _) hT0
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hlog (resonatorGain_nonneg N))
  have hcorr : ‖Numerator1Correction.second N T t‖ ≤ T * (Real.log T) ^ 3 * resonatorGain N := by
    refine (Numerator1Absorption.second_bound_uniform hN hNT t).trans ?_
    convert hcoef' using 1 <;> ring
  have hpos := (norm_second_le hT0 hc t).trans (hmass N hN hNT)
  rw [iterated_deriv_combined_eq]
  exact (norm_add_le _ _).trans ((add_le_add hpos hcorr).trans (by ring_nf; rfl))

theorem uniform_combined_curvature_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T → ∀ t : ℝ,
      ‖deriv (deriv (Numerator1Correction.combined N T c)) t‖ ≤
        185 * T * (Real.log T) ^ 3 * resonatorGain N := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (eventually_combined_curvature_bound hc hc1)
  refine ⟨max 2 T1, le_max_left _ _, ?_⟩
  intro T N hT hN hNT t
  exact hT1 T ((le_max_right _ _).trans hT) N hN hNT t

theorem uniform_combined_derivative_bounds {c epsilon : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 < epsilon) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T N : ℝ, T0 ≤ T → 1 ≤ N → N ≤ T ^ (c - epsilon) →
      (epsilon ^ 2 / (256 * Real.pi)) * T * (Real.log T) ^ 2 * resonatorGain N ≤
        (deriv (Numerator1Correction.combined N T c) 0).im ∧
      ∀ t : ℝ, ‖deriv (deriv (Numerator1Correction.combined N T c)) t‖ ≤
        185 * T * (Real.log T) ^ 3 * resonatorGain N := by
  obtain ⟨Ta, hTa, hslope⟩ := Numerator1Absorption.uniform_combined_slope_pos hc hc1 he
  obtain ⟨Tb, hTb, hcurv⟩ := uniform_combined_curvature_bound hc hc1
  refine ⟨max Ta Tb, hTa.trans (le_max_left _ _), ?_⟩
  intro T N hT hN hrange
  have hTaT := (le_max_left Ta Tb).trans hT
  have hTbT := (le_max_right Ta Tb).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hNT : N ≤ T := hrange.trans (Real.rpow_le_self_of_one_le hT1 (by linarith))
  exact ⟨hslope T N hTaT hN hrange, hcurv T N hTbT hN hNT⟩

end HardyNearZeros.Numerator1Curvature
end
end
