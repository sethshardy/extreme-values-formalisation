import HardySupport.LogDerivativePole
import HardyNearZeros.MertensInterval
import Mathlib.NumberTheory.LSeries.Dirichlet
import HardyNearZeros.PntZetaContinuation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import HardySupport.MultiplicityEnumeration
import HardySupport.RectangleResidues
import HardySupport.WeightedLogDerivativeRegularPart

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ZetaLocalMultiplicity -/
section


/-!
# Actual zeta multiplicities in the local residue calculation

No RH, zero-counting estimate or Landau--Gonek formula is assumed.
The identity theorem excludes infinite order, and the residue coefficient
is Mathlib's actual analytic order, not a chosen multiplicity.
-/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.ZetaLocalMultiplicity

theorem analyticOn_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd ?_ isOpen_compl_singleton
  intro z hz
  exact (differentiableAt_riemannZeta
    (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)).differentiableWithinAt

theorem order_ne_top {z : ℂ} (hz : z ≠ 1) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  intro htop
  have ha : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    analyticOn_compl_one
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
    (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
    (analyticOrderAt_eq_top.mp htop)
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (2 : ℂ).re)
    (show riemannZeta (2 : ℂ) = 0 from hzero (by norm_num))

theorem logDerivative_residue {z : ℂ} (hz : z ≠ 1) :
    Tendsto (fun w => (w - z) * (deriv riemannZeta w / riemannZeta w)) (𝓝[≠] z)
      (𝓝 ((analyticOrderAt riemannZeta z).toNat : ℂ)) := by
  have ha : AnalyticAt ℂ riemannZeta z :=
    analyticOn_compl_one z
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
  exact HardySupport.LogDerivativePole.limit_of_finite_order ha (order_ne_top hz)

theorem multiplicity_pos {z : ℂ} (hz : z ≠ 1) (hzero : riemannZeta z = 0) :
    0 < (analyticOrderAt riemannZeta z).toNat := by
  have ha : AnalyticAt ℂ riemannZeta z :=
    analyticOn_compl_one z
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
  apply Nat.pos_of_ne_zero
  intro hh
  rcases ENat.toNat_eq_zero.mp hh with h0 | htop
  · exact (analyticOrderAt_ne_zero.mpr ⟨ha, hzero⟩) h0
  · exact order_ne_top hz htop

end HardyNearZeros.ZetaLocalMultiplicity
end
end

/-! ## HardyNearZeros.ZetaLogDerivativeBound -/
section



/-!
# Actual logarithmic derivative of zeta on the right of the pole

Revision 8 draft, repaired for the Lean/Mathlib 4.24.0 pin. This file connects the positive Mangoldt
majorant to Mathlib's actual `riemannZeta` and its complex derivative. The
Dirichlet-series identity and zero-free half-plane are existing Mathlib
results, not new assumptions. No RH or GRH premise occurs here.
See scripts/verify_landau_numerator.py for compilation and axiom inspection.
-/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace HardyNearZeros

/-- The actual complex Dirichlet term, indexed by positive integers. -/
def mangoldtComplexTerm (s : Complex) (n : Nat) : Complex :=
  LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : Complex)) s (n + 1)

theorem norm_mangoldtComplexTerm (s : Complex) (n : Nat) :
    ‖mangoldtComplexTerm s n‖ = mangoldtDirichletWeight s.re n := by
  unfold mangoldtComplexTerm
  rw [LSeries.norm_term_eq]
  simp [mangoldtDirichletWeight, positiveDirichletWeight,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, div_eq_mul_inv]

/-- Absolute convergence is included and does not follow from a convention
that assigns a value to a nonsummable tsum. -/
theorem mangoldtComplexTerm_summable {s : Complex} (hs : 1 < s.re) :
    Summable (mangoldtComplexTerm s) := by
  apply (mangoldt_mass_comparison hs).1.of_norm_bounded
  intro n
  exact (norm_mangoldtComplexTerm s n).le

/-- The n+1 sum equals Mathlib's L-series, whose n=0 term is zero. -/
theorem tsum_mangoldtComplexTerm_eq_LSeries {s : Complex} (hs : 1 < s.re) :
    (∑' n, mangoldtComplexTerm s n) =
      LSeries (fun k => (ArithmeticFunction.vonMangoldt k : Complex)) s := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).tsum_eq_zero_add
  simpa [mangoldtComplexTerm, LSeries] using h.symm

/-- Identity with the actual zeta function, rather than a model function. -/
theorem tsum_mangoldtComplexTerm_eq_neg_logDerivative
    {s : Complex} (hs : 1 < s.re) :
    (∑' n, mangoldtComplexTerm s n) =
      -deriv riemannZeta s / riemannZeta s := by
  rw [tsum_mangoldtComplexTerm_eq_LSeries hs]
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- The positive Dirichlet mass controls zeta'/zeta on every vertical line
strictly to the right of 1. -/
theorem norm_zetaLogDerivative_le_mass {s : Complex} (hs : 1 < s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ <=
      mangoldtDirichletMass s.re := by
  have h := tsum_of_norm_bounded (mangoldt_mass_comparison hs).1.hasSum
    (fun n => (norm_mangoldtComplexTerm s n).le)
  rw [tsum_mangoldtComplexTerm_eq_neg_logDerivative hs] at h
  simpa only [neg_div, norm_neg] using h

/-- Uniformly in the entire imaginary coordinate, not only bounded shifts.
The same statement records nonvanishing, so the quotient is not accidentally
bounded by totalized division at a zero. -/
theorem eventually_zetaLogDerivative_vertical_le_log :
    ∀ᶠ T : Real in atTop, ∀ y : Real,
      riemannZeta ((1 + 1 / Real.log T : Real) + Complex.I * (y : Complex)) ≠ 0 ∧
      ‖deriv riemannZeta
        ((1 + 1 / Real.log T : Real) + Complex.I * (y : Complex)) /
        riemannZeta ((1 + 1 / Real.log T : Real) + Complex.I * (y : Complex))‖ <=
        (2 * mangoldtChebyshevConstant) * Real.log T := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log,
    eventually_gt_atTop (2 : Real)] with T hm hT
  intro y
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hs : 1 <
      (((1 + 1 / Real.log T : Real) : Complex) + Complex.I * (y : Complex)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    linarith [one_div_pos.mpr hlog]
  refine ⟨riemannZeta_ne_zero_of_one_lt_re hs, ?_⟩
  have hb := norm_zetaLogDerivative_le_mass hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
    sub_self, add_zero] at hb
  exact hb.trans hm.2

end HardyNearZeros
end
end

/-! ## HardyNearZeros.ZetaPositiveGrowth -/
section


/-! Explicit polynomial growth for the actual zeta function in Re(s)>0.

The summation formula is the checked PNT+ continuation formula at N=1.
The disk estimate keeps a positive distance from Re(s)=0 and from the pole.
-/
noncomputable section

namespace HardyNearZeros.ZetaPositiveGrowth
open Set MeasureTheory

def remainder (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))

theorem formula_at_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (1 / 2 : ℂ) + 1 / (s - 1) + s * remainder s := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  rw [← PntZetaSummation.Zeta0EqZeta (N := 1) (by norm_num) hs hs1,
    PntZetaSummation.riemannZeta0_apply]
  have hneg : (-1 : ℂ) / (1 - s) = 1 / (s - 1) := by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, neg_div_neg_eq]
  norm_num [Finset.sum_range_succ, Complex.zero_cpow hs0, remainder] at *
  rw [hneg]
  ring

theorem remainder_bound {s : ℂ} (hs : 0 < s.re) : ‖remainder s‖ ≤ 1 / s.re := by
  have hh := PntZetaSummation.ZetaBnd_aux1b 1 (by norm_num)
    (σ := s.re) (t := s.im) hs
  simpa only [Nat.cast_one, Real.one_rpow, Complex.re_add_im,
    PntZetaSummation.div_cpow_eq_cpow_neg, remainder] using hh

theorem norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  rw [formula_at_one hs hs1]
  have hsum := (norm_add_le ((1 / 2 : ℂ) + 1 / (s - 1)) (s * remainder s)).trans
    (add_le_add_right (norm_add_le (1 / 2 : ℂ) (1 / (s - 1))) _)
  have hrem := mul_le_mul_of_nonneg_left (remainder_bound hs) (norm_nonneg s)
  norm_num only [norm_div, norm_one, Complex.norm_ofNat, norm_mul] at hsum
  exact hsum.trans (by convert add_le_add_left hrem (1 / 2 + 1 / ‖s - 1‖) using 1 <;> ring)

theorem norm_zeta_le_strip {s : ℂ} (hs : (1 / 4 : ℝ) ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 / 2 + 4 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at ht
  have hnorm : 1 ≤ ‖s - 1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hinv : 1 / ‖s - 1‖ ≤ 1 := (div_le_one (by linarith : 0 < ‖s - 1‖)).2 hnorm
  have hreal : 1 / s.re ≤ 4 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hs
    norm_num at hh
    simpa only [one_div] using hh
  have hh := mul_le_mul_of_nonneg_left hreal (norm_nonneg s)
  have hh' : ‖s‖ / s.re ≤ 4 * ‖s‖ := by convert hh using 1 <;> ring
  have hz := norm_zeta_le hs0 hs1
  linarith

/-- A disk containing the right half of a unit zero window has polynomial growth. -/
theorem norm_zeta_le_disk {T : ℝ} (hT : 4 ≤ |T|) {s : ℂ}
    (hs : s ∈ Metric.closedBall ((3 : ℂ) + (T : ℂ) * Complex.I) (11 / 4)) :
    ‖riemannZeta s‖ ≤ 12 * |T| := by
  have hd : ‖s - ((3 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ 11 / 4 := hs
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hd)
  have him := (Complex.abs_im_le_norm _).trans hd
  norm_num only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero, Complex.re_ofNat, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.im_ofNat, mul_one, zero_add] at hre him
  have hσ : (1 / 4 : ℝ) ≤ s.re := by linarith [hre.1]
  have ht : 1 ≤ |s.im| := by
    have hh := abs_sub_le T s.im 0
    rw [sub_zero, sub_zero, abs_sub_comm T s.im] at hh
    linarith
  have hc : ‖(3 : ℂ) + (T : ℂ) * Complex.I‖ ≤ 3 + |T| := by
    have hh := norm_add_le (3 : ℂ) ((T : ℂ) * Complex.I)
    simpa using hh
  have hsn : ‖s‖ ≤ |T| + 23 / 4 := by
    have hh := norm_add_le (s - ((3 : ℂ) + (T : ℂ) * Complex.I))
      ((3 : ℂ) + (T : ℂ) * Complex.I)
    rw [sub_add_cancel] at hh
    linarith
  have hz := norm_zeta_le_strip hσ ht
  linarith

end HardyNearZeros.ZetaPositiveGrowth
end
end

/-! ## HardyNearZeros.ZetaRightDecay -/
section



/-! Exponential decay of the actual zeta logarithmic derivative for
real part at least 2. The constant and bound are uniform in the entire
imaginary coordinate. No zero formula or hypothesis is assumed. -/
noncomputable section
namespace HardyNearZeros.ZetaRightDecay
open MeasureTheory

def decay (σ : ℝ) : ℝ := (2 : ℝ) ^ (2 - σ)
def tailConstant : ℝ := mangoldtDirichletMass 2 / Real.log 2

theorem weight_bound {σ : ℝ} (hσ : 2 ≤ σ) (n : ℕ) :
    mangoldtDirichletWeight σ n ≤ decay σ * mangoldtDirichletWeight 2 n := by
  by_cases hn : n = 0
  · subst n
    simp [mangoldtDirichletWeight]
  have hn0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
  have he : mangoldtDirichletWeight σ n =
      mangoldtDirichletWeight 2 n * ((n + 1 : ℕ) : ℝ) ^ (2 - σ) := by
    unfold mangoldtDirichletWeight positiveDirichletWeight
    rw [Real.rpow_sub hn0]
    field_simp
  rw [he]
  have hp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hn2 (by linarith : 2 - σ ≤ 0)
  exact (mul_le_mul_of_nonneg_left hp (mangoldtDirichletWeight_nonneg 2 n)).trans_eq (mul_comm _ _)

theorem mass_bound {σ : ℝ} (hσ : 2 ≤ σ) :
    mangoldtDirichletMass σ ≤ decay σ * mangoldtDirichletMass 2 := by
  have hh := Summable.tsum_le_tsum (weight_bound hσ)
    (mangoldt_mass_comparison (by linarith : 1 < σ)).1
    ((mangoldt_mass_comparison (by norm_num : (1 : ℝ) < 2)).1.mul_left (decay σ))
  simpa only [mangoldtDirichletMass, tsum_mul_left] using hh

theorem logDerivative_bound {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ decay s.re * mangoldtDirichletMass 2 := by
  exact ⟨riemannZeta_ne_zero_of_one_lt_re (by linarith),
    (norm_zetaLogDerivative_le_mass (by linarith : 1 < s.re)).trans (mass_bound hs)⟩

theorem decay_continuous : Continuous decay :=
  (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp (continuous_const.sub continuous_id)

theorem decay_integral (b : ℝ) :
    (∫ σ in (2 : ℝ)..b, decay σ) = (1 - decay b) / Real.log 2 := by
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hd : ∀ σ : ℝ, HasDerivAt (fun u => -decay u / Real.log 2) (decay σ) σ := by
    intro σ
    simp only [decay, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    convert (((Real.hasDerivAt_exp (Real.log 2 * (2 - σ))).comp σ
      (((hasDerivAt_id σ).const_sub 2).const_mul (Real.log 2))).neg.div_const (Real.log 2)) using 1
    field_simp
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ)
    (decay_continuous.intervalIntegrable 2 b)
  have he : decay 2 = 1 := by simp [decay]
  rw [he] at hh
  exact hh.trans (by ring)

theorem decay_integral_bound (b : ℝ) :
    (∫ σ in (2 : ℝ)..b, decay σ) ≤ 1 / Real.log 2 := by
  rw [decay_integral]
  have hh : 0 ≤ decay b := by unfold decay; positivity
  exact div_le_div_of_nonneg_right (by linarith)
    (Real.log_nonneg (by norm_num))

theorem mass_two_nonneg : 0 ≤ mangoldtDirichletMass 2 :=
  tsum_nonneg (mangoldtDirichletWeight_nonneg 2)

theorem tailConstant_nonneg : 0 ≤ tailConstant :=
  div_nonneg mass_two_nonneg (Real.log_nonneg (by norm_num))

end HardyNearZeros.ZetaRightDecay
end
end

/-! ## HardyNearZeros.ZetaStripNonvanishing -/
section




/-! Identify all nonreal zeta zeros with zeros in the open critical strip.

This uses Mathlib's nonvanishing on Re(s)≥1 and its functional equation.
No Riemann hypothesis or quantitative zero-counting estimate is assumed.
-/
noncomputable section

namespace HardyNearZeros.ZetaStripNonvanishing

theorem cos_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Complex.cos z ≠ 0 := by
  intro hcos
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hh := congrArg Complex.im hk
  norm_num [Complex.mul_im] at hh
  exact hz hh

theorem ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) (him : s.im ≠ 0) :
    riemannZeta s ≠ 0 := by
  let w : ℂ := 1 - s
  have hwre : 1 ≤ w.re := by change 1 ≤ 1 - s.re; linarith
  have hwim : w.im ≠ 0 := by simpa [w] using neg_ne_zero.mpr him
  have hnat : ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro n he
    have hh := congrArg Complex.im he
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at hh
    exact hwim hh
  have hw1 : w ≠ 1 := by intro he; apply hwim; simp [he]
  have hgam : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have harg : ((Real.pi : ℂ) * w / 2).im ≠ 0 := by
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hwim) (by norm_num)
  have hcos := cos_ne_zero_of_im_ne_zero harg
  have hpow : ((2 * Real.pi : ℂ) ^ (-w)) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.2
    exact Or.inl (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  have hfunc := riemannZeta_one_sub hnat hw1
  have hone : 1 - w = s := by dsimp [w]; ring
  rw [hone] at hfunc
  rw [hfunc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpow) hgam) hcos)
    (riemannZeta_ne_zero_of_one_le_re hwre)

theorem zero_re_pos {s : ℂ} (hz : riemannZeta s = 0) (him : s.im ≠ 0) : 0 < s.re := by
  by_contra hs
  exact ne_zero_of_re_nonpos (le_of_not_gt hs) him hz

theorem zero_re_lt_one {s : ℂ} (hz : riemannZeta s = 0) : s.re < 1 := by
  by_contra hs
  exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hs) hz

theorem zero_in_open_strip {s : ℂ} (hz : riemannZeta s = 0) (him : s.im ≠ 0) :
    0 < s.re ∧ s.re < 1 := ⟨zero_re_pos hz him, zero_re_lt_one hz⟩

end HardyNearZeros.ZetaStripNonvanishing
end
end

/-! ## HardyNearZeros.ZetaWeightedResidue -/
section


/-!
# Weighted zeta residues and isolated local contours

The actual coefficient at a zero is its analytic multiplicity times x^rho.
The small-circle formula below is local; it is not a rectangle explicit formula.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HardyNearZeros.ZetaWeightedResidue

theorem weighted_limit {z : ℂ} (hz : z ≠ 1) {H : ℂ → ℂ}
    (hH : ContinuousAt H z) :
    Tendsto (fun w => (w - z) * (H w * (deriv riemannZeta w / riemannZeta w)))
      (𝓝[≠] z) (𝓝 (((analyticOrderAt riemannZeta z).toNat : ℂ) * H z)) := by
  have hh := (ZetaLocalMultiplicity.logDerivative_residue hz).mul
    (hH.tendsto.mono_left nhdsWithin_le_nhds)
  convert hh using 1
  funext w
  ring

theorem power_weighted_limit {z : ℂ} (hz : z ≠ 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun w => (w - z) * ((x : ℂ) ^ w * (deriv riemannZeta w / riemannZeta w)))
      (𝓝[≠] z) (𝓝 (((analyticOrderAt riemannZeta z).toNat : ℂ) * (x : ℂ) ^ z)) :=
  weighted_limit hz (continuousAt_const_cpow (by exact_mod_cast hx.ne'))

theorem exists_isolating_radius {z : ℂ} (hz : z ≠ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ Metric.closedBall z R, w ≠ 1 ∧ (w ≠ z → riemannZeta w ≠ 0) := by
  have ha := ZetaLocalMultiplicity.analyticOn_compl_one z
    (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
  obtain ⟨g, hg, hgn, hfg⟩ := ha.analyticOrderAt_ne_top.mp (ZetaLocalMultiplicity.order_ne_top hz)
  have hnb : ∀ᶠ w in 𝓝 z, w ≠ 1 ∧ (w ≠ z → riemannZeta w ≠ 0) := by
    filter_upwards [hfg, hg.continuousAt.eventually_ne hgn, eventually_ne_nhds hz] with w hw hgw hw1
    refine ⟨hw1, fun hwz => ?_⟩
    rw [hw, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hwz)) hgw
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnb
  exact ⟨R, hR, hsub⟩

theorem exists_power_weighted_circle_integral {z : ℂ} (hz : z ≠ 1) {x : ℝ} (hx : 0 < x) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      (∮ w in C(z, r), (x : ℂ) ^ w * (deriv riemannZeta w / riemannZeta w)) =
        (2 * Real.pi * Complex.I) * ((analyticOrderAt riemannZeta z).toNat : ℂ) * (x : ℂ) ^ z := by
  obtain ⟨R, hR, hne⟩ := exists_isolating_radius hz
  refine ⟨R, hR, ?_⟩
  intro r hr hrR
  let F : ℂ → ℂ := fun w => (x : ℂ) ^ w * (deriv riemannZeta w / riemannZeta w)
  have hpoint : ∀ w ∈ Metric.closedBall z r \ {z}, DifferentiableAt ℂ F w := by
    intro w hw
    have hwz : w ≠ z := by simpa only [Set.mem_singleton_iff] using hw.2
    have hns := hne w ((Metric.closedBall_subset_closedBall hrR) hw.1)
    have ha := ZetaLocalMultiplicity.analyticOn_compl_one w
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hns.1)
    exact (Complex.hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hx.ne'))).differentiableAt.mul
      (ha.deriv.differentiableAt.div ha.differentiableAt (hns.2 hwz))
  have he := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
    (f := fun w => (w - z) * F w) hr Set.countable_empty
    (by
      intro w hw
      exact ((differentiableAt_id.sub_const z).mul (hpoint w hw)).continuousAt.continuousWithinAt)
    (by
      intro w hw
      exact (differentiableAt_id.sub_const z).mul (hpoint w ⟨Metric.ball_subset_closedBall hw.1.1, hw.1.2⟩))
    (power_weighted_limit hz hx)
  have heq : (∮ w in C(z, r), (w - z)⁻¹ • ((w - z) * F w)) = ∮ w in C(z, r), F w := by
    apply circleIntegral.integral_congr hr.le
    intro w hw
    have hwz : w ≠ z := by
      intro he
      subst w
      have hh : (0 : ℝ) = r := by simpa [Metric.mem_sphere] using hw
      exact hr.ne' hh.symm
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hwz), one_mul]
  rw [heq] at he
  simpa only [F, smul_eq_mul, mul_assoc] using he

end HardyNearZeros.ZetaWeightedResidue
end
end

/-! ## HardyNearZeros.ZetaFiniteContours -/
section


/-! Actual finite zero sets on compact contours away from the zeta pole. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.ZetaFiniteContours

theorem finite_zeros_on_compact {K : Set ℂ} (hK : IsCompact K) (h1 : (1 : ℂ) ∉ K) :
    {z ∈ K | riemannZeta z = 0}.Finite := by
  by_contra hinf
  have hinfinite : {z ∈ K | riemannZeta z = 0}.Infinite := hinf
  obtain ⟨z, hz, hacc⟩ := hinfinite.exists_accPt_of_subset_isCompact hK
    (show {z ∈ K | riemannZeta z = 0} ⊆ K from fun _ h => h.1)
  have hz1 : z ≠ 1 := by intro he; exact h1 (he ▸ hz)
  obtain ⟨R, hR, hiso⟩ := ZetaWeightedResidue.exists_isolating_radius hz1
  have hno : ∀ᶠ w in 𝓝[≠] z, w ∉ {z ∈ K | riemannZeta z = 0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hR), self_mem_nhdsWithin]
      with w hw hwz
    exact fun h => (hiso w (Metric.ball_subset_closedBall hw)).2 hwz h.2
  haveI : (𝓝[≠] z ⊓ 𝓟 {z ∈ K | riemannZeta z = 0}).NeBot := hacc
  have hh : ∀ᶠ w in 𝓝[≠] z ⊓ 𝓟 {z ∈ K | riemannZeta z = 0}, False := by
    filter_upwards [hno.filter_mono inf_le_left,
      (Filter.eventually_mem_principal _ : ∀ᶠ w in 𝓟 {z ∈ K | riemannZeta z = 0},
        w ∈ {z ∈ K | riemannZeta z = 0}).filter_mono inf_le_right] with w hn hm
    exact hn hm
  obtain ⟨w, hw⟩ := hh.exists
  exact hw

def closedRectangle (a b c d : ℝ) : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d

theorem compact_closedRectangle (a b c d : ℝ) : IsCompact (closedRectangle a b c d) :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem finite_zeros_in_rectangle {a b c d : ℝ} (h1 : (1 : ℂ) ∉ closedRectangle a b c d) :
    {z ∈ closedRectangle a b c d | riemannZeta z = 0}.Finite :=
  finite_zeros_on_compact (compact_closedRectangle a b c d) h1

theorem one_not_mem_of_positive_height {a b c d : ℝ} (hc : 0 < c) :
    (1 : ℂ) ∉ closedRectangle a b c d := by
  intro h
  have hh := h.2.1
  norm_num at hh
  linarith

theorem exists_horizontal_nonvanishing (a b : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, ∀ sigma ∈ Set.Icc a b,
      riemannZeta ((sigma : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hf := finite_zeros_in_rectangle (a := a) (b := b) (d := v)
    (one_not_mem_of_positive_height hu)
  obtain ⟨t, ht, hnot⟩ := (Set.Ioo_infinite huv).exists_notMem_finite (hf.image Complex.im)
  refine ⟨t, ht, ?_⟩
  intro sigma hs hz
  apply hnot
  refine ⟨(sigma : ℂ) + (t : ℂ) * Complex.I, ⟨?_, hz⟩, by simp⟩
  change (((sigma : ℂ) + (t : ℂ) * Complex.I).re ∈ Set.Icc a b) ∧
    (((sigma : ℂ) + (t : ℂ) * Complex.I).im ∈ Set.Icc u v)
  simpa using And.intro hs ⟨ht.1.le, ht.2.le⟩

theorem exists_vertical_nonvanishing {a b c d : ℝ} (hab : a < b) (hc : 0 < c) :
    ∃ sigma ∈ Set.Ioo a b, ∀ t ∈ Set.Icc c d,
      riemannZeta ((sigma : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hf := finite_zeros_in_rectangle (a := a) (b := b) (d := d)
    (one_not_mem_of_positive_height hc)
  obtain ⟨sigma, hs, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite (hf.image Complex.re)
  refine ⟨sigma, hs, ?_⟩
  intro t ht hz
  apply hnot
  refine ⟨(sigma : ℂ) + (t : ℂ) * Complex.I, ⟨?_, hz⟩, by simp⟩
  change (((sigma : ℂ) + (t : ℂ) * Complex.I).re ∈ Set.Icc a b) ∧
    (((sigma : ℂ) + (t : ℂ) * Complex.I).im ∈ Set.Icc c d)
  simpa using And.intro ⟨hs.1.le, hs.2.le⟩ ht

end HardyNearZeros.ZetaFiniteContours
end
end

/-! ## HardyNearZeros.ZetaGlobalFinite -/
section


/-! Finiteness of zeta zeros on arbitrary compact sets, including the pole.

The residue at one excludes zeros in a neighborhood of the pole; outside
that neighborhood the already checked analytic compact-zero theorem applies.
-/
noncomputable section
open Filter
open scoped Topology

namespace HardyNearZeros.ZetaGlobalFinite

theorem nonvanishing_near_one : ∀ᶠ s : ℂ in 𝓝 1, riemannZeta s ≠ 0 := by
  have hp : ∀ᶠ s : ℂ in 𝓝[≠] 1, (s - 1) * riemannZeta s ≠ 0 :=
    riemannZeta_residue_one.eventually (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0))
  have hz : ∀ᶠ s : ℂ in 𝓝[≠] 1, riemannZeta s ≠ 0 := by
    filter_upwards [hp] with s hs
    exact right_ne_zero_of_mul hs
  rw [eventually_nhdsWithin_iff] at hz
  filter_upwards [hz] with s hs
  by_cases h1 : s = 1
  · subst s
    exact riemannZeta_one_ne_zero
  · exact hs h1

theorem finite_zeros_on_compact {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | riemannZeta z = 0}.Finite := by
  obtain ⟨r, hr, hn⟩ := Metric.eventually_nhds_iff.1 nonvanishing_near_one
  have hK' : IsCompact (K \ Metric.ball (1 : ℂ) r) := hK.diff Metric.isOpen_ball
  have h1 : (1 : ℂ) ∉ K \ Metric.ball (1 : ℂ) r := by
    intro hh
    exact hh.2 (by simpa using hr)
  apply (ZetaFiniteContours.finite_zeros_on_compact hK' h1).subset
  intro z hz
  refine ⟨⟨hz.1, ?_⟩, hz.2⟩
  intro hball
  exact hn hball hz.2

theorem finite_zeros_in_rectangle (a b c d : ℝ) :
    {z ∈ ZetaFiniteContours.closedRectangle a b c d | riemannZeta z = 0}.Finite :=
  finite_zeros_on_compact (ZetaFiniteContours.compact_closedRectangle a b c d)

end HardyNearZeros.ZetaGlobalFinite
end
end

/-! ## HardyNearZeros.ZetaGoodHeights -/
section





/-! Zero-separated heights, with an explicit radius in the actual finite count.

No O(log T) bound for that count is asserted. The selected height avoids all
zero ordinates, including those outside the interval used for selection.
-/
noncomputable section

namespace HardyNearZeros.ZetaGoodHeights
open HardySupport
open RectangleBoundary (boundary closedRect)

def ordinates (u v : ℝ) : Finset ℝ :=
  (ZetaGlobalFinite.finite_zeros_in_rectangle 0 1 u v).toFinset.image Complex.im

def gap (u v : ℝ) : ℝ := FiniteHeightGap.radius (ordinates u v) u v

theorem gap_pos {u v : ℝ} (huv : u < v) : 0 < gap u v :=
  FiniteHeightGap.radius_pos _ huv

theorem zero_im_mem {u v : ℝ} (hu : 0 < u) {z : ℂ} (hz : riemannZeta z = 0)
    (hlo : u ≤ z.im) (hhi : z.im ≤ v) : z.im ∈ ordinates u v := by
  classical
  have hstrip := ZetaStripNonvanishing.zero_in_open_strip hz (ne_of_gt (hu.trans_le hlo))
  apply Finset.mem_image.2
  refine ⟨z, ?_, rfl⟩
  apply (Set.Finite.mem_toFinset (ZetaGlobalFinite.finite_zeros_in_rectangle 0 1 u v)).2
  exact ⟨⟨⟨hstrip.1.le, hstrip.2.le⟩, ⟨hlo, hhi⟩⟩, hz⟩

theorem exists_separated_height {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, ∀ z : ℂ, riemannZeta z = 0 → gap u v ≤ |t - z.im| := by
  obtain ⟨t, htlo, hthi, havoid⟩ := FiniteHeightGap.exists_gap (ordinates u v) huv
  have hr := gap_pos huv
  change u + gap u v ≤ t at htlo
  change t ≤ v - gap u v at hthi
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  intro z hz
  by_cases hlo : u ≤ z.im
  · by_cases hhi : z.im ≤ v
    · exact havoid z.im (zero_im_mem hu hz hlo hhi)
    · have hh := neg_le_abs (t - z.im)
      linarith
  · have hh := le_abs_self (t - z.im)
    linarith

theorem exists_horizontal_nonvanishing {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨t, ht, hsep⟩ := exists_separated_height hu huv
  refine ⟨t, ht, ?_⟩
  intro σ hz
  have hh := hsep ((σ : ℂ) + (t : ℂ) * Complex.I) hz
  have hr := gap_pos huv
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sub_self, abs_zero] at hh
  linarith

theorem boundary_nonvanishing {a b A B : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A)
    (hlow : ∀ z : ℂ, riemannZeta z = 0 → z.im ≠ A)
    (hhigh : ∀ z : ℂ, riemannZeta z = 0 → z.im ≠ B) :
    ∀ z ∈ boundary a b A B, riemannZeta z ≠ 0 := by
  intro z hz hzero
  obtain ⟨hrect, hsides⟩ := hz
  rcases hsides with hleft | hright | hbottom | htop
  · exact ZetaStripNonvanishing.ne_zero_of_re_nonpos (by linarith)
      (ne_of_gt (hA.trans_le hrect.2.1)) hzero
  · exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzero
  · exact hlow z hzero hbottom
  · exact hhigh z hzero htop

end HardyNearZeros.ZetaGoodHeights
end
end

/-! ## HardyNearZeros.ZetaRegularParts -/
section



/-! Actual analytic regular parts of weighted zeta logarithmic derivatives. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.ZetaRegularParts

theorem exists_weighted_regular_part {z : ℂ} (hz : z ≠ 1) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      (fun w => H w * (deriv riemannZeta w / riemannZeta w) -
        (((analyticOrderAt riemannZeta z).toNat : ℂ) * H z) / (w - z)) =ᶠ[𝓝[≠] z] G := by
  exact HardySupport.WeightedLogDerivativeRegularPart.exists_regular_part
    (ZetaLocalMultiplicity.analyticOn_compl_one z (by simpa using hz))
    (ZetaLocalMultiplicity.order_ne_top hz) hH

theorem exists_power_regular_part {z : ℂ} (hz : z ≠ 1) {x : ℝ} (hx : 0 < x) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      (fun w => (x : ℂ) ^ w * (deriv riemannZeta w / riemannZeta w) -
        (((analyticOrderAt riemannZeta z).toNat : ℂ) * (x : ℂ) ^ z) / (w - z)) =ᶠ[𝓝[≠] z] G := by
  apply exists_weighted_regular_part hz
  have hd : Differentiable ℂ (fun w : ℂ => (x : ℂ) ^ w) := fun _ =>
    (Complex.hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hx.ne'))).differentiableAt
  exact hd.analyticAt z

end HardyNearZeros.ZetaRegularParts
end
end
