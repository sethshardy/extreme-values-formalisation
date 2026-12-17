import HardyNearZeros.LandauRightVertical
import HardyNearZeros.ZetaRegularParts
import HardySupport.LogarithmicHeight
import HardySupport.PrimePowerDistance
import HardyNearZeros.ZetaRectangleFormula
import HardyNearZeros.MertensInterval
import HardySupport.LandauTangent
import HardySupport.LogarithmicWeights

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.LandauCoefficientMass -/
section



/-! The actual absolute coefficient mass on a Landau right edge. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.LandauCoefficientMass
open DirichletInterchange

def amplitude (sigma x : ℝ) (n : ℕ) : ℝ :=
  ‖(x : ℂ) ^ (sigma : ℂ) * LSeries.term mangoldtCoefficient (sigma : ℂ) n‖

theorem amplitude_zero (sigma x : ℝ) : amplitude sigma x 0 = 0 := by
  simp [amplitude]

theorem amplitude_eq {x : ℝ} (hx : 0 < x) (sigma : ℝ) {n : ℕ} (hn : n ≠ 0) :
    amplitude sigma x n = x ^ sigma * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) := by
  simp only [amplitude, norm_mul, Complex.norm_cpow_real, Complex.norm_of_nonneg hx.le,
    LSeries.norm_term_eq, if_neg hn, Complex.ofReal_re, mangoldtCoefficient,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem amplitude_succ_eq {x : ℝ} (hx : 0 < x) (sigma : ℝ) (n : ℕ) :
    amplitude sigma x (n + 1) = x ^ sigma * mangoldtDirichletWeight sigma n := by
  rw [amplitude_eq hx sigma (Nat.succ_ne_zero n)]
  simp only [mangoldtDirichletWeight, positiveDirichletWeight, div_eq_mul_inv, one_mul]

theorem summable_amplitude {sigma x : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    Summable (amplitude sigma x) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [amplitude_succ_eq hx] using ((mangoldt_mass_comparison hs).1.mul_left (x ^ sigma))

theorem tsum_amplitude {sigma x : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    (∑' n, amplitude sigma x n) = x ^ sigma * mangoldtDirichletMass sigma := by
  have hh := (summable_amplitude hs hx).tsum_eq_zero_add
  rw [amplitude_zero, zero_add] at hh
  rw [hh]
  simp only [amplitude_succ_eq hx, mangoldtDirichletMass, tsum_mul_left]

def abscissa (x : ℝ) : ℝ := 1 + 1 / Real.log x

theorem abscissa_gt_one {x : ℝ} (hx : 1 < x) : 1 < abscissa x := by
  have hh := one_div_pos.mpr (Real.log_pos hx)
  unfold abscissa
  linarith

theorem rpow_abscissa {x : ℝ} (hx : 1 < x) : x ^ abscissa x = Real.exp 1 * x := by
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [abscissa, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
  rw [show Real.log x * (1 / Real.log x) = 1 by field_simp]
  ring

theorem eventually_tsum_amplitude_le :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧
      (∑' n, amplitude (abscissa x) x n) ≤
        (2 * mangoldtChebyshevConstant * Real.exp 1) * x * Real.log x := by
  filter_upwards [eventually_mangoldtDirichletMass_le_log, eventually_gt_atTop (1 : ℝ)] with x hm hx
  refine ⟨hx, ?_⟩
  rw [tsum_amplitude (abscissa_gt_one hx) (by linarith), rpow_abscissa hx]
  have hh := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ Real.exp 1 * x by positivity)
  convert hh using 1 <;> ring

end HardyNearZeros.LandauCoefficientMass
end
end

/-! ## HardyNearZeros.LandauNearKernel -/
section




/-! Near-diagonal kernel estimates retaining the paper's excluded prime-power distance. -/
noncomputable section
namespace HardyNearZeros.LandauNearKernel
open LandauCoefficientMass LandauRightVertical
open HardySupport.PrimePowerDistance

theorem distance_le_of_mangoldt_ne_zero {x : ℝ} {n : ℕ}
    (hL : ArithmeticFunction.vonMangoldt n ≠ 0) (hnx : (n : ℝ) ≠ x) :
    Metric.infDist x (otherPrimePowers x) ≤ |x - (n : ℝ)| := by
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL)
  have hm : (n : ℝ) ∈ otherPrimePowers x := by
    refine ⟨p, k, hp, by omega, ?_, hnx⟩
    exact_mod_cast he.symm
  simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := x) hm

theorem inv_log_le_near {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≠ x) (hn2x : (n : ℝ) ≤ 2 * x) :
    2 / |Real.log x - Real.log (n : ℝ)| ≤ 4 * x / |x - (n : ℝ)| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := HardySupport.LogSeparation.inv_abs_log_sub_le hx hn0 hnx.symm
  have hm : max x (n : ℝ) ≤ 2 * x := max_le (by linarith) hn2x
  have hh' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2))
    (abs_nonneg (x - (n : ℝ)))
  exact hh.trans (by convert hh' using 1 <;> ring)

theorem inv_log_le_primePowerDistance {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≠ x) (hn2x : (n : ℝ) ≤ 2 * x)
    (hL : ArithmeticFunction.vonMangoldt n ≠ 0) :
    2 / |Real.log x - Real.log (n : ℝ)| ≤
      4 * x / Metric.infDist x (otherPrimePowers x) :=
  (inv_log_le_near hx hn hnx hn2x).trans
    (div_le_div_of_nonneg_left (by positivity) (distance_pos x) (distance_le_of_mangoldt_ne_zero hL hnx))

theorem amplitude_le_four_mangoldt {sigma x : ℝ} (hx : 0 < x) (hs0 : 0 ≤ sigma) (hs2 : sigma ≤ 2)
    {n : ℕ} (hn : 0 < n) (hlo : x / 2 ≤ (n : ℝ)) :
    amplitude sigma x n ≤ 4 * ArithmeticFunction.vonMangoldt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).2 (by linarith)
  have hpow : (x / (n : ℝ)) ^ sigma ≤ 4 := by
    refine (Real.rpow_le_rpow (div_nonneg hx.le hn0.le) hratio hs0).trans ?_
    calc
      (2 : ℝ) ^ sigma ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
      _ = 4 := by norm_num [Real.rpow_two]
  rw [amplitude_eq hx sigma hn.ne']
  calc
    _ = (x / (n : ℝ)) ^ sigma * ArithmeticFunction.vonMangoldt n := by
      rw [Real.div_rpow hx.le hn0.le]
      ring
    _ ≤ 4 * ArithmeticFunction.vonMangoldt n :=
      mul_le_mul_of_nonneg_right hpow ArithmeticFunction.vonMangoldt_nonneg

theorem amplitude_le_near {sigma x : ℝ} (hx : 0 < x) (hs0 : 0 ≤ sigma) (hs2 : sigma ≤ 2)
    {n : ℕ} (hn : 0 < n) (hlo : x / 2 ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x) :
    amplitude sigma x n ≤ 4 * Real.log (2 * x) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_log hn0 hhi
  exact (amplitude_le_four_mangoldt hx hs0 hs2 hn hlo).trans
    (mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans hlog) (by norm_num))

theorem norm_kernelTerm_near_weighted_le {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B)
    (hs0 : 0 ≤ sigma) (hs2 : sigma ≤ 2) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≠ x) (hlo : x / 2 ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x) :
    ‖kernelTerm sigma x A B n‖ ≤
      4 * ArithmeticFunction.vonMangoldt n * min (B - A) (4 * x / |x - (n : ℝ)|) := by
  have hh := norm_offDiagonalTerm_le (sigma := sigma) hx hAB n hnx
  have hb := min_le_min_left (B - A) (inv_log_le_near hx hn hnx hhi)
  have hnK : 0 ≤ min (B - A) (4 * x / |x - (n : ℝ)|) :=
    le_min (sub_nonneg.mpr hAB) (div_nonneg (by positivity) (abs_nonneg _))
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (amplitude_le_four_mangoldt hx hs0 hs2 hn hlo) hnK))

theorem norm_kernelTerm_near_le {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B)
    (hs0 : 0 ≤ sigma) (hs2 : sigma ≤ 2) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≠ x) (hlo : x / 2 ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x) :
    ‖kernelTerm sigma x A B n‖ ≤
      4 * Real.log (2 * x) * min (B - A) (4 * x / |x - (n : ℝ)|) := by
  have hh := norm_offDiagonalTerm_le (sigma := sigma) hx hAB n hnx
  have hb := min_le_min_left (B - A) (inv_log_le_near hx hn hnx hhi)
  have hnK : 0 ≤ min (B - A) (4 * x / |x - (n : ℝ)|) :=
    le_min (sub_nonneg.mpr hAB) (div_nonneg (by positivity) (abs_nonneg _))
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (amplitude_le_near hx hs0 hs2 hn hlo hhi) hnK))

theorem norm_kernelTerm_primePowerDistance_le {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B)
    (hs0 : 0 ≤ sigma) (hs2 : sigma ≤ 2) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≠ x) (hlo : x / 2 ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x)
    (hL : ArithmeticFunction.vonMangoldt n ≠ 0) :
    ‖kernelTerm sigma x A B n‖ ≤
      4 * Real.log (2 * x) * min (B - A) (4 * x / Metric.infDist x (otherPrimePowers x)) := by
  have hh := norm_offDiagonalTerm_le (sigma := sigma) hx hAB n hnx
  have hb := min_le_min_left (B - A) (inv_log_le_primePowerDistance hx hn hnx hhi hL)
  have hnK : 0 ≤ min (B - A) (4 * x / Metric.infDist x (otherPrimePowers x)) :=
    le_min (sub_nonneg.mpr hAB) (div_nonneg (by positivity) (distance_pos x).le)
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (amplitude_le_near hx hs0 hs2 hn hlo hhi) hnK))

end HardyNearZeros.LandauNearKernel
end
end

/-! ## HardyNearZeros.LandauAllBasesNear -/
section


/-! Near-term coefficient bounds on the chosen right edge for every real base x>1. -/
noncomputable section
namespace HardyNearZeros.LandauAllBasesNear
open LandauCoefficientMass LandauRightVertical
open HardySupport.PrimePowerDistance

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hh
  exact hh

theorem abscissa_le_three {x : ℝ} (hx : 2 ≤ x) : abscissa x ≤ 3 := by
  have hl : (1 / 2 : ℝ) ≤ Real.log x :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
  have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hl
  norm_num at hh
  unfold abscissa
  simp only [one_div]
  linarith

theorem amplitude_le_eight_mangoldt {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 0 < n)
    (hlo : x / 2 ≤ (n : ℝ)) :
    amplitude (abscissa x) x n ≤ 8 * ArithmeticFunction.vonMangoldt n := by
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hn1 : n = 1
  · subst n
    simp [amplitude_eq hx0 (abscissa x) (by norm_num : (1 : ℕ) ≠ 0)]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hs0 : 0 ≤ abscissa x := by linarith [abscissa_gt_one hx]
  have hpow : (x / (n : ℝ)) ^ abscissa x ≤ 8 := by
    by_cases hx2 : 2 ≤ x
    · have hr : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).2 (by linarith)
      refine (Real.rpow_le_rpow (by positivity : 0 ≤ x / (n : ℝ)) hr hs0).trans ?_
      calc
        (2 : ℝ) ^ abscissa x ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (abscissa_le_three hx2)
        _ = 8 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]; norm_num
    · have hr : x / (n : ℝ) ≤ 1 := (div_le_one hn0).2 (by linarith)
      have hh := Real.rpow_le_rpow (by positivity : 0 ≤ x / (n : ℝ)) hr hs0
      simpa only [Real.one_rpow] using hh.trans (by norm_num : (1 : ℝ) ^ abscissa x ≤ 8)
  rw [amplitude_eq hx0 (abscissa x) hn.ne']
  calc
    _ = (x / (n : ℝ)) ^ abscissa x * ArithmeticFunction.vonMangoldt n := by
      rw [Real.div_rpow hx0.le hn0.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow ArithmeticFunction.vonMangoldt_nonneg

theorem norm_kernelTerm_weighted_le {x A B : ℝ} (hx : 1 < x) (hAB : A ≤ B)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≠ x)
    (hlo : x / 2 ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x) :
    ‖kernelTerm (abscissa x) x A B n‖ ≤
      8 * ArithmeticFunction.vonMangoldt n * min (B - A) (4 * x / |x - (n : ℝ)|) := by
  have hx0 : 0 < x := by linarith
  have hh := norm_offDiagonalTerm_le (sigma := abscissa x) hx0 hAB n hnx
  have hb := min_le_min_left (B - A) (LandauNearKernel.inv_log_le_near hx0 hn hnx hhi)
  have hnK : 0 ≤ min (B - A) (4 * x / |x - (n : ℝ)|) :=
    le_min (sub_nonneg.mpr hAB) (div_nonneg (by positivity) (abs_nonneg _))
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (amplitude_le_eight_mangoldt hx hn hlo) hnK))

end HardyNearZeros.LandauAllBasesNear
end
end

/-! ## HardyNearZeros.LandauRectangleBridge -/
section



/-!
An exact rectangle formula combining actual zero multiplicities with the checked
right-edge diagonal and convergent error series. The other three sides remain explicit.
-/
noncomputable section
namespace HardyNearZeros.LandauRectangleBridge
open HardySupport.RectangleKernel (boundaryIntegral)
open HardySupport.RectangleBoundary (closedRect boundary)
open ZetaRectangleFormula

def integrand (x : ℝ) (w : ℂ) : ℂ :=
  (x : ℂ) ^ w * (deriv riemannZeta w / riemannZeta w)

def zeroSum (x a b c d : ℝ) (h1 : (1 : ℂ) ∉ closedRect a b c d) : ℂ :=
  (zeros a b c d h1).sum (fun z => ((analyticOrderAt riemannZeta z).toNat : ℂ) * (x : ℂ) ^ z)

def otherSides (x a b c d : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ((∫ u in a..b, integrand x ((u : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ u in a..b, integrand x ((u : ℂ) + (d : ℂ) * Complex.I)) -
        Complex.I * (∫ t in c..d, integrand x ((a : ℂ) + (t : ℂ) * Complex.I)))

theorem zeroSum_eq_right_add_otherSides {a b c d x : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hx : 0 < x)
    (h1 : (1 : ℂ) ∉ closedRect a b c d)
    (hboundary : ∀ z ∈ boundary a b c d, riemannZeta z ≠ 0) :
    zeroSum x a b c d h1 = LandauRightVertical.normalizedIntegral b x c d + otherSides x a b c d := by
  have hh := power_weighted_rectangle hab hcd hx h1 hboundary
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hi : (2 * Real.pi * Complex.I : ℂ)⁻¹ * Complex.I = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  calc
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ * boundaryIntegral (integrand x) a b c d := by
      rw [show boundaryIntegral (integrand x) a b c d =
        (2 * Real.pi * Complex.I) * zeroSum x a b c d h1 from hh]
      rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    _ = otherSides x a b c d +
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ * Complex.I) *
          LandauRightVertical.verticalIntegral b x c d := by
      unfold boundaryIntegral otherSides LandauRightVertical.verticalIntegral DirichletInterchange.verticalPoint
      dsimp [integrand]
      simp only [mul_comm Complex.I]
      ring
    _ = _ := by rw [hi]; exact add_comm _ _

theorem explicit_formula_with_remaining_sides {a b c d x : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hb : 1 < b) (hx : 0 < x)
    (h1 : (1 : ℂ) ∉ closedRect a b c d)
    (hboundary : ∀ z ∈ boundary a b c d, riemannZeta z ≠ 0) :
    zeroSum x a b c d h1 =
      (-((d - c) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∑' n : ℕ, if (n : ℝ) = x then 0 else LandauRightVertical.kernelTerm b x c d n) +
        otherSides x a b c d := by
  rw [zeroSum_eq_right_add_otherSides hab hcd hx h1 hboundary,
    LandauRightVertical.normalized_at_real hb hx]

theorem error_le_right_series_add_otherSides {a b c d x : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hb : 1 < b) (hx : 0 < x)
    (h1 : (1 : ℂ) ∉ closedRect a b c d)
    (hboundary : ∀ z ∈ boundary a b c d, riemannZeta z ≠ 0) :
    ‖zeroSum x a b c d h1 +
      (((d - c) / (2 * Real.pi) *
        (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) *
        (∑' n : ℕ, ‖if (n : ℝ) = x then 0 else LandauRightVertical.kernelTerm b x c d n‖) +
        ‖otherSides x a b c d‖ := by
  rw [zeroSum_eq_right_add_otherSides hab hcd hx h1 hboundary]
  have he : ∀ A B C : ℂ, A + B + C = (A + C) + B := by intros; ring
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add_right (LandauRightVertical.normalized_error_le hb hx) _)

end HardyNearZeros.LandauRectangleBridge
end
end

/-! ## HardyNearZeros.LandauRightTail -/
section



/-! Height-uniform control of both outer ranges of the right-edge kernel series. -/
noncomputable section
open Filter
namespace HardyNearZeros.LandauRightTail
open LandauCoefficientMass
open LandauRightVertical

def Far (x : ℝ) (n : ℕ) : Prop := (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ)

def farNorm (sigma x A B : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if Far x n then ‖kernelTerm sigma x A B n‖ else 0

theorem norm_kernelTerm_far_le {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B)
    (n : ℕ) (hfar : Far x n) :
    ‖kernelTerm sigma x A B n‖ ≤ (2 / Real.log 2) * amplitude sigma x n := by
  by_cases hn : n = 0
  · subst n
    simp [kernelTerm, amplitude_zero]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hgap := HardySupport.LogSeparation.far_log_gap hx hn0 hfar
  have hfreq : Real.log x - Real.log (n : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at hgap
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).not_ge hgap
  have hh := (norm_kernelTerm_le (sigma := sigma) hAB n hfreq).trans
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (HardySupport.LogSeparation.far_inv_log_gap hx hn0 hfar)) (norm_nonneg _))
  simpa only [amplitude, mul_comm] using hh

theorem farNorm_nonneg (sigma x A B : ℝ) (n : ℕ) : 0 ≤ farNorm sigma x A B n := by
  unfold farNorm
  split_ifs <;> positivity

theorem farNorm_le {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B) (n : ℕ) :
    farNorm sigma x A B n ≤ (2 / Real.log 2) * amplitude sigma x n := by
  unfold farNorm
  split_ifs with hfar
  · exact norm_kernelTerm_far_le hx hAB n hfar
  · exact mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (norm_nonneg _)

theorem summable_farNorm {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    Summable (farNorm sigma x A B) := by
  apply (summable_norm_kernelTerms (A := A) (B := B) hs hx).of_nonneg_of_le
    (farNorm_nonneg sigma x A B)
  intro n
  unfold farNorm
  split_ifs <;> simp only [le_refl, norm_nonneg]

theorem tsum_farNorm_le {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) (hAB : A ≤ B) :
    (∑' n, farNorm sigma x A B n) ≤
      (2 / Real.log 2) * x ^ sigma * mangoldtDirichletMass sigma := by
  have hh := (summable_farNorm (A := A) (B := B) hs hx).tsum_le_tsum
    (farNorm_le hx hAB) ((summable_amplitude hs hx).mul_left (2 / Real.log 2))
  rw [tsum_mul_left, tsum_amplitude hs hx] at hh
  simpa only [mul_assoc] using hh

def farConstant : ℝ := 4 * mangoldtChebyshevConstant * Real.exp 1 / Real.log 2

theorem farConstant_pos : 0 < farConstant := by
  unfold farConstant
  exact div_pos (mul_pos (mul_pos (by norm_num) mangoldtChebyshevConstant_pos) (Real.exp_pos _))
    (Real.log_pos (by norm_num))

theorem eventually_tsum_farNorm_le :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ ∀ A B : ℝ, A ≤ B →
      (∑' n, farNorm (abscissa x) x A B n) ≤ farConstant * x * Real.log x := by
  filter_upwards [eventually_tsum_amplitude_le] with x hx
  refine ⟨hx.1, ?_⟩
  intro A B hAB
  have hh := (summable_farNorm (A := A) (B := B) (abscissa_gt_one hx.1) (by linarith)).tsum_le_tsum
    (farNorm_le (by linarith : 0 < x) hAB)
    ((summable_amplitude (abscissa_gt_one hx.1) (by linarith)).mul_left (2 / Real.log 2))
  rw [tsum_mul_left] at hh
  have hb := mul_le_mul_of_nonneg_left hx.2
    (show 0 ≤ 2 / Real.log 2 from div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  exact hh.trans (by convert hb using 1 <;> dsimp [farConstant] <;> ring)

end HardyNearZeros.LandauRightTail
end
end

/-! ## HardyNearZeros.LandauRightErrorSplit -/
section



/-! Exact near/far splitting of the actual absolutely convergent right-edge error. -/
noncomputable section
open Filter
namespace HardyNearZeros.LandauRightErrorSplit
open LandauRightVertical LandauRightTail LandauCoefficientMass

def nearIndices (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (2 * x))).filter (fun n => x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x)

def offNorm (sigma x A B : ℝ) (n : ℕ) : ℝ :=
  ‖if (n : ℝ) = x then 0 else kernelTerm sigma x A B n‖

def nearMass (sigma x A B : ℝ) : ℝ :=
  (nearIndices x).sum (offNorm sigma x A B)

theorem mem_nearIndices {x : ℝ} (hx : 0 < x) (n : ℕ) :
    n ∈ nearIndices x ↔ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x := by
  constructor
  · intro hn
    exact (Finset.mem_filter.mp hn).2
  · intro hn
    have hn0 : 0 < n := by exact_mod_cast (half_pos hx).trans hn.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hn.2.le⟩, hn⟩

theorem not_mem_nearIndices_iff {x : ℝ} (hx : 0 < x) (n : ℕ) :
    n ∉ nearIndices x ↔ Far x n := by
  rw [mem_nearIndices hx]
  simp only [Far, not_and_or, not_lt]

theorem offNorm_eq_on_far {x : ℝ} (hx : 0 < x) (sigma A B : ℝ) (n : ℕ) (hfar : Far x n) :
    offNorm sigma x A B n = ‖kernelTerm sigma x A B n‖ := by
  have hnx : (n : ℝ) ≠ x := by
    intro he
    rcases hfar with hfar | hfar <;> rw [he] at hfar <;> linarith
  simp only [offNorm, if_neg hnx]

theorem offNorm_split {x : ℝ} (hx : 0 < x) (sigma A B : ℝ) (n : ℕ) :
    offNorm sigma x A B n =
      (if n ∈ nearIndices x then offNorm sigma x A B n else 0) + farNorm sigma x A B n := by
  by_cases hn : n ∈ nearIndices x
  · have hf : ¬Far x n := fun hf => ((not_mem_nearIndices_iff hx n).mpr hf) hn
    simp only [if_pos hn, farNorm, if_neg hf, add_zero]
  · have hf := (not_mem_nearIndices_iff hx n).mp hn
    simp only [if_neg hn, farNorm, if_pos hf, zero_add, offNorm_eq_on_far hx sigma A B n hf]

theorem tsum_offNorm_eq_near_add_far {sigma x A B : ℝ} (hs : 1 < sigma) (hx : 0 < x) :
    (∑' n, offNorm sigma x A B n) = nearMass sigma x A B + ∑' n, farNorm sigma x A B n := by
  have hsum : Summable (offNorm sigma x A B) := summable_norm_offDiagonal hs hx
  have hnear : Summable (fun n => if n ∈ nearIndices x then offNorm sigma x A B n else 0) := by
    apply hsum.of_nonneg_of_le
    · intro n
      split_ifs
      · exact norm_nonneg _
      · exact le_refl 0
    · intro n
      split_ifs
      · exact le_refl _
      · exact norm_nonneg _
  have he : (∑' n, if n ∈ nearIndices x then offNorm sigma x A B n else 0) = nearMass sigma x A B := by
    rw [tsum_eq_sum (s := nearIndices x) (fun n hn => if_neg hn)]
    apply Finset.sum_congr rfl
    intro n hn
    exact if_pos hn
  calc
    _ = ∑' n, ((if n ∈ nearIndices x then offNorm sigma x A B n else 0) + farNorm sigma x A B n) :=
      tsum_congr (offNorm_split hx sigma A B)
    _ = _ := by rw [hnear.tsum_add (summable_farNorm hs hx), he]

theorem eventually_tsum_offNorm_le :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ ∀ A B : ℝ, A ≤ B →
      (∑' n, offNorm (abscissa x) x A B n) ≤
        nearMass (abscissa x) x A B + farConstant * x * Real.log x := by
  filter_upwards [eventually_tsum_farNorm_le] with x hx
  refine ⟨hx.1, ?_⟩
  intro A B hAB
  rw [tsum_offNorm_eq_near_add_far (abscissa_gt_one hx.1) (by linarith)]
  exact add_le_add_left (hx.2 A B hAB) _

end HardyNearZeros.LandauRightErrorSplit
end
end

/-! ## HardyNearZeros.LandauRightArithmetic -/
section


/-! The remaining right-edge arithmetic sum is finite and retains the Mangoldt weights. -/
noncomputable section
open Filter
namespace HardyNearZeros.LandauRightArithmetic
open LandauRightVertical LandauRightTail LandauRightErrorSplit LandauCoefficientMass

def arithmeticNearMass (x L : ℝ) : ℝ :=
  (nearIndices x).sum (fun n => if (n : ℝ) = x then 0 else
    ArithmeticFunction.vonMangoldt n * min L (4 * x / |x - (n : ℝ)|))

theorem nearMass_le_weighted {sigma x A B : ℝ} (hx : 0 < x) (hAB : A ≤ B)
    (hs0 : 0 ≤ sigma) (hs2 : sigma ≤ 2) :
    nearMass sigma x A B ≤ 4 * arithmeticNearMass x (B - A) := by
  unfold nearMass arithmeticNearMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hlo, hhi⟩ := (mem_nearIndices hx n).mp hn
  have hn0 : 0 < n := by exact_mod_cast (half_pos hx).trans hlo
  by_cases hnx : (n : ℝ) = x
  · simp only [offNorm, if_pos hnx, norm_zero, mul_zero, le_refl]
  · simp only [offNorm, if_neg hnx]
    have hh := LandauNearKernel.norm_kernelTerm_near_weighted_le hx hAB hs0 hs2 hn0 hnx hlo.le hhi.le
    simpa only [mul_assoc] using hh

theorem eventually_tsum_offNorm_weighted_le :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ ∀ A B : ℝ, A ≤ B →
      (∑' n, offNorm (abscissa x) x A B n) ≤
        4 * arithmeticNearMass x (B - A) + farConstant * x * Real.log x := by
  filter_upwards [eventually_tsum_offNorm_le,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hlog
  refine ⟨hx.1, ?_⟩
  intro A B hAB
  have hs0 : 0 ≤ abscissa x := (by norm_num : (0 : ℝ) ≤ 1).trans (abscissa_gt_one hx.1).le
  have hs2 : abscissa x ≤ 2 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlog
    unfold abscissa
    norm_num only [one_div_one] at hh
    linarith
  exact (hx.2 A B hAB).trans (add_le_add_right (nearMass_le_weighted (by linarith : 0 < x) hAB hs0 hs2) _)

theorem eventually_normalized_error_le :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ ∀ A B : ℝ, A ≤ B →
      ‖normalizedIntegral (abscissa x) x A B +
        (((B - A) / (2 * Real.pi) *
          (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
        (1 / (2 * Real.pi)) *
          (4 * arithmeticNearMass x (B - A) + farConstant * x * Real.log x) := by
  filter_upwards [eventually_tsum_offNorm_weighted_le] with x hx
  refine ⟨hx.1, ?_⟩
  intro A B hAB
  exact (normalized_error_le (abscissa_gt_one hx.1) (by linarith : 0 < x)).trans
    (mul_le_mul_of_nonneg_left (hx.2 A B hAB) (by positivity))

end HardyNearZeros.LandauRightArithmetic
end
end

/-! ## HardyNearZeros.LandauCentralTerm -/
section


/-! Isolate the at-most-one integer within distance 1/2 and its prime-power error. -/
noncomputable section
namespace HardyNearZeros.LandauCentralTerm
open LandauRightErrorSplit LandauRightArithmetic
open HardySupport.PrimePowerDistance

def nearWeight (x L : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) = x then 0 else
    ArithmeticFunction.vonMangoldt n * min L (4 * x / |x - (n : ℝ)|)

def closeIndices (x : ℝ) : Finset ℕ :=
  (nearIndices x).filter (fun n => |x - (n : ℝ)| < 1 / 2)

def regularIndices (x : ℝ) : Finset ℕ :=
  (nearIndices x).filter (fun n => 1 / 2 ≤ |x - (n : ℝ)|)

def closeMass (x L : ℝ) : ℝ := (closeIndices x).sum (nearWeight x L)
def regularMass (x L : ℝ) : ℝ := (regularIndices x).sum (nearWeight x L)

theorem closeIndices_card_le_one (x : ℝ) : (closeIndices x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro m hm n hn
  by_contra hmn
  have hmclose := (Finset.mem_filter.mp hm).2
  have hnclose := (Finset.mem_filter.mp hn).2
  have hmnR : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hmn
  have hsep := rational_integer_separation m 1 n (by norm_num) (by simpa using hmnR)
  simp only [Nat.cast_one, div_one, Real.dist_eq] at hsep
  have ht := abs_sub_le (m : ℝ) x (n : ℝ)
  rw [abs_sub_comm (m : ℝ) x] at ht
  linarith

theorem mangoldt_le_four_log_of_close {x : ℝ} (hx : 1 < x) {n : ℕ}
    (hc : |x - (n : ℝ)| < 1 / 2) : ArithmeticFunction.vonMangoldt n ≤ 4 * Real.log x := by
  have hx0 : 0 < x := by linarith
  by_cases hL : ArithmeticFunction.vonMangoldt n = 0
  · rw [hL]
    exact mul_nonneg (by norm_num) (Real.log_pos hx).le
  have hn0 : n ≠ 0 := by intro he; subst n; simp at hL
  have hn1 : n ≠ 1 := by intro he; subst n; simp at hL
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hx15 : (3 / 2 : ℝ) < x := by linarith [(abs_lt.mp hc).1]
  have hlow : (1 / 3 : ℝ) ≤ Real.log x := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at hh
    exact hh.trans (Real.log_le_log (by norm_num) hx15.le)
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hupper := Real.log_le_log hnR (show (n : ℝ) ≤ 2 * x by linarith [(abs_lt.mp hc).1])
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hupper
  have hh := ArithmeticFunction.vonMangoldt_le_log (n := n)
  linarith

theorem min_four_le {L r : ℝ} (hL : 0 ≤ L) : min L (4 * r) ≤ 4 * min L r := by
  by_cases h : L ≤ r
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    exact min_le_right _ _

theorem nearWeight_close_bound {x L : ℝ} (hx : 1 < x) (hL : 0 ≤ L) {n : ℕ}
    (hc : |x - (n : ℝ)| < 1 / 2) :
    nearWeight x L n ≤ 16 * Real.log x * min L (x / Metric.infDist x (otherPrimePowers x)) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hK : 0 ≤ min L (x / Metric.infDist x (otherPrimePowers x)) :=
    le_min hL (div_nonneg hx0.le (distance_pos x).le)
  by_cases hnx : (n : ℝ) = x
  · simp only [nearWeight, if_pos hnx]
    positivity
  by_cases hnL : ArithmeticFunction.vonMangoldt n = 0
  · simp only [nearWeight, if_neg hnx, hnL, zero_mul]
    positivity
  have hdist := LandauNearKernel.distance_le_of_mangoldt_ne_zero hnL hnx
  have hmin := min_le_min_left L
    (div_le_div_of_nonneg_left (show 0 ≤ 4 * x by positivity) (distance_pos x) hdist)
  have hnK : 0 ≤ min L (4 * x / Metric.infDist x (otherPrimePowers x)) :=
    le_min hL (div_nonneg (by positivity) (distance_pos x).le)
  have hscale : min L (4 * x / Metric.infDist x (otherPrimePowers x)) ≤
      4 * min L (x / Metric.infDist x (otherPrimePowers x)) := by
    simpa only [mul_div_assoc] using min_four_le (r := x / Metric.infDist x (otherPrimePowers x)) hL
  unfold nearWeight
  rw [if_neg hnx]
  calc
    _ ≤ ArithmeticFunction.vonMangoldt n * min L (4 * x / Metric.infDist x (otherPrimePowers x)) :=
      mul_le_mul_of_nonneg_left hmin ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (4 * Real.log x) * min L (4 * x / Metric.infDist x (otherPrimePowers x)) :=
      mul_le_mul_of_nonneg_right (mangoldt_le_four_log_of_close hx hc) hnK
    _ ≤ (4 * Real.log x) * (4 * min L (x / Metric.infDist x (otherPrimePowers x))) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

theorem closeMass_bound {x L : ℝ} (hx : 1 < x) (hL : 0 ≤ L) :
    closeMass x L ≤ 16 * Real.log x * min L (x / Metric.infDist x (otherPrimePowers x)) := by
  let C := 16 * Real.log x * min L (x / Metric.infDist x (otherPrimePowers x))
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos hx).le)
      (le_min hL (div_nonneg (by linarith : 0 ≤ x) (distance_pos x).le))
  calc
    _ ≤ (closeIndices x).sum (fun _ => C) := by
      apply Finset.sum_le_sum
      intro n hn
      exact nearWeight_close_bound hx hL (Finset.mem_filter.mp hn).2
    _ = ((closeIndices x).card : ℝ) * C := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast closeIndices_card_le_one x) hC
    _ = _ := one_mul C

theorem arithmeticNearMass_eq_close_add_regular (x L : ℝ) :
    arithmeticNearMass x L = closeMass x L + regularMass x L := by
  change (nearIndices x).sum (nearWeight x L) = _
  unfold closeMass regularMass closeIndices regularIndices
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hc : |x - (n : ℝ)| < 1 / 2
  · simp only [if_pos hc, if_neg (not_le.mpr hc), add_zero]
  · simp only [if_neg hc, if_pos (le_of_not_gt hc), zero_add]

end HardyNearZeros.LandauCentralTerm
end
end

/-! ## HardyNearZeros.LandauQuantitativeBridge -/
section



/-! The actual rectangle error with the right-edge outer tails bounded explicitly. -/
noncomputable section
open Filter
namespace HardyNearZeros.LandauQuantitativeBridge
open LandauCoefficientMass LandauRightTail LandauRightArithmetic LandauRectangleBridge
open HardySupport.RectangleBoundary (closedRect boundary)

theorem eventually_rectangle_error_le :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ ∀ a A B : ℝ, a ≤ abscissa x → A ≤ B →
      ∀ h1 : (1 : ℂ) ∉ closedRect a (abscissa x) A B,
      (∀ z ∈ boundary a (abscissa x) A B, riemannZeta z ≠ 0) →
      ‖zeroSum x a (abscissa x) A B h1 +
        (((B - A) / (2 * Real.pi) *
          (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
        (1 / (2 * Real.pi)) *
          (4 * arithmeticNearMass x (B - A) + farConstant * x * Real.log x) +
          ‖otherSides x a (abscissa x) A B‖ := by
  filter_upwards [eventually_tsum_offNorm_weighted_le] with x hx
  refine ⟨hx.1, ?_⟩
  intro a A B ha hAB h1 hboundary
  have hh := error_le_right_series_add_otherSides ha hAB (abscissa_gt_one hx.1)
    (by linarith : 0 < x) h1 hboundary
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hx.2 A B hAB) (by positivity)) _)

theorem uniform_rectangle_error_le :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ x a A B : ℝ, X0 ≤ x → a ≤ abscissa x → A ≤ B →
      ∀ h1 : (1 : ℂ) ∉ closedRect a (abscissa x) A B,
      (∀ z ∈ boundary a (abscissa x) A B, riemannZeta z ≠ 0) →
      ‖zeroSum x a (abscissa x) A B h1 +
        (((B - A) / (2 * Real.pi) *
          (if x = (Nat.floor x : ℝ) then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0) : ℝ) : ℂ)‖ ≤
        (1 / (2 * Real.pi)) *
          (4 * arithmeticNearMass x (B - A) + farConstant * x * Real.log x) +
          ‖otherSides x a (abscissa x) A B‖ := by
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp eventually_rectangle_error_le
  refine ⟨max 2 X1, le_max_left _ _, ?_⟩
  intro x a A B hx ha hAB h1 hboundary
  exact (hX1 x ((le_max_right _ _).trans hx)).2 a A B ha hAB h1 hboundary

end HardyNearZeros.LandauQuantitativeBridge
end
end

/-! ## HardyNearZeros.LandauRegularMass -/
section





/-! The regular finite near sum, retaining the sharp double logarithm. -/
noncomputable section

namespace HardyNearZeros.LandauRegularMass
open LandauCentralTerm LandauRightErrorSplit
open HardySupport

def block (x : ℝ) (k : ℕ) : Finset ℕ :=
  (regularIndices x).filter (fun n => DyadicDistance.index |x - (n : ℝ)| = k)

theorem regular_data {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ regularIndices x) :
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
      (1 / 2 : ℝ) ≤ |x - (n : ℝ)| ∧ |x - (n : ℝ)| < x := by
  obtain ⟨hnN, hd⟩ := Finset.mem_filter.1 hn
  obtain ⟨hlo, hhi⟩ := (mem_nearIndices hx n).1 hnN
  exact ⟨hlo.le, hhi.le, hd, abs_lt.2 ⟨by linarith, by linarith⟩⟩

theorem block_data {x : ℝ} (hx : 0 < x) {k n : ℕ} (hn : n ∈ block x k) :
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
      (2 : ℝ) ^ k ≤ 2 * |x - (n : ℝ)| ∧ |x - (n : ℝ)| < (2 : ℝ) ^ k := by
  obtain ⟨hnR, hindex⟩ := Finset.mem_filter.1 hn
  have hd := regular_data hx hnR
  have hb := DyadicDistance.bounds hd.2.2.1
  rw [hindex, pow_succ] at hb
  exact ⟨hd.1, hd.2.1, hb.1, by linarith [hb.2]⟩

theorem block_weight_le {x L : ℝ} (hx : 0 < x) (k : ℕ) :
    ∑ n ∈ block x k, nearWeight x L n ≤
      (∑ n ∈ block x k, ArithmeticFunction.vonMangoldt n) * (8 * x / (2 : ℝ) ^ k) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have hd := block_data hx hn
  have hr0 : 0 < (2 : ℝ) ^ k := by positivity
  have hd0 : 0 < |x - (n : ℝ)| := by linarith [hd.2.2.1]
  have hnx : (n : ℝ) ≠ x := by intro he; simp [he] at hd0
  have hratio : 4 * x / |x - (n : ℝ)| ≤ 8 * x / (2 : ℝ) ^ k := by
    apply (div_le_div_iff₀ hd0 hr0).2
    nlinarith [mul_le_mul_of_nonneg_left hd.2.2.1 hx.le]
  unfold nearWeight
  rw [if_neg hnx]
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hratio)
    ArithmeticFunction.vonMangoldt_nonneg

theorem block_bound {x L C : ℝ} (hx : 0 < x) (hC : 0 ≤ C) (k : ℕ)
    (hmass : ∑ n ∈ block x k, ArithmeticFunction.vonMangoldt n ≤
      C * (2 * (2 : ℝ) ^ k) * Real.log (2 * x) / Real.log (4 * (2 : ℝ) ^ k)) :
    ∑ n ∈ block x k, nearWeight x L n ≤
      (16 * C / Real.log 2) * x * Real.log (2 * x) / ((k : ℝ) + 2) := by
  have hr0 : 0 < (2 : ℝ) ^ k := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (4 * (2 : ℝ) ^ k) = ((k : ℝ) + 2) * Real.log 2 := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hr0.ne', Real.log_pow,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  refine (block_weight_le hx k).trans ?_
  refine (mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ 8 * x / (2 : ℝ) ^ k)).trans_eq ?_
  rw [hlog]
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hr0.ne', hl2.ne', hk]
  <;> ring

theorem exists_dyadic_bound : ∃ D : ℝ, 0 < D ∧ ∀ x L : ℝ, 2 ≤ x →
    regularMass x L ≤ D * x * Real.log (2 * x) *
      (1 + Real.log ((DyadicDistance.index x : ℝ) + 2)) := by
  obtain ⟨C, hC, hmass⟩ := MangoldtIntervalUniform.exists_uniform_constant
  let D := 16 * C / Real.log 2
  have hD : 0 < D := by dsimp [D]; exact div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨D, hD, ?_⟩
  intro x L hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hblock : ∀ k : ℕ, ∑ n ∈ block x k, nearWeight x L n ≤
      D * x * Real.log (2 * x) / ((k : ℝ) + 1) := by
    intro k
    let r : ℝ := (2 : ℝ) ^ k
    let a : ℝ := max (x / 2) (x - r)
    have hr : 1 ≤ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have ha : 0 < a := lt_of_lt_of_le (by linarith : 0 < x / 2) (le_max_left _ _)
    have hI : ∀ n ∈ block x k, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + 2 * r := by
      intro n hn
      have hd := block_data hx0 hn
      have hdabs : -r < x - (n : ℝ) ∧ x - (n : ℝ) < r := abs_lt.1 hd.2.2.2
      refine ⟨max_le hd.1 (by linarith), ?_⟩
      have hxa : x - r ≤ a := le_max_right _ _
      linarith
    have hX : ∀ n ∈ block x k, x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
      intro n hn
      have hd := block_data hx0 hn
      exact ⟨hd.1, hd.2.1⟩
    have hM := hmass x a (2 * r) hx ha (by linarith) (block x k) hI hX
    have he : 2 * (2 * r) = 4 * (2 : ℝ) ^ k := by dsimp [r]; ring
    rw [he] at hM
    have hb := block_bound (L := L) hx0 hC.le k hM
    exact hb.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ D * x * Real.log (2 * x))
      (by positivity : 0 < (k : ℝ) + 1) (by linarith))
  have hmap : ∀ n ∈ regularIndices x,
      DyadicDistance.index |x - (n : ℝ)| ∈ Finset.range (DyadicDistance.index x + 1) := by
    intro n hn
    have hd := regular_data hx0 hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (DyadicDistance.mono hd.2.2.1 hd.2.2.2.le))
  have hsplit : regularMass x L =
      ∑ k ∈ Finset.range (DyadicDistance.index x + 1), ∑ n ∈ block x k, nearWeight x L n :=
    (Finset.sum_fiberwise_of_maps_to hmap (nearWeight x L)).symm
  rw [hsplit]
  calc
    _ ≤ ∑ k ∈ Finset.range (DyadicDistance.index x + 1),
      D * x * Real.log (2 * x) / ((k : ℝ) + 1) := Finset.sum_le_sum (fun k _ => hblock k)
    _ = (D * x * Real.log (2 * x)) *
      ∑ k ∈ Finset.range (DyadicDistance.index x + 1), 1 / ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ (D * x * Real.log (2 * x)) *
      (1 + Real.log (((DyadicDistance.index x + 1 : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (LogarithmicWeights.reciprocal_sum_le _)
        (by positivity)
    _ = _ := by push_cast; congr 3 <;> ring

theorem exists_regular_bound : ∃ C : ℝ, 0 < C ∧ ∀ x L : ℝ, 2 ≤ x →
    regularMass x L ≤ C * x * Real.log (2 * x) * (1 + Real.log (1 + Real.log (2 * x))) := by
  obtain ⟨D, hD, hbound⟩ := exists_dyadic_bound
  refine ⟨2 * D, by positivity, ?_⟩
  intro x L hx
  have hlx : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hidx : (DyadicDistance.index x : ℝ) ≤ 2 * Real.log (2 * x) := by
    have hh := DyadicDistance.index_cast_le (by linarith : (1 / 2 : ℝ) ≤ x)
    rw [Real.logb] at hh
    refine hh.trans ((div_le_iff₀ hl2).2 ?_)
    nlinarith
  have hlog : Real.log ((DyadicDistance.index x : ℝ) + 2) ≤
      Real.log 2 + Real.log (1 + Real.log (2 * x)) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + Real.log (2 * x) ≠ 0)]
    apply Real.log_le_log (by positivity)
    linarith
  have hinner : 0 ≤ Real.log (1 + Real.log (2 * x)) := Real.log_nonneg (by linarith)
  have hlog2le : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hh : 1 + Real.log ((DyadicDistance.index x : ℝ) + 2) ≤
      2 * (1 + Real.log (1 + Real.log (2 * x))) := by linarith
  calc
    _ ≤ D * x * Real.log (2 * x) * (1 + Real.log ((DyadicDistance.index x : ℝ) + 2)) := hbound x L hx
    _ ≤ D * x * Real.log (2 * x) * (2 * (1 + Real.log (1 + Real.log (2 * x)))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end HardyNearZeros.LandauRegularMass
end
end
