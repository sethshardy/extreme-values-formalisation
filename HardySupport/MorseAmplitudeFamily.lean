import HardySupport.LogarithmicMorse
import HardySupport.FiniteSingularityPatch
import Mathlib

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.LogarithmicMorseGlobal -/
section



/-! The logarithmic Morse coordinate is analytic and orientation preserving on
the whole positive half-line, so interior intervals need not be clipped. -/
noncomputable section
namespace HardySupport.LogarithmicMorseGlobal
open Set Filter Topology LogarithmicMorse

theorem entropy_pos {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) : 0 < entropy u := by
  have hi : 1 / u ≠ 1 := by
    intro he
    apply hne
    have hh := (div_eq_iff hu.ne').mp he
    linarith
  have hh := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hu) hi
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hu.ne', Real.log_one, zero_sub] at hh
  have hm := mul_lt_mul_of_pos_left hh hu
  have he : u * (1 / u - 1) = 1 - u := by field_simp <;> ring
  rw [he] at hm
  unfold entropy
  nlinarith

theorem quotient_analyticAt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ quotient u :=
  DividedSlopeBounds.analyticAt_dslope
    (DividedSlopeBounds.analyticAt_dslope (entropy_analyticAt (by norm_num)) (entropy_analyticAt (by norm_num)))
    (DividedSlopeBounds.analyticAt_dslope (entropy_analyticAt (by norm_num)) (entropy_analyticAt hu))

theorem quotient_pos {u : ℝ} (hu : 0 < u) : 0 < quotient u := by
  by_cases he : u = 1
  · subst u; rw [quotient_one]; norm_num
  · have hh := entropy_pos hu he
    rw [factorization] at hh
    exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem rootFactor_pos (u : ℝ) : 0 < rootFactor u := Real.exp_pos _

theorem rootFactor_analyticAt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ rootFactor u := by
  have hq := quotient_pos hu
  exact (analyticAt_const.mul ((analyticAt_const.mul (quotient_analyticAt hu)).log
    (by positivity : 0 < 2 * quotient u))).rexp'

theorem coordinate_analyticAt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ coordinate u :=
  (analyticAt_id.sub analyticAt_const).mul (rootFactor_analyticAt hu)

theorem quadratic_identity {u : ℝ} (hu : 0 < u) : coordinate u ^ 2 = 2 * entropy u := by
  have hr : rootFactor u ^ 2 = 2 * quotient u := by
    unfold rootFactor
    rw [← Real.exp_nat_mul]
    convert Real.exp_log (mul_pos (by norm_num : (0 : ℝ) < 2) (quotient_pos hu)) using 1
    congr 1
    ring
  rw [coordinate, mul_pow, hr, factorization]
  ring

theorem derivative_identity {u : ℝ} (hu : 0 < u) : coordinate u * deriv coordinate u = Real.log u := by
  have he : (fun x : ℝ => coordinate x ^ 2) =ᶠ[𝓝 u] (fun x => 2 * entropy x) := by
    filter_upwards [eventually_gt_nhds hu] with x hx
    exact quadratic_identity hx
  have hd := ((coordinate_analyticAt hu).differentiableAt.hasDerivAt.pow 2).congr_of_eventuallyEq he.symm
  have hh := hd.unique ((entropy_hasDerivAt hu).const_mul 2)
  norm_num at hh
  nlinarith

theorem derivative_pos {u : ℝ} (hu : 0 < u) : 0 < deriv coordinate u := by
  rcases lt_trichotomy u 1 with h | h | h
  · have hc : coordinate u < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr h) (rootFactor_pos u)
    have hl := Real.log_neg hu h
    have hd := derivative_identity hu
    nlinarith
  · subst u; rw [coordinate_hasDerivAt_one.deriv]; norm_num
  · have hc : 0 < coordinate u := mul_pos (sub_pos.mpr h) (rootFactor_pos u)
    have hl := Real.log_pos h
    have hd := derivative_identity hu
    nlinarith

theorem compact_root_lower_bound {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Icc l h, c ≤ rootFactor u := by
  have hc : ContinuousOn rootFactor (Icc l h) :=
    fun u hu => (rootFactor_analyticAt (hl.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlh) hc
  exact ⟨rootFactor u, rootFactor_pos u, hmin⟩

end HardySupport.LogarithmicMorseGlobal
end
end

/-! ## HardySupport.MorseAmplitudeFamily -/
section



/-! Compact uniformity for the actual power/logarithmic stationary amplitude.
The second parameter will be 1/log r, in [0,1] for r >= exp 1. -/
noncomputable section
namespace HardySupport.MorseAmplitudeFamily
open Set
open scoped ContDiff Nat

def family (m : ℕ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  Real.exp ((p.1 - 1 / 2) * Real.log u) * (1 + p.2 * Real.log u) ^ m
def first (m : ℕ) (p : ℝ × ℝ) : ℝ → ℝ := deriv (family m p)
def second (m : ℕ) (p : ℝ × ℝ) : ℝ → ℝ := deriv (first m p)

theorem family_one (m : ℕ) (p : ℝ × ℝ) : family m p 1 = 1 := by simp [family]

theorem family_analyticAt (m : ℕ) (p : ℝ × ℝ) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (family m p) u := by
  exact ((analyticAt_const.mul (analyticAt_log hu)).rexp').mul
    ((analyticAt_const.add (analyticAt_const.mul (analyticAt_log hu))).pow m)

theorem family_joint_smooth (m : ℕ) (p : ℝ × ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ ∞ (Function.uncurry (family m)) (p, u) := by
  have hl : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => Real.log z.2) (p, u) :=
    ContDiffAt.comp (p, u) (Real.contDiffAt_log.mpr hu.ne') contDiffAt_snd
  exact (((contDiffAt_fst.fst.sub contDiffAt_const).mul hl).exp).mul
    ((contDiffAt_const.add (contDiffAt_fst.snd.mul hl)).pow m)

theorem partial_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ → ℝ} {p : P} {u : ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p, u)) :
    ContDiffAt ℝ ∞ (fun z : P × ℝ => deriv (f z.1) z.2) (p, u) := by
  have hj : ContDiffAt ℝ ∞
      (Function.uncurry (fun z : P × ℝ => f z.1)) ((p, u), u) :=
    ContDiffAt.comp ((p, u), u) hf (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd := hj.fderiv (contDiffAt_snd : ContDiffAt ℝ ∞ (fun z : P × ℝ => z.2) (p, u))
    (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  simpa only [fderiv_deriv] using hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem first_joint_smooth (m : ℕ) (p : ℝ × ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ ∞ (Function.uncurry (first m)) (p, u) :=
  partial_smooth (family_joint_smooth m p hu)

theorem second_joint_smooth (m : ℕ) (p : ℝ × ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ ∞ (Function.uncurry (second m)) (p, u) :=
  partial_smooth (first_joint_smooth m p hu)

theorem uniform_derivative_bounds (m : ℕ) : ∃ M : ℝ, 0 < M ∧
    ∀ σ ∈ Icc (0 : ℝ) 2, ∀ ell ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ‖first m (σ, ell) u‖ ≤ M ∧ ‖second m (σ, ell) u‖ ≤ M := by
  let S : Set ((ℝ × ℝ) × ℝ) := (Icc 0 2 ×ˢ Icc 0 1) ×ˢ Icc (1 / 2) (3 / 2)
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × ℝ =>
      ‖first m z.1 z.2‖ + ‖second m z.1 z.2‖) S := by
    intro z hz
    have hu : 0 < z.2 := by have hh := hz.2.1; linarith
    exact ((first_joint_smooth m z.1 hu).continuousAt.norm.add
      (second_joint_smooth m z.1 hu).continuousAt.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro σ hσ ell hell u hu
  have hh := hM ((σ, ell), u) ⟨⟨hσ, hell⟩, hu⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  constructor <;> nlinarith [norm_nonneg (first m (σ, ell) u), norm_nonneg (second m (σ, ell) u), le_max_right (1 : ℝ) M]

theorem normalized_amplitude (m : ℕ) {r u σ : ℝ} (hr : 1 < r) (hu : 0 < u) :
    (r * u) ^ (σ - 1 / 2) * (Real.log (r * u)) ^ m =
      (r ^ (σ - 1 / 2) * (Real.log r) ^ m) * family m (σ, 1 / Real.log r) u := by
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have hl : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  rw [Real.mul_rpow hr0.le hu.le, Real.log_mul hr0.ne' hu.ne']
  unfold family
  dsimp
  have hp : Real.exp ((σ - 1 / 2) * Real.log u) = u ^ (σ - 1 / 2) := by
    rw [Real.rpow_def_of_pos hu]
    congr 1
    ring
  rw [hp]
  have he : Real.log r + Real.log u = Real.log r * (1 + (1 / Real.log r) * Real.log u) := by
    field_simp <;> ring
  rw [he, mul_pow]
  ring

end HardySupport.MorseAmplitudeFamily
end
end
