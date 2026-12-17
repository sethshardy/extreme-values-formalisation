import HardySupport.NonstationaryPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.LogarithmicPhase -/
section


/-!
# The actual logarithmic phases in the paper's right-contour integral

Elementary logarithmic-phase estimates, checked in the Z2 contour continuation.

We prove explicit nonstationary bounds for both amplitudes used at manuscript
lines 335--337. K is the phase scale 2*pi*x/l and D is the amplitude scale 2*pi.
The phase is -t*(log(t/K)-1), equal to -t*log(t/(K*exp(1))) for t,K>0.
The estimates do not import or assume Lemma 3.1, GRH, or a zeta-zero formula.
-/

noncomputable section
open MeasureTheory
namespace HardySupport
namespace OscillatoryIntegral

/-- Negative logarithmic phase, with the stationary point at K. -/
def logPhase (K t : Real) : Real := -t * (Real.log (t / K) - 1)
def logPhaseD1 (K t : Real) : Real := -Real.log (t / K)
def logPhaseD2 (t : Real) : Real := -1 / t

/-- Positive real power in exponential form. -/
def powerAmplitude (D alpha t : Real) : Real :=
  Real.exp (alpha * Real.log (t / D))
def powerAmplitudeD1 (D alpha t : Real) : Real :=
  (alpha / t) * powerAmplitude D alpha t

def logAmplitude (D alpha t : Real) : Real :=
  powerAmplitude D alpha t * Real.log (t / D)
def logAmplitudeD1 (D alpha t : Real) : Real :=
  (powerAmplitude D alpha t / t) * (alpha * Real.log (t / D) + 1)

theorem hasDerivAt_log_div {K t : Real} (hK : 0 < K) (ht : 0 < t) :
    HasDerivAt (fun u : Real => Real.log (u / K)) (1 / t) t := by
  convert ((hasDerivAt_id t).div_const K).log (ne_of_gt (div_pos ht hK)) using 1 <;>
    field_simp [ne_of_gt hK, ne_of_gt ht] <;> rfl

theorem hasDerivAt_logPhase {K t : Real} (hK : 0 < K) (ht : 0 < t) :
    HasDerivAt (logPhase K) (logPhaseD1 K t) t := by
  have h := (hasDerivAt_id t).neg.mul ((hasDerivAt_log_div hK ht).sub_const 1)
  convert h using 1 <;> dsimp [logPhase, logPhaseD1] <;>
    field_simp [ne_of_gt ht] <;> ring

theorem hasDerivAt_logPhaseD1 {K t : Real} (hK : 0 < K) (ht : 0 < t) :
    HasDerivAt (logPhaseD1 K) (logPhaseD2 t) t := by
  simpa [logPhaseD1, logPhaseD2, neg_div] using (hasDerivAt_log_div hK ht).neg

theorem hasDerivAt_powerAmplitude {D t : Real} (hD : 0 < D) (ht : 0 < t)
    (alpha : Real) :
    HasDerivAt (powerAmplitude D alpha) (powerAmplitudeD1 D alpha t) t := by
  have h := ((hasDerivAt_log_div hD ht).const_mul alpha).exp
  convert h using 1 <;> dsimp [powerAmplitude, powerAmplitudeD1] <;> ring

theorem hasDerivAt_logAmplitude {D t : Real} (hD : 0 < D) (ht : 0 < t)
    (alpha : Real) :
    HasDerivAt (logAmplitude D alpha) (logAmplitudeD1 D alpha t) t := by
  have h := (hasDerivAt_powerAmplitude hD ht alpha).mul (hasDerivAt_log_div hD ht)
  convert h using 1 <;>
    dsimp [logAmplitude, logAmplitudeD1, powerAmplitudeD1] <;> ring

theorem powerAmplitude_eq_rpow {D t : Real} (hD : 0 < D) (ht : 0 < t)
    (alpha : Real) : powerAmplitude D alpha t = (t / D) ^ alpha := by
  rw [Real.rpow_def_of_pos (div_pos ht hD)]
  simp [powerAmplitude, mul_comm]

theorem logPhase_eq_log_exp {K t : Real} (hK : 0 < K) (ht : 0 < t) :
    logPhase K t = -t * Real.log (t / (K * Real.exp 1)) := by
  unfold logPhase
  rw [Real.log_div ht.ne' hK.ne']
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt (mul_pos hK (Real.exp_pos 1))),
    Real.log_mul (ne_of_gt hK) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  ring

theorem log_div_mono {a t D : Real} (ha : 0 < a) (hat : a <= t)
    (hD : 0 < D) : Real.log (a / D) <= Real.log (t / D) := by
  apply Real.log_le_log (div_pos ha hD)
  exact div_le_div_of_nonneg_right hat hD.le

/-- First derivative test for the power amplitude; the conclusion is uniform
in the upper endpoint b. The condition log(a/K)>0 excludes the stationary point. -/
theorem logPhase_power_bound
    {a b K D alpha : Real} (ha : 0 < a) (hab : a <= b)
    (hK : 0 < K) (hD : 0 < D) (halpha : alpha <= 0)
    (hgap : 0 < Real.log (a / K)) :
    norm (∫ t in a..b, (powerAmplitude D alpha t : Complex) * wave (logPhase K) t)
      <= 2 * powerAmplitude D alpha a / Real.log (a / K) := by
  have ht : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hF := fun t ht' => hasDerivAt_logPhase hK (ht t ht')
  have hF' := fun t ht' => hasDerivAt_logPhaseD1 hK (ht t ht')
  have hG := fun t ht' => hasDerivAt_powerAmplitude hD (ht t ht') alpha
  have hcG : ContinuousOn (powerAmplitude D alpha) (Set.Icc a b) :=
    fun t ht' => (hG t ht').continuousAt.continuousWithinAt
  have hcF'' : ContinuousOn logPhaseD2 (Set.Icc a b) := by
    exact continuousOn_const.div continuousOn_id (fun t ht' => ne_of_gt (ht t ht'))
  have hcG' : ContinuousOn (powerAmplitudeD1 D alpha) (Set.Icc a b) := by
    exact (continuousOn_const.div continuousOn_id
      (fun t ht' => ne_of_gt (ht t ht'))).mul hcG
  have hphase : ∀ t ∈ Set.Icc a b, logPhaseD1 K t < 0 := by
    intro t ht'
    exact neg_neg_of_pos (lt_of_lt_of_le hgap (log_div_mono ha ht'.1 hK))
  have hcurve : ∀ t ∈ Set.Icc a b, logPhaseD2 t <= 0 := by
    intro t ht'
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (ht t ht').le
  have hamp : ∀ t ∈ Set.Icc a b, 0 <= powerAmplitude D alpha t :=
    fun t _ => (Real.exp_pos _).le
  have hdec : ∀ t ∈ Set.Icc a b, powerAmplitudeD1 D alpha t <= 0 := by
    intro t ht'
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg halpha (ht t ht').le) (hamp t ht')
  simpa only [logPhaseD1, neg_neg] using
    negative_phase_decreasing_amplitude hab (logPhase K) (logPhaseD1 K)
      logPhaseD2 (powerAmplitude D alpha) (powerAmplitudeD1 D alpha)
      hF hF' hG hcF'' hcG' hphase hcurve hamp hdec

/-- The logarithm-weighted amplitude is decreasing once log(a/D)>=2 and
alpha<=-1/2. These are explicit sufficient conditions, not hidden assumptions. -/
theorem logPhase_log_bound
    {a b K D alpha : Real} (ha : 0 < a) (hab : a <= b)
    (hK : 0 < K) (hD : 0 < D) (halpha : alpha <= -(1 / 2 : Real))
    (hlog : 2 <= Real.log (a / D)) (hgap : 0 < Real.log (a / K)) :
    norm (∫ t in a..b, (logAmplitude D alpha t : Complex) * wave (logPhase K) t)
      <= 2 * logAmplitude D alpha a / Real.log (a / K) := by
  have ht : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hlogt : ∀ t ∈ Set.Icc a b, 2 <= Real.log (t / D) :=
    fun t ht' => hlog.trans (log_div_mono ha ht'.1 hD)
  have hF := fun t ht' => hasDerivAt_logPhase hK (ht t ht')
  have hF' := fun t ht' => hasDerivAt_logPhaseD1 hK (ht t ht')
  have hG := fun t ht' => hasDerivAt_logAmplitude hD (ht t ht') alpha
  have hcA : ContinuousOn (powerAmplitude D alpha) (Set.Icc a b) :=
    fun t ht' => (hasDerivAt_powerAmplitude hD (ht t ht') alpha).continuousAt.continuousWithinAt
  have hcLog : ContinuousOn (fun t => Real.log (t / D)) (Set.Icc a b) :=
    fun t ht' => (hasDerivAt_log_div hD (ht t ht')).continuousAt.continuousWithinAt
  have hcF'' : ContinuousOn logPhaseD2 (Set.Icc a b) := by
    exact continuousOn_const.div continuousOn_id (fun t ht' => ne_of_gt (ht t ht'))
  have hcG' : ContinuousOn (logAmplitudeD1 D alpha) (Set.Icc a b) := by
    exact (hcA.div continuousOn_id (fun t ht' => ne_of_gt (ht t ht'))).mul
      ((continuousOn_const.mul hcLog).add continuousOn_const)
  have hphase : ∀ t ∈ Set.Icc a b, logPhaseD1 K t < 0 := by
    intro t ht'
    exact neg_neg_of_pos (lt_of_lt_of_le hgap (log_div_mono ha ht'.1 hK))
  have hcurve : ∀ t ∈ Set.Icc a b, logPhaseD2 t <= 0 := by
    intro t ht'
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (ht t ht').le
  have hamp : ∀ t ∈ Set.Icc a b, 0 <= logAmplitude D alpha t := by
    intro t ht'
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hlogt t ht'])
  have hdec : ∀ t ∈ Set.Icc a b, logAmplitudeD1 D alpha t <= 0 := by
    intro t ht'
    apply mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (Real.exp_pos _).le (ht t ht').le)
    have hmul := mul_le_mul_of_nonneg_right halpha
      (show 0 <= Real.log (t / D) by linarith [hlogt t ht'])
    nlinarith [hlogt t ht']
  simpa only [logPhaseD1, neg_neg] using
    negative_phase_decreasing_amplitude hab (logPhase K) (logPhaseD1 K)
      logPhaseD2 (logAmplitude D alpha) (logAmplitudeD1 D alpha)
      hF hF' hG hcF'' hcG' hphase hcurve hamp hdec

end OscillatoryIntegral
end HardySupport
end
end

/-! ## HardySupport.LogarithmicMorse -/
section



/-! An exact analytic quadratic coordinate at the logarithmic stationary point.
The removable quotients are constructed by Mathlib's analytic divided slopes. -/
noncomputable section
namespace HardySupport.LogarithmicMorse
open Real Set Filter Topology

def entropy (u : ℝ) : ℝ := u * Real.log u - u + 1
def firstSlope : ℝ → ℝ := dslope entropy 1
def quotient : ℝ → ℝ := dslope firstSlope 1
def rootFactor (u : ℝ) : ℝ := Real.exp ((1 / 2) * Real.log (2 * quotient u))
def coordinate (u : ℝ) : ℝ := (u - 1) * rootFactor u

theorem entropy_one : entropy 1 = 0 := by simp [entropy]

theorem entropy_hasDerivAt {u : ℝ} (hu : 0 < u) : HasDerivAt entropy (Real.log u) u := by
  have hh := (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id u)).add_const 1
  convert hh using 1
  dsimp
  field_simp <;> ring

theorem entropy_analyticAt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ entropy u := by
  exact ((analyticAt_id.mul (analyticAt_log hu)).sub analyticAt_id).add analyticAt_const

theorem firstSlope_one : firstSlope 1 = 0 := by
  rw [firstSlope, dslope_same, (entropy_hasDerivAt (by norm_num : (0 : ℝ) < 1)).deriv, Real.log_one]

theorem factorization (u : ℝ) : entropy u = (u - 1) ^ 2 * quotient u := by
  have h1 : (u - 1) * firstSlope u = entropy u := by
    simpa only [firstSlope, smul_eq_mul, entropy_one, sub_zero] using sub_smul_dslope entropy 1 u
  have h2 : (u - 1) * quotient u = firstSlope u := by
    simpa only [quotient, smul_eq_mul, firstSlope_one, sub_zero] using sub_smul_dslope firstSlope 1 u
  rw [← h1, ← h2]
  ring

theorem quotient_analyticAt_one : AnalyticAt ℝ quotient 1 := by
  obtain ⟨p, hp⟩ := entropy_analyticAt (by norm_num : (0 : ℝ) < 1)
  exact ⟨p.fslope.fslope, hp.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope⟩

theorem derivative_identity :
    ∀ᶠ u : ℝ in 𝓝 1, Real.log u = 2 * (u - 1) * quotient u + (u - 1) ^ 2 * deriv quotient u := by
  filter_upwards [quotient_analyticAt_one.eventually_analyticAt,
    eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with u hq hu
  have hh := (((hasDerivAt_id u).sub_const 1).pow 2).mul hq.differentiableAt.hasDerivAt
  have hd : HasDerivAt entropy (2 * (u - 1) * quotient u + (u - 1) ^ 2 * deriv quotient u) u := by
    convert hh using 1
    · funext x
      exact factorization x
    · simp [id_eq, Pi.pow_apply]
  exact (entropy_hasDerivAt hu).unique hd

theorem quotient_one : quotient 1 = 1 / 2 := by
  have hq := quotient_analyticAt_one
  have hd := hq.differentiableAt.hasDerivAt
  have hdd := hq.deriv.differentiableAt.hasDerivAt
  have hlin := (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hh := ((hlin.const_mul 2).mul hd).add ((hlin.pow 2).mul hdd)
  have hpoly : HasDerivAt
      (fun u : ℝ => 2 * (u - 1) * quotient u + (u - 1) ^ 2 * deriv quotient u)
      (2 * quotient 1) 1 := by simpa using hh
  have hEq : Real.log =ᶠ[𝓝 (1 : ℝ)]
      (fun u => 2 * (u - 1) * quotient u + (u - 1) ^ 2 * deriv quotient u) := derivative_identity
  have hlog := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).congr_of_eventuallyEq hEq.symm
  have he := hpoly.unique hlog
  norm_num at he
  linarith

theorem rootFactor_one : rootFactor 1 = 1 := by simp [rootFactor, quotient_one]

theorem rootFactor_analyticAt_one : AnalyticAt ℝ rootFactor 1 := by
  unfold rootFactor
  apply AnalyticAt.rexp'
  apply AnalyticAt.mul analyticAt_const
  apply AnalyticAt.log
  · exact analyticAt_const.mul quotient_analyticAt_one
  · rw [quotient_one]
    norm_num

theorem coordinate_analyticAt_one : AnalyticAt ℝ coordinate 1 :=
  (analyticAt_id.sub analyticAt_const).mul rootFactor_analyticAt_one

theorem coordinate_one : coordinate 1 = 0 := by simp [coordinate]

theorem coordinate_hasDerivAt_one : HasDerivAt coordinate 1 1 := by
  have hh := ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul rootFactor_analyticAt_one.differentiableAt.hasDerivAt
  simpa only [id_eq, sub_self, mul_zero, zero_mul, add_zero, one_mul, rootFactor_one] using hh

theorem quadratic_identity : ∀ᶠ u : ℝ in 𝓝 1, (coordinate u) ^ 2 = 2 * entropy u := by
  have hpos : ∀ᶠ u : ℝ in 𝓝 1, 0 < 2 * quotient u := by
    have hc : ContinuousAt (fun u : ℝ => 2 * quotient u) 1 :=
      continuousAt_const.mul quotient_analyticAt_one.continuousAt
    exact hc.eventually (eventually_gt_nhds (by rw [quotient_one]; norm_num : (0 : ℝ) < 2 * quotient 1))
  filter_upwards [hpos] with u hu
  have hr : (rootFactor u) ^ 2 = 2 * quotient u := by
    unfold rootFactor
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hu using 1
    congr 1
    ring
  rw [coordinate, mul_pow, hr, factorization]
  ring

theorem phase_normal_form {K : ℝ} (hK : 0 < K) :
    ∀ᶠ u : ℝ in 𝓝 1, OscillatoryIntegral.logPhase K (K * u) =
      K - (K / 2) * (coordinate u) ^ 2 := by
  filter_upwards [quadratic_identity] with u hu
  unfold OscillatoryIntegral.logPhase
  rw [mul_div_cancel_left₀ u hK.ne', hu]
  unfold entropy
  ring

theorem local_coordinate : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ u ∈ Icc (1 - δ) (1 + δ),
      0 < u ∧ AnalyticAt ℝ coordinate u ∧ 0 < deriv coordinate u ∧
        (coordinate u) ^ 2 = 2 * entropy u := by
  have hd : ContinuousAt (deriv coordinate) 1 := coordinate_analyticAt_one.deriv.continuousAt
  have hdpos : ∀ᶠ u : ℝ in 𝓝 1, 0 < deriv coordinate u :=
    hd.eventually (eventually_gt_nhds (by rw [coordinate_hasDerivAt_one.deriv]; norm_num : (0 : ℝ) < deriv coordinate 1))
  have he : ∀ᶠ u : ℝ in 𝓝 1, 0 < u ∧ AnalyticAt ℝ coordinate u ∧
      0 < deriv coordinate u ∧ (coordinate u) ^ 2 = 2 * entropy u := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1),
      coordinate_analyticAt_one.eventually_analyticAt, hdpos, quadratic_identity] with u hu ha hd hq
    exact ⟨hu, ha, hd, hq⟩
  obtain ⟨ε, hε, heε⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min (ε / 2) (1 / 2), by positivity, min_le_right _ _, ?_⟩
  intro u hu
  apply heε
  rw [Real.dist_eq]
  have hh : |u - 1| ≤ min (ε / 2) (1 / 2) := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact hh.trans_lt (by linarith [min_le_left (ε / 2) (1 / 2)])

end HardySupport.LogarithmicMorse
end
end
