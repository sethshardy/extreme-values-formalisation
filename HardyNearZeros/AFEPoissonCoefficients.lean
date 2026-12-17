import HardyNearZeros.PntZetaContinuation
import HardyNearZeros.PaperStatements
import HardySupport.BernoulliIntegrationByParts
import HardySupport.SecondDerivativeTest
import HardySupport.GammaWeierstrass
import HardySupport.ShiftedReciprocalTail

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.AFEEulerFourier -/
section




/-! Exact Euler--Maclaurin/Fourier remainder for the actual continued zeta
function. This identity does not assume or prove the final C08 error bound. -/
noncomputable section
namespace HardyNearZeros.AFEEulerFourier
open Set Filter MeasureTheory Topology Complex HardySupport.PeriodicBernoulli

def secondRemainder (s : ℂ) (a : ℝ) : ℂ :=
  ∫ u in Ioi a, (second u : ℂ) * (u : ℂ) ^ (-(s + 2))

theorem power_tendsto_zero {r : ℂ} (hr : r.re < 0) :
    Tendsto (fun u : ℝ => (u : ℂ) ^ r) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh : Tendsto (fun u : ℝ => u ^ r.re) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hr))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (Complex.norm_cpow_eq_rpow_re_of_pos hu r).symm

theorem power_integrable {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-(s + k))) (Ioi a) := by
  apply (integrableOn_Ioi_cpow_iff ha).mpr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re]
  linarith

theorem first_integral {s : ℂ} (hs : 0 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    (∫ u in Ioi (N : ℝ), (first u : ℂ) * (u : ℂ) ^ (-(s + 1))) =
      -(1 / 12 : ℂ) * (N : ℂ) ^ (-(s + 1)) +
        (s + 1) / 2 * secondRemainder s N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ (-(s + 1))
  let g' : ℝ → ℂ := fun u => -(s + 1) * (u : ℂ) ^ (-(s + 2))
  have hc : ContinuousOn g (Ici (N : ℝ)) :=
    Complex.continuous_ofReal.continuousOn.cpow_const
      (fun u hu => Complex.ofReal_mem_slitPlane.mpr (hN0.trans_le hu))
  have hd : ∀ u ∈ Ioi (N : ℝ), HasDerivWithinAt g (g' u) (Ioi u) u := by
    intro u hu
    have hr : -(s + 1) ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.zero_re] at hh
      linarith
    have hh := hasDerivAt_ofReal_cpow_const (hN0.trans hu).ne' hr
    have he : -(s + 1) - 1 = -(s + 2) := by ring
    simpa only [g, g', he] using hh.hasDerivWithinAt (s := Ioi u)
  have hg : IntegrableOn g (Ioi (N : ℝ)) := by
    simpa only [g, Nat.cast_one] using power_integrable hs hN0 1 (by omega)
  have hg' : IntegrableOn g' (Ioi (N : ℝ)) :=
    (power_integrable hs hN0 2 (by omega)).const_mul (-(s + 1))
  have hlim : Tendsto g atTop (𝓝 0) := power_tendsto_zero (by simp; linarith)
  have hh := HardySupport.BernoulliIntegrationByParts.half_line g g' hc hd hg hg' hlim
  have hval : second (N : ℝ) = 1 / 6 := by
    simpa only [Int.cast_natCast] using second_int (N : ℤ)
  have hint : (∫ u in Ioi (N : ℝ), (second u : ℂ) * g' u) =
      -(s + 1) * secondRemainder s N := by
    unfold g' secondRemainder
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by ring)
  rw [hint, hval] at hh
  dsimp only [g] at hh
  norm_cast at hh
  convert hh using 1 <;> push_cast <;> ring

theorem natural_cutoff_formula {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    riemannZeta s = (∑ n ∈ positiveIntegersUpTo (N : ℝ), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 +
      s / 12 * (N : ℂ) ^ (-(s + 1)) - s * (s + 1) / 2 * secondRemainder s N := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hsum : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ positiveIntegersUpTo (N : ℝ), 1 / (n : ℂ) ^ s := by
    have he : Finset.range (N + 1) = insert 0 (positiveIntegersUpTo (N : ℝ)) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, positiveIntegersUpTo,
        Nat.floor_natCast, Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert (by simp [positiveIntegersUpTo])]
    simp [Complex.zero_cpow hs0]
  have hz := PntZetaSummation.Zeta0EqZeta (N := N) (by omega) hs hs1
  rw [PntZetaSummation.riemannZeta0_apply, hsum] at hz
  have hi : (∫ u in Ioi (N : ℝ), ((⌊u⌋ : ℂ) + 1 / 2 - u) * (u : ℂ) ^ (-(s + 1))) =
      -(∫ u in Ioi (N : ℝ), (first u : ℂ) * (u : ℂ) ^ (-(s + 1))) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by
      dsimp only
      unfold first Int.fract
      push_cast
      ring)
  have hp : (-(N : ℂ) ^ (1 - s)) / (1 - s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, neg_div_neg_eq]
  rw [hi, first_integral hs N hN, hp] at hz
  linear_combination -hz

theorem remainder_fourier {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    secondRemainder s a = ∑' n : ℤ, coefficient n *
      ∫ u in Ioi a, wave n u * (u : ℂ) ^ (-(s + 2)) :=
  HardySupport.BernoulliFourierIntegral.integral_fourier (power_integrable hs ha 2 (by omega))

theorem summable_remainder_fourier {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => coefficient n *
      ∫ u in Ioi a, wave n u * (u : ℂ) ^ (-(s + 2))) :=
  HardySupport.BernoulliFourierIntegral.summable_integral (power_integrable hs ha 2 (by omega))

end HardyNearZeros.AFEEulerFourier
end
end

/-! ## HardyNearZeros.AFEOscillatoryTails -/
section



/-! Conditional oscillatory tails defined through an absolutely convergent
integration-by-parts remainder. No nonintegrable Bochner integral is used. -/
noncomputable section
namespace HardyNearZeros.AFEOscillatoryTails
open Set Filter MeasureTheory Topology Complex
open HardySupport.OscillatoryIntegral
open HardySupport.AFEOscillatoryPhases

def modulation (ω u : ℝ) : ℂ := wave (fun v => ω * v) u
def kernel (s : ℂ) (ω u : ℝ) : ℂ := (u : ℂ) ^ (-s) * modulation ω u
def tail (s : ℂ) (ω a : ℝ) : ℂ :=
  -kernel s ω a / (Complex.I * (ω : ℂ)) + s / (Complex.I * (ω : ℂ)) *
    ∫ u in Ioi a, kernel (s + 1) ω u

theorem modulation_eq (ω u : ℝ) : modulation ω u = Complex.exp (Complex.I * (ω : ℂ) * u) := by
  simp only [modulation, wave, Complex.ofReal_mul, mul_assoc]

theorem norm_modulation (ω u : ℝ) : ‖modulation ω u‖ = 1 := norm_wave _ _

theorem modulation_derivative (ω u : ℝ) :
    HasDerivAt (modulation ω) ((Complex.I * (ω : ℂ)) * modulation ω u) u := by
  simpa only [modulation, mul_one] using hasDerivAt_wave ((hasDerivAt_id u).const_mul ω)

theorem kernel_integrable {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    IntegrableOn (kernel s ω) (Ioi a) := by
  have hp : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi a) :=
    (integrableOn_Ioi_cpow_iff ha).mpr (by simpa only [Complex.neg_re] using neg_lt_neg hs)
  have hm : Continuous (modulation ω) := by unfold modulation wave; fun_prop
  simpa only [kernel, mul_comm] using hp.bdd_mul hm.aestronglyMeasurable
    ⟨1, fun u => (norm_modulation ω u).le⟩

theorem kernel_tendsto_zero {s : ℂ} (hs : 0 < s.re) (ω : ℝ) :
    Tendsto (kernel s ω) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := (AFEEulerFourier.power_tendsto_zero (r := -s) (by simpa)).norm
  simpa only [kernel, norm_mul, norm_modulation, mul_one, norm_zero] using hh

theorem finite_parts {s : ℂ} (hs : 0 < s.re) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ω : ℝ) :
    (Complex.I * (ω : ℂ)) * (∫ u in a..b, kernel s ω u) =
      kernel s ω b - kernel s ω a + s * ∫ u in a..b, kernel (s + 1) ω u := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hu : ∀ u ∈ uIcc a b, 0 < u := fun u hu => ha.trans_le (by simpa only [min_eq_left hab] using hu.1)
  have hp (q : ℂ) : ContinuousOn (fun u : ℝ => (u : ℂ) ^ q) (uIcc a b) :=
    Complex.continuous_ofReal.continuousOn.cpow_const
      (fun u hu' => Complex.ofReal_mem_slitPlane.mpr (hu u hu'))
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s))
      (-s * (u : ℂ) ^ (-(s + 1))) u := by
    intro u hu'
    have he : -s - 1 = -(s + 1) := by ring
    simpa only [he] using hasDerivAt_ofReal_cpow_const (hu u hu').ne' (neg_ne_zero.mpr hs0)
  have hm : Continuous (modulation ω) := by unfold modulation wave; fun_prop
  have hU' : IntervalIntegrable (fun u : ℝ => -s * (u : ℂ) ^ (-(s + 1))) volume a b :=
    (continuousOn_const.mul (hp (-(s + 1)))).intervalIntegrable
  have hV' : IntervalIntegrable (fun u => (Complex.I * (ω : ℂ)) * modulation ω u) volume a b :=
    (continuous_const.mul hm).intervalIntegrable a b
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun u _ => modulation_derivative ω u) hU' hV'
  have hl : (∫ u in a..b, (u : ℂ) ^ (-s) * ((Complex.I * (ω : ℂ)) * modulation ω u)) =
      (Complex.I * (ω : ℂ)) * ∫ u in a..b, kernel s ω u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [kernel]
    ring
  have hr : (∫ u in a..b, (-s * (u : ℂ) ^ (-(s + 1))) * modulation ω u) =
      -s * ∫ u in a..b, kernel (s + 1) ω u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [kernel]
    ring
  rw [hl, hr] at hh
  change _ = kernel s ω b - kernel s ω a - _ at hh
  linear_combination hh

theorem tail_limit {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a)
    {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun B : ℝ => ∫ u in a..B, kernel s ω u) atTop (𝓝 (tail s ω a)) := by
  have hD : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hi := intervalIntegral_tendsto_integral_Ioi a
    (kernel_integrable (s := s + 1) (by simpa) ha ω) tendsto_id
  have he : (fun B : ℝ => ∫ u in a..B, kernel s ω u) =ᶠ[atTop]
      (fun B => kernel s ω B / (Complex.I * (ω : ℂ)) - kernel s ω a / (Complex.I * (ω : ℂ)) +
        s / (Complex.I * (ω : ℂ)) * ∫ u in a..B, kernel (s + 1) ω u) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    have hh := finite_parts hs ha hB ω
    calc
      _ = (kernel s ω B - kernel s ω a + s * ∫ u in a..B, kernel (s + 1) ω u) /
          (Complex.I * (ω : ℂ)) := (eq_div_iff hD).mpr (by rw [mul_comm]; exact hh)
      _ = _ := by rw [add_div, sub_div]; ring
  have hh := (((kernel_tendsto_zero hs ω).div_const (Complex.I * (ω : ℂ))).sub_const
    (kernel s ω a / (Complex.I * (ω : ℂ)))).add (hi.const_mul (s / (Complex.I * (ω : ℂ))))
  simpa only [zero_div, zero_sub, neg_div, tail] using hh.congr' he.symm

theorem tail_eq_integral {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a)
    {ω : ℝ} (hω : ω ≠ 0) : tail s ω a = ∫ u in Ioi a, kernel s ω u :=
  tendsto_nhds_unique (tail_limit (by linarith) ha hω)
    (intervalIntegral_tendsto_integral_Ioi a (kernel_integrable hs ha ω) tendsto_id)

theorem kernel_phase (σ t ω : ℝ) {u : ℝ} (hu : 0 < u) :
    kernel ((σ : ℂ) + (t : ℂ) * Complex.I) ω u =
      (amplitude σ u : ℂ) * wave (phase t ω) u := by
  rw [kernel, modulation_eq]
  exact cpow_wave σ t ω hu

theorem positive_tail {a σ t ω : ℝ} (ha : 0 < a) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hgap : t / a < ω) :
    ‖tail ((σ : ℂ) + (t : ℂ) * Complex.I) ω a‖ ≤ 2 * a ^ (-σ) / (ω - t / a) := by
  have hω : 0 < ω := (div_nonneg ht ha.le).trans_lt hgap
  have hh := (tail_limit (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa) ha hω.ne').norm
  apply le_of_tendsto hh
  filter_upwards [eventually_ge_atTop a] with B hB
  have he : (∫ u in a..B, kernel ((σ : ℂ) + (t : ℂ) * Complex.I) ω u) =
      ∫ u in a..B, (amplitude σ u : ℂ) * wave (phase t ω) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact kernel_phase σ t ω (ha.trans_le (by simpa only [min_eq_left hB] using hu.1))
  rw [he]
  exact positive_frequency ha hB ht hσ.le hgap

theorem negative_tail {a σ t β : ℝ} (ha : 0 < a) (hσ : 1 ≤ σ) (ht : 0 ≤ t) (hβ : 0 < β) :
    ‖tail ((σ : ℂ) + (t : ℂ) * Complex.I) (-β) a‖ ≤ 2 * a ^ (1 - σ) / (β * a + t) := by
  have hh := (tail_limit (s := (σ : ℂ) + (t : ℂ) * Complex.I)
    (by simp; linarith) ha (neg_ne_zero.mpr hβ.ne')).norm
  apply le_of_tendsto hh
  filter_upwards [eventually_ge_atTop a] with B hB
  have he : (∫ u in a..B, kernel ((σ : ℂ) + (t : ℂ) * Complex.I) (-β) u) =
      ∫ u in a..B, (amplitude σ u : ℂ) * wave (phase t (-β)) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact kernel_phase σ t (-β) (ha.trans_le (by simpa only [min_eq_left hB] using hu.1))
  rw [he]
  exact negative_frequency ha hB ht hβ hσ

end HardyNearZeros.AFEOscillatoryTails
end
end

/-! ## HardyNearZeros.AFEAbelKernels -/
section



/-! Positive damping for the actual C08 kernels. Dominated convergence is
used only on domains where the undamped power is absolutely integrable. -/
noncomputable section
namespace HardyNearZeros.AFEAbelKernels
open Complex Set Filter MeasureTheory Topology HardySupport.ComplexGammaLaplace
open AFEOscillatoryTails

def rate (ω : ℝ) (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * ω
def damped (s r : ℂ) (u : ℝ) : ℂ := integrand (1 - s) r u

theorem rate_re (ω : ℝ) (n : ℕ) : (rate ω n).re = 1 / ((n : ℝ) + 1) := by
  change 1 / ((n : ℝ) + 1) - (Complex.I * (ω : ℂ)).re = _
  simp

theorem rate_positive (ω : ℝ) (n : ℕ) : 0 < (rate ω n).re := by rw [rate_re]; positivity

theorem rate_limit (ω : ℝ) : Tendsto (rate ω) atTop (𝓝 (-Complex.I * (ω : ℂ))) := by
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [rate, Complex.ofReal_zero, zero_sub, neg_mul] using hh.sub_const (Complex.I * (ω : ℂ))

theorem damped_zero_rate (s : ℂ) (ω u : ℝ) :
    damped s (-Complex.I * (ω : ℂ)) u = kernel s ω u := by
  simp only [damped, integrand, show 1 - s - 1 = -s by ring, neg_mul, neg_neg,
    kernel, modulation_eq]

theorem damped_continuousOn (s r : ℂ) : ContinuousOn (damped s r) (Ioi (0 : ℝ)) := by
  unfold damped integrand
  exact (continuous_ofReal.continuousOn.cpow_const
    (fun u hu => ofReal_mem_slitPlane.mpr hu)).mul (by fun_prop)

theorem norm_damped (s r : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖damped s r u‖ = u ^ (-s.re) * Real.exp (-r.re * u) := by
  rw [damped, norm_integrand _ _ hu]
  congr 2
  simp

theorem damped_bound (s : ℂ) {r : ℂ} (hr : 0 ≤ r.re) {u : ℝ} (hu : 0 < u) :
    ‖damped s r u‖ ≤ ‖(u : ℂ) ^ (-s)‖ := by
  rw [norm_damped _ _ hu, norm_cpow_eq_rpow_re_of_pos hu, neg_re]
  have he : Real.exp (-r.re * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hu.le _)

theorem damped_rate_limit (s : ℂ) (ω u : ℝ) :
    Tendsto (fun n : ℕ => damped s (rate ω n) u) atTop (𝓝 (kernel s ω u)) := by
  have hc : Continuous (fun r : ℂ => damped s r u) := by unfold damped integrand; fun_prop
  simpa only [damped_zero_rate] using hc.continuousAt.tendsto.comp (rate_limit ω)

theorem damped_integrable {s r : ℂ} (hs : s.re < 1) (hr : 0 < r.re) :
    IntegrableOn (damped s r) (Ioi (0 : ℝ)) :=
  integrand_integrable (by simpa using sub_pos.mpr hs) hr

theorem dominated_limit {s : ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : S ⊆ Ioi 0) (hi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) S) (ω : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in S, damped s (rate ω n) u) atTop
      (𝓝 (∫ u in S, kernel s ω u)) := by
  apply tendsto_integral_of_dominated_convergence (fun u : ℝ => ‖(u : ℂ) ^ (-s)‖)
  · intro n
    exact ((damped_continuousOn s (rate ω n)).mono hpos).aestronglyMeasurable hS
  · exact hi.norm
  · intro n
    filter_upwards [self_mem_ae_restrict hS] with u hu
    exact damped_bound s (rate_positive ω n).le (hpos hu)
  · exact Filter.Eventually.of_forall (damped_rate_limit s ω)

theorem upper_integrable {s r : ℂ} (hs : 1 < s.re) (hr : 0 ≤ r.re)
    {a : ℝ} (ha : 0 < a) : IntegrableOn (damped s r) (Ioi a) := by
  have hi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi a) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) ha
  apply hi.norm.mono' (((damped_continuousOn s r).mono
    (fun u hu => ha.trans hu)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  exact damped_bound s hr (ha.trans hu)

theorem damped_decay {s r : ℂ} (hs : 0 < s.re) (hr : 0 ≤ r.re) :
    Tendsto (damped s r) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hp := (AFEEulerFourier.power_tendsto_zero (r := -s) (by simpa using neg_lt_zero.mpr hs)).norm
  apply squeeze_zero' (Filter.Eventually.of_forall (fun u => norm_nonneg (damped s r u))) _
    (by simpa only [norm_zero] using hp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact damped_bound s hr hu

theorem damped_derivative {s r : ℂ} (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (damped s r)
      (-s * damped (s + 1) r u - r * damped s r u) u := by
  have hs0 : -s ≠ 0 := by intro he; have hh := congrArg Complex.re he; simp at hh; linarith
  have hp := hasDerivAt_ofReal_cpow_const hu.ne' hs0
  have he := (((hasDerivAt_id (u : ℂ)).const_mul (-r)).cexp).comp_ofReal
  convert hp.mul he using 1
  · funext x
    simp only [damped, integrand, show 1 - s - 1 = -s by ring, Pi.mul_apply, id_eq]
  · simp only [damped, integrand, show 1 - s - 1 = -s by ring,
      show 1 - (s + 1) - 1 = -s - 1 by ring, id_eq, mul_one]
    ring

theorem upper_parts {s r : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) (hr : 0 < r.re)
    {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi a, damped s r u) = damped s r a / r -
      s / r * ∫ u in Ioi a, damped (s + 1) r u := by
  have hi := (damped_integrable hs1 hr).mono_set (fun u hu => ha.trans hu)
  have hj := upper_integrable (s := s + 1) (by simpa using hs) hr.le ha
  have hd := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => damped_derivative hs (ha.trans_le hu))
    ((hj.const_mul (-s)).sub (hi.const_mul r)) (damped_decay hs hr.le)
  rw [integral_sub (hj.const_mul (-s)) (hi.const_mul r), integral_const_mul, integral_const_mul] at hd
  have hr0 : r ≠ 0 := by intro he; simp [he] at hr
  calc
    _ = (damped s r a - s * ∫ u in Ioi a, damped (s + 1) r u) / r := by
      apply (eq_div_iff hr0).mpr
      linear_combination -hd
    _ = _ := by ring

end HardyNearZeros.AFEAbelKernels
end
end

/-! ## HardyNearZeros.AFEGammaCompletion -/
section


/-! Gamma completion of the actual conditionally convergent C08 integral.
Positive damping is removed using a shifted, absolutely integrable tail. -/
noncomputable section
namespace HardyNearZeros.AFEGammaCompletion
open Complex Set Filter MeasureTheory Topology HardySupport.ComplexGammaLaplace
open AFEOscillatoryTails AFEAbelKernels
open intervalIntegral

theorem lower_power_integrable {s : ℂ} (hs : s.re < 1) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioc 0 a) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
  exact intervalIntegrable_cpow' (by simpa using neg_lt_neg hs)

theorem lower_limit {s : ℂ} (hs : s.re < 1) {a : ℝ} (ha : 0 ≤ a) (ω : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in Ioc 0 a, damped s (rate ω n) u) atTop
      (𝓝 (∫ u in Ioc 0 a, kernel s ω u)) :=
  dominated_limit measurableSet_Ioc (fun _ hu => hu.1) (lower_power_integrable hs ha) ω

theorem upper_limit {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun n : ℕ => ∫ u in Ioi a, damped s (rate ω n) u) atTop
      (𝓝 (tail s ω a)) := by
  have hz : -Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
  have hi := dominated_limit (s := s + 1) measurableSet_Ioi (fun _ hu => ha.trans hu)
    (by simpa only [Nat.cast_one] using AFEEulerFourier.power_integrable hs ha 1 (by omega)) ω
  have hh := ((damped_rate_limit s ω a).div (rate_limit ω) hz).sub
    (((tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).div (rate_limit ω) hz).mul hi)
  have he : (fun n : ℕ => ∫ u in Ioi a, damped s (rate ω n) u) =
      (fun n => damped s (rate ω n) a / rate ω n - s / rate ω n *
        ∫ u in Ioi a, damped (s + 1) (rate ω n) u) :=
    funext (fun n => upper_parts hs hs1 (rate_positive ω n) ha)
  rw [he]
  convert hh using 1
  unfold tail
  simp only [neg_mul, div_neg, neg_div]
  ring

theorem damped_gamma {s : ℂ} (hs : s.re < 1) (ω : ℝ) (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), damped s (rate ω n) u) =
      (rate ω n) ^ (s - 1) * Gamma (1 - s) := by
  have hh := complex_rate (a := 1 - s) (by simpa using sub_pos.mpr hs) (rate_positive ω n)
  simpa only [laplace, damped, show -(1 - s) = s - 1 by ring] using hh

theorem gamma_limit (s : ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun n : ℕ => (rate ω n) ^ (s - 1) * Gamma (1 - s)) atTop
      (𝓝 ((-Complex.I * (ω : ℂ)) ^ (s - 1) * Gamma (1 - s))) := by
  have hslit : -Complex.I * (ω : ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa using neg_ne_zero.mpr hω
  exact ((continuousAt_cpow_const hslit).mul_const (Gamma (1 - s))).comp (rate_limit ω)

theorem split_damped {s : ℂ} (hs : s.re < 1) {a : ℝ} (ha : 0 < a) (ω : ℝ) (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), damped s (rate ω n) u) =
      (∫ u in Ioc 0 a, damped s (rate ω n) u) + ∫ u in Ioi a, damped s (rate ω n) u := by
  have hi := damped_integrable hs (rate_positive ω n)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  apply setIntegral_union _ measurableSet_Ioi
    (hi.mono_set (fun _ hu => hu.1)) (hi.mono_set (fun _ hu => ha.trans hu))
  exact Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv)

theorem completion {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : ω ≠ 0) :
    (∫ u in Ioc 0 a, kernel s ω u) + tail s ω a =
      (-Complex.I * (ω : ℂ)) ^ (s - 1) * Gamma (1 - s) := by
  have hh := (lower_limit hs1 ha.le ω).add (upper_limit hs hs1 ha hω)
  have he : (fun n : ℕ => (∫ u in Ioc 0 a, damped s (rate ω n) u) +
      ∫ u in Ioi a, damped s (rate ω n) u) =
      (fun n => (rate ω n) ^ (s - 1) * Gamma (1 - s)) := by
    funext n
    rw [← split_damped hs1 ha ω n, damped_gamma hs1 ω n]
  rw [he] at hh
  exact tendsto_nhds_unique hh (gamma_limit s hω)

theorem whole_integral_limit {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, kernel s ω u) atTop
      (𝓝 ((-Complex.I * (ω : ℂ)) ^ (s - 1) * Gamma (1 - s))) := by
  have hlo : IntervalIntegrable (kernel s ω) volume (0 : ℝ) 1 := by
    have hp := intervalIntegrable_cpow' (a := (0 : ℝ)) (b := 1)
      (r := -s) (by simpa using neg_lt_neg hs1)
    have hm : Continuous (modulation ω) := by unfold modulation HardySupport.OscillatoryIntegral.wave; fun_prop
    exact hp.mul_continuousOn hm.continuousOn
  have hu (R : ℝ) (hR : 1 ≤ R) : IntervalIntegrable (kernel s ω) volume (1 : ℝ) R := by
    apply ContinuousOn.intervalIntegrable
    unfold kernel
    apply ContinuousOn.mul
    · exact continuous_ofReal.continuousOn.cpow_const
        (fun u hu => ofReal_mem_slitPlane.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
          (by simpa only [min_eq_left hR] using hu.1)))
    · unfold modulation HardySupport.OscillatoryIntegral.wave
      fun_prop
  have htail := (tail_limit hs (by norm_num : (0 : ℝ) < 1) hω).const_add
    (∫ u in (0 : ℝ)..1, kernel s ω u)
  have he : (fun R : ℝ => ∫ u in (0 : ℝ)..R, kernel s ω u) =ᶠ[atTop]
      (fun R => (∫ u in (0 : ℝ)..1, kernel s ω u) + ∫ u in (1 : ℝ)..R, kernel s ω u) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (intervalIntegral.integral_add_adjacent_intervals hlo (hu R hR)).symm
  have hmain := completion hs hs1 (by norm_num : (0 : ℝ) < 1) hω
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmain
  rw [hmain] at htail
  exact htail.congr' he.symm

end HardyNearZeros.AFEGammaCompletion
end
end

/-! ## HardyNearZeros.AFEPairedFrequency -/
section


/-! Pair opposite integer frequencies before summing their oscillatory
tails. The endpoint terms cancel exactly at an integer cutoff. -/
noncomputable section
namespace HardyNearZeros.AFEPairedFrequency
open Set Complex AFEOscillatoryTails

theorem modulation_integer (n : ℤ) (N : ℕ) : modulation (2 * Real.pi * n) N = 1 := by
  rw [modulation_eq]
  have he : Complex.I * ((2 * Real.pi * n : ℝ) : ℂ) * (N : ℂ) =
      ((n * (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  simp only [Complex.ofReal_natCast]
  rw [he, Complex.exp_int_mul_two_pi_mul_I]

theorem tail_shift {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a)
    {ω : ℝ} (hω : ω ≠ 0) :
    tail s ω a = -kernel s ω a / (Complex.I * (ω : ℂ)) +
      s / (Complex.I * (ω : ℂ)) * tail (s + 1) ω a := by
  rw [tail_eq_integral (s := s + 1) (by simpa) ha hω]
  rfl

theorem paired_shift {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a)
    {ω : ℝ} (hω : ω ≠ 0) (hphase : modulation ω a = modulation (-ω) a) :
    tail s ω a + tail s (-ω) a = s / (Complex.I * (ω : ℂ)) *
      (tail (s + 1) ω a - tail (s + 1) (-ω) a) := by
  rw [tail_shift hs ha hω, tail_shift hs ha (neg_ne_zero.mpr hω)]
  unfold kernel
  rw [hphase, Complex.ofReal_neg]
  have hD : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  field_simp
  ring

theorem integer_paired_shift {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N)
    {n : ℤ} (hn : n ≠ 0) :
    tail s (2 * Real.pi * n) N + tail s (-(2 * Real.pi * n)) N =
      s / (Complex.I * ((2 * Real.pi * n : ℝ) : ℂ)) *
        (tail (s + 1) (2 * Real.pi * n) N - tail (s + 1) (-(2 * Real.pi * n)) N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply paired_shift hs hN0 (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn0)
  rw [modulation_integer, show -(2 * Real.pi * (n : ℝ)) = 2 * Real.pi * (-n : ℤ) by push_cast; ring,
    modulation_integer]

theorem paired_bound {a σ t ω : ℝ} (ha : 0 < a) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hgap : t / a < ω) (hphase : modulation ω a = modulation (-ω) a) :
    ‖tail ((σ : ℂ) + (t : ℂ) * Complex.I) ω a +
      tail ((σ : ℂ) + (t : ℂ) * Complex.I) (-ω) a‖ ≤
      ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ / ω *
        (2 * a ^ (-(σ + 1)) / (ω - t / a) + 2 * a ^ (-σ) / (ω * a + t)) := by
  have hω : 0 < ω := (div_nonneg ht ha.le).trans_lt hgap
  rw [paired_shift (by simpa using hσ) ha hω.ne' hphase, norm_mul, norm_div,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
  have he : ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 =
      ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  have hp := positive_tail ha (show 0 < σ + 1 by linarith) ht hgap
  have hn := negative_tail ha (show 1 ≤ σ + 1 by linarith) ht hω
  have hexp : 1 - (σ + 1) = -σ := by ring
  rw [hexp] at hn
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (norm_nonneg _) hω.le)
  exact (norm_sub_le _ _).trans (add_le_add hp hn)

end HardyNearZeros.AFEPairedFrequency
end
end

/-! ## HardyNearZeros.AFERemoteFrequencies -/
section


/-! Uniform pointwise estimates for the actual paired tails above the
dual cutoff. These bounds retain the inverse frequency gap. -/
noncomputable section
namespace HardyNearZeros.AFERemoteFrequencies
open Complex AFEOscillatoryTails AFEPairedFrequency

def pair (t : ℝ) (N n : ℕ) : ℂ :=
  tail (criticalPoint t) (2 * Real.pi * n) N +
    tail (criticalPoint t) (-(2 * Real.pi * n)) N

theorem critical_norm {t : ℝ} (ht : 1 ≤ t) : ‖criticalPoint t‖ ≤ 2 * t := by
  have hh := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * Complex.I)
  have hn : ‖criticalPoint t‖ ≤ 1 / 2 + t := by
    simpa [criticalPoint, norm_mul, abs_of_pos (by linarith : 0 < t)] using hh
  linarith

theorem pair_raw {N n : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t)
    (hgap : t / (N : ℝ) < 2 * Real.pi * n) :
    ‖pair t N n‖ ≤ ‖criticalPoint t‖ / (2 * Real.pi * n) *
      (2 * (N : ℝ) ^ (-(1 / 2 + 1 : ℝ)) / (2 * Real.pi * n - t / N) +
        2 * (N : ℝ) ^ (-1 / 2 : ℝ) / (2 * Real.pi * n * N + t)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hphase : modulation (2 * Real.pi * n) N = modulation (-(2 * Real.pi * n)) N := by
    have hp := modulation_integer (n : ℤ) N
    have hm := modulation_integer (-(n : ℤ)) N
    push_cast at hp hm
    rw [show -(2 * Real.pi * (n : ℝ)) = 2 * Real.pi * -(n : ℝ) by ring]
    exact hp.trans hm.symm
  have hh := paired_bound hN0 (by norm_num : (0 : ℝ) < 1 / 2) ht hgap hphase
  convert hh using 1 <;> norm_num [pair, criticalPoint]

theorem pair_bound {t Y : ℝ} {N n : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) (hnY : Y < n) :
    ‖pair t N n‖ ≤ 8 * (N : ℝ) ^ (-1 / 2 : ℝ) * Y / ((n : ℝ) * (n - Y)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hq : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hNY : 1 ≤ (N : ℝ) * Y := one_le_mul_of_one_le_of_one_le hN1 hY
  have ht1 : 1 ≤ t := by
    have hh := one_le_mul_of_one_le_of_one_le hq hNY
    simpa only [← mul_assoc, hprod] using hh
  have he : t / (N : ℝ) = 2 * Real.pi * Y := by
    rw [← hprod]
    field_simp
  have hgap : t / (N : ℝ) < 2 * Real.pi * n := by
    rw [he]
    exact mul_lt_mul_of_pos_left hnY (by positivity)
  have hh := pair_raw hN (by linarith) hgap
  have hpow : (N : ℝ) ^ (-(1 / 2 + 1 : ℝ)) = (N : ℝ) ^ (-1 / 2 : ℝ) / N := by
    rw [show (-(1 / 2 + 1 : ℝ)) = (-1 / 2 : ℝ) - 1 by ring,
      Real.rpow_sub hN0, Real.rpow_one]
  have hpos : 0 < (n : ℝ) - Y := sub_pos.mpr hnY
  have hden1 : n - Y ≤ 2 * Real.pi * n - t / N := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hq hpos.le
    nlinarith
  have hden2 : (N : ℝ) * (n - Y) ≤ 2 * Real.pi * n * N + t := by
    have hh := mul_le_mul_of_nonneg_right hq (mul_nonneg hn0.le hN0.le)
    have hhY := mul_nonneg hN0.le (by linarith : 0 ≤ Y)
    nlinarith
  have hA : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hN0.le _
  have hb1 := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (Real.rpow_nonneg hN0.le (-(1 / 2 + 1 : ℝ)))) hpos hden1
  have hb2 := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA)
    (mul_pos hN0 hpos) hden2
  have hb : 2 * (N : ℝ) ^ (-(1 / 2 + 1 : ℝ)) / (2 * Real.pi * n - t / N) +
      2 * (N : ℝ) ^ (-1 / 2 : ℝ) / (2 * Real.pi * n * N + t) ≤
      4 * (N : ℝ) ^ (-1 / 2 : ℝ) / (N * (n - Y)) := by
    have hsum := add_le_add hb1 hb2
    rw [hpow] at hsum
    rw [hpow]
    apply hsum.trans_eq
    field_simp [hN0.ne', hpos.ne'] <;> ring
  have hc : ‖criticalPoint t‖ / (2 * Real.pi * n) ≤ 2 * (N : ℝ) * Y / n := by
    calc
      _ ≤ (2 * t) / (2 * Real.pi * n) :=
        div_le_div_of_nonneg_right (critical_norm ht1) (by positivity)
      _ = _ := by rw [← hprod]; field_simp [hn0.ne', Real.pi_ne_zero] <;> ring
  calc
    _ ≤ ‖criticalPoint t‖ / (2 * Real.pi * n) *
        (4 * (N : ℝ) ^ (-1 / 2 : ℝ) / (N * (n - Y))) :=
      hh.trans (mul_le_mul_of_nonneg_left hb (div_nonneg (norm_nonneg _) (by positivity)))
    _ ≤ (2 * (N : ℝ) * Y / n) * (4 * (N : ℝ) ^ (-1 / 2 : ℝ) / (N * (n - Y))) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg hN0.le hpos.le))
    _ = _ := by field_simp [hN0.ne', hn0.ne', hpos.ne'] <;> ring

end HardyNearZeros.AFERemoteFrequencies
end
end

/-! ## HardyNearZeros.AFERemoteSeries -/
section



/-! Absolute convergence and a uniform logarithmic bound for all paired
frequencies beyond the dual cutoff. The constant 16 is absolute. -/
noncomputable section
namespace HardyNearZeros.AFERemoteSeries
open AFERemoteFrequencies HardySupport.ShiftedReciprocalTail

theorem shifted_pair_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) (j : ℕ) :
    ‖pair t N (⌈Y⌉₊ + 1 + j)‖ ≤ 8 * (N : ℝ) ^ (-1 / 2 : ℝ) * weight Y ⌈Y⌉₊ j := by
  have hm : Y < ((⌈Y⌉₊ + 1 + j : ℕ) : ℝ) := by
    have hh := Nat.le_ceil Y
    push_cast
    linarith [show (0 : ℝ) ≤ j by positivity]
  convert pair_bound hN hY hprod hm using 1 <;> unfold weight <;> ring

theorem summable_pair_norm {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    Summable (fun j : ℕ => ‖pair t N (⌈Y⌉₊ + 1 + j)‖) := by
  have hs := (summable_weight (by linarith : 0 ≤ Y) (Nat.le_ceil Y)).mul_left
    (8 * (N : ℝ) ^ (-1 / 2 : ℝ))
  have hp : Summable (fun j : ℕ => pair t N (⌈Y⌉₊ + 1 + j)) :=
    hs.of_norm_bounded (shifted_pair_bound hN hY hprod)
  exact hp.norm

theorem tail_harmonic_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    (∑' j : ℕ, ‖pair t N (⌈Y⌉₊ + 1 + j)‖) ≤
      8 * (N : ℝ) ^ (-1 / 2 : ℝ) * (harmonic ⌈Y⌉₊ : ℝ) := by
  have hs := (summable_weight (by linarith : 0 ≤ Y) (Nat.le_ceil Y)).mul_left
    (8 * (N : ℝ) ^ (-1 / 2 : ℝ))
  have hh := (summable_pair_norm hN hY hprod).tsum_le_tsum
    (shifted_pair_bound hN hY hprod) hs
  rw [tsum_mul_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (tsum_bound (by linarith : 0 ≤ Y) (Nat.le_ceil Y))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))

theorem harmonic_ceil_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) : (harmonic ⌈Y⌉₊ : ℝ) ≤ 2 * Real.log t := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNY : 1 ≤ (N : ℝ) * Y := one_le_mul_of_one_le_of_one_le hN1 hY
  have ht4 : 4 ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hNY (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [Real.pi_gt_three]
  have hk0 : (0 : ℝ) < ⌈Y⌉₊ := (by linarith : 0 < Y).trans_le (Nat.le_ceil Y)
  have hk2 : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)]
  have hq : 2 ≤ 2 * Real.pi * (N : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [Real.pi_gt_three]
  have h2Y : 2 * Y ≤ t := by nlinarith [mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ Y)]
  have hlK : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log t := Real.log_le_log hk0 (hk2.trans h2Y)
  have hl1 : 1 ≤ Real.log t := by
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.le.trans ht4)
  exact (harmonic_le_one_add_log ⌈Y⌉₊).trans (by linarith)

theorem tail_norm_sum_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    (∑' j : ℕ, ‖pair t N (⌈Y⌉₊ + 1 + j)‖) ≤
      16 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t := by
  have hh := (tail_harmonic_bound hN hY hprod).trans
    (mul_le_mul_of_nonneg_left (harmonic_ceil_bound hN hY hprod)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
  convert hh using 1 <;> ring

theorem tail_sum_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖∑' j : ℕ, pair t N (⌈Y⌉₊ + 1 + j)‖ ≤
      16 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t :=
  (norm_tsum_le_tsum_norm (summable_pair_norm hN hY hprod)).trans (tail_norm_sum_bound hN hY hprod)

end HardyNearZeros.AFERemoteSeries
end
end

/-! ## HardyNearZeros.AFENegativeSeries -/
section


/-! The finite negative-frequency contribution in the truncated Poisson
argument. Its norm is at most 10*N^(-1/2)*log(t). -/
noncomputable section
namespace HardyNearZeros.AFENegativeSeries
open Complex AFEOscillatoryTails AFEPairedFrequency AFERemoteFrequencies

theorem norm_kernel (σ t ω : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖kernel ((σ : ℂ) + (t : ℂ) * Complex.I) ω u‖ = u ^ (-σ) := by
  rw [kernel, norm_mul, norm_modulation, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

theorem negative_single {N : ℕ} (hN : 1 ≤ N) {t ω : ℝ} (ht : 1 ≤ t) (hω : 0 < ω) :
    ‖tail (criticalPoint t) (-ω) N‖ ≤ 5 * (N : ℝ) ^ (-1 / 2 : ℝ) / ω := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht0 : 0 ≤ t := by linarith
  have hweighted : ‖tail (criticalPoint t + 1) (-ω) N‖ ≤
      2 * (N : ℝ) ^ (-1 / 2 : ℝ) / (ω * N + t) := by
    have hh := negative_tail hN0 (by norm_num : (1 : ℝ) ≤ 3 / 2) ht0 hω
    convert hh using 1 <;> norm_num [criticalPoint] <;> congr 1 <;> ring
  have hD : ‖Complex.I * ((-ω : ℝ) : ℂ)‖ = ω := by
    simp [norm_mul, abs_of_pos hω]
  have hK : ‖kernel (criticalPoint t) (-ω) N‖ = (N : ℝ) ^ (-1 / 2 : ℝ) := by
    convert norm_kernel (1 / 2) t (-ω) hN0 using 1 <;> norm_num [criticalPoint]
  have hh := norm_add_le (-kernel (criticalPoint t) (-ω) N / (Complex.I * ((-ω : ℝ) : ℂ)))
    (criticalPoint t / (Complex.I * ((-ω : ℝ) : ℂ)) * tail (criticalPoint t + 1) (-ω) N)
  rw [← tail_shift (s := criticalPoint t) (by norm_num [criticalPoint]) hN0
    (neg_ne_zero.mpr hω.ne')] at hh
  simp only [norm_div, norm_neg, norm_mul, hD, hK] at hh
  have hA : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hN0.le _
  have hden : 0 < ω * (N : ℝ) + t := add_pos_of_pos_of_nonneg (mul_pos hω hN0) ht0
  have hr : t / (ω * N + t) ≤ 1 := (div_le_one hden).mpr (by nlinarith)
  have hc := div_le_div_of_nonneg_right (critical_norm ht) hω.le
  have hm : ‖criticalPoint t‖ / ω * ‖tail (criticalPoint t + 1) (-ω) N‖ ≤
      4 * (N : ℝ) ^ (-1 / 2 : ℝ) / ω := by
    calc
      _ ≤ (2 * t / ω) * (2 * (N : ℝ) ^ (-1 / 2 : ℝ) / (ω * N + t)) :=
        mul_le_mul hc hweighted (norm_nonneg _) (div_nonneg (by linarith) hω.le)
      _ = (4 * (N : ℝ) ^ (-1 / 2 : ℝ) / ω) * (t / (ω * N + t)) := by ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hr
          (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA) hω.le)
  calc
    _ ≤ (N : ℝ) ^ (-1 / 2 : ℝ) / ω + 4 * (N : ℝ) ^ (-1 / 2 : ℝ) / ω :=
      hh.trans (add_le_add_left hm _)
    _ = _ := by ring

theorem negative_integer {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    ‖tail (criticalPoint t) (-(2 * Real.pi * n)) N‖ ≤
      5 * (N : ℝ) ^ (-1 / 2 : ℝ) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hω : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  apply (negative_single hN ht hω).trans
  apply div_le_div_of_nonneg_left (by positivity) hn0
  have hq : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hq hn0.le]

theorem negative_norm_sum_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, ‖tail (criticalPoint t) (-(2 * Real.pi * n)) N‖) ≤
      10 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNY : 1 ≤ (N : ℝ) * Y := one_le_mul_of_one_le_of_one_le hN1 hY
  have ht : 1 ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hNY (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [Real.pi_gt_three]
  have hh : (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, ‖tail (criticalPoint t) (-(2 * Real.pi * n)) N‖) ≤
      5 * (N : ℝ) ^ (-1 / 2 : ℝ) * (harmonic ⌈Y⌉₊ : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, 5 * (N : ℝ) ^ (-1 / 2 : ℝ) / n :=
        Finset.sum_le_sum (fun n hn => negative_integer hN (Finset.mem_Icc.mp hn).1 ht)
      _ = _ := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        simp only [div_eq_mul_inv]
  have hlog := mul_le_mul_of_nonneg_left (AFERemoteSeries.harmonic_ceil_bound hN hY hprod)
    (by positivity : 0 ≤ 5 * (N : ℝ) ^ (-1 / 2 : ℝ))
  exact hh.trans (by nlinarith)

theorem negative_sum_bound {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, tail (criticalPoint t) (-(2 * Real.pi * n)) N‖ ≤
      10 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t :=
  (norm_sum_le _ _).trans (negative_norm_sum_bound hN hY hprod)

end HardyNearZeros.AFENegativeSeries
end
end

/-! ## HardyNearZeros.AFEFrequencyExtraction -/
section


/-! Extract the finite positive-frequency block from the full paired tail
series. Both discarded contributions have explicit absolute constants. -/
noncomputable section
namespace HardyNearZeros.AFEFrequencyExtraction
open AFEOscillatoryTails AFERemoteFrequencies

def positiveBlock (t : ℝ) (N : ℕ) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, tail (criticalPoint t) (2 * Real.pi * n) N

def pairedSeries (t : ℝ) (N : ℕ) : ℂ := ∑' j : ℕ, pair t N (j + 1)

theorem sum_shifted_range (f : ℕ → ℂ) (K : ℕ) :
    (∑ j ∈ Finset.range K, f (j + 1)) = ∑ n ∈ Finset.Icc 1 K, f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

theorem summable_pairs {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) : Summable (fun j : ℕ => pair t N (j + 1)) := by
  have hh := (AFERemoteSeries.summable_pair_norm hN hY hprod).of_norm
  have hs : Summable (fun j : ℕ => pair t N ((j + ⌈Y⌉₊) + 1)) := by
    convert hh using 1
    ext j
    congr 1
    omega
  exact (summable_nat_add_iff ⌈Y⌉₊).mp hs

theorem split_series {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    pairedSeries t N - positiveBlock t N Y =
      (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, tail (criticalPoint t) (-(2 * Real.pi * n)) N) +
        ∑' j : ℕ, pair t N (⌈Y⌉₊ + 1 + j) := by
  have hh := (summable_pairs hN hY hprod).sum_add_tsum_nat_add ⌈Y⌉₊
  have hprefix : (∑ j ∈ Finset.range ⌈Y⌉₊, pair t N (j + 1)) =
      positiveBlock t N Y + ∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, tail (criticalPoint t) (-(2 * Real.pi * n)) N := by
    rw [sum_shifted_range]
    simp only [pair, positiveBlock, Finset.sum_add_distrib]
  have htail : (∑' j : ℕ, pair t N ((j + ⌈Y⌉₊) + 1)) =
      ∑' j : ℕ, pair t N (⌈Y⌉₊ + 1 + j) := by
    apply tsum_congr
    intro j
    congr 1
    omega
  rw [hprefix, htail] at hh
  unfold pairedSeries
  linear_combination -hh

theorem extraction_error {t Y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hprod : 2 * Real.pi * N * Y = t) :
    ‖pairedSeries t N - positiveBlock t N Y‖ ≤ 26 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log t := by
  rw [split_series hN hY hprod]
  have hh := (norm_add_le _ _).trans (add_le_add
    (AFENegativeSeries.negative_sum_bound hN hY hprod)
    (AFERemoteSeries.tail_sum_bound hN hY hprod))
  convert hh using 1 <;> ring

end HardyNearZeros.AFEFrequencyExtraction
end
end

/-! ## HardyNearZeros.AFEPoissonCoefficients -/
section


/-! Regroup the absolutely convergent Bernoulli Fourier series into positive
frequency pairs. The zero coefficient vanishes and the positive mass is 1/12. -/
noncomputable section
namespace HardyNearZeros.AFEPoissonCoefficients
open Complex Set MeasureTheory HardySupport.PeriodicBernoulli

def remainderTerm (s : ℂ) (a : ℝ) (n : ℤ) : ℂ :=
  coefficient n * ∫ u in Ioi a, wave n u * (u : ℂ) ^ (-(s + 2))

theorem positive_pair_summable {f : ℤ → ℂ} (hf : Summable f) :
    Summable (fun j : ℕ => f ((j : ℤ) + 1) + f (-((j : ℤ) + 1))) := by
  have hh := (summable_nat_add_iff 1).mpr hf.nat_add_neg
  simpa only [Nat.cast_add, Nat.cast_one] using hh

theorem positive_pair_tsum {f : ℤ → ℂ} (hf : Summable f) (h0 : f 0 = 0) :
    (∑' j : ℕ, (f ((j : ℤ) + 1) + f (-((j : ℤ) + 1)))) = ∑' n : ℤ, f n := by
  have hh := hf.nat_add_neg.sum_add_tsum_nat_add 1
  have hz := tsum_nat_add_neg hf
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, h0, zero_add, add_zero,
    Nat.cast_add, Nat.cast_one] at hh hz
  exact hh.trans hz

theorem coefficient_zero : coefficient 0 = 0 := by simp [coefficient]

theorem coefficient_neg (n : ℤ) : coefficient (-n) = coefficient n := by
  simp only [coefficient, Int.cast_neg, mul_neg, neg_sq]

theorem coefficient_denominator (n : ℤ) :
    coefficient n = -2 / (Complex.I * ((2 * Real.pi * n : ℝ) : ℂ)) ^ 2 := by
  unfold coefficient
  congr 2
  push_cast
  ring

theorem summable_positive_coefficient : Summable (fun j : ℕ => coefficient ((j : ℤ) + 1)) :=
  summable_coefficient.comp_injective (by
    intro i j h
    exact Nat.cast_injective (add_right_cancel h))

theorem positive_coefficient_mass : (∑' j : ℕ, coefficient ((j : ℤ) + 1)) = 1 / 12 := by
  have htotal : (∑' n : ℤ, coefficient n) = (1 / 6 : ℂ) := by
    have hh := (fourier_series 0).tsum_eq
    simpa [wave, second] using hh
  have hh := positive_pair_tsum summable_coefficient coefficient_zero
  simp only [coefficient_neg, ← two_mul] at hh
  rw [tsum_mul_left, htotal] at hh
  linear_combination (1 / 2 : ℂ) * hh

theorem summable_remainderTerm {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    Summable (remainderTerm s a) := AFEEulerFourier.summable_remainder_fourier hs ha

theorem remainderTerm_zero (s : ℂ) (a : ℝ) : remainderTerm s a 0 = 0 := by
  simp only [remainderTerm, coefficient_zero, zero_mul]

theorem summable_remainder_pairs {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => remainderTerm s a ((j : ℤ) + 1) + remainderTerm s a (-((j : ℤ) + 1))) :=
  positive_pair_summable (summable_remainderTerm hs ha)

theorem paired_remainder_sum {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    (∑' j : ℕ, (remainderTerm s a ((j : ℤ) + 1) + remainderTerm s a (-((j : ℤ) + 1)))) =
      AFEEulerFourier.secondRemainder s a :=
  (positive_pair_tsum (summable_remainderTerm hs ha) (remainderTerm_zero s a)).trans
    (AFEEulerFourier.remainder_fourier hs ha).symm

end HardyNearZeros.AFEPoissonCoefficients
end
end
