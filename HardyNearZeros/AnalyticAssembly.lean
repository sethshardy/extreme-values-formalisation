import HardyNearZeros.MilestoneADenominatorProposition
import HardyNearZeros.AFEErrorBound
import HardyNearZeros.EulerGainProposition

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.AnalyticAssemblyBounds -/
section



/-! Uniform bounds used to assemble the actual analytic package. Constants
are fixed before the height and the shift. -/
noncomputable section
open Filter
open scoped Topology
namespace HardyNearZeros.AnalyticAssemblyBounds

theorem eventually_denominator (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ N δ : ℝ, Real.log T < N → N ≤ Real.sqrt T →
      ∀ Z : ZeroSample T, Z.IsComplete →
      0 < Z.denominator N δ ∧
        Z.denominator N δ ≤ 2 * T * Real.log T * eulerMass N := by
  filter_upwards [DenominatorProposition.eventually_uniform hRH
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop (1 : ℝ)] with T h hT
  intro N δ hN hNT Z hZ
  have hb := abs_le.mp (h N δ hN hNT Z hZ)
  have hT0 : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos hT
  have hP := eulerMass_pos N
  have hmain : 0 < (T / (2 * Real.pi)) * Real.log T * eulerMass N := by positivity
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hfrac : T / (2 * Real.pi) ≤ T := div_le_self hT0.le hpi
  have hupper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfrac hl.le) hP.le
  constructor <;> nlinarith [hb.1, hb.2]

theorem eventually_parameters {α : ℝ} (hα : 0 < α) (hαhalf : α ≤ 1 / 2) :
    ∀ᶠ T : ℝ in atTop, 10 ≤ T ∧ 1 ≤ Real.log T ∧
      1 ≤ T ^ α ∧ Real.log T < T ^ α ∧ T ^ α ≤ Real.sqrt T ∧
      Real.log T * (coefficientSum (T ^ α)) ^ 2 ≤ eulerMass (T ^ α) := by
  have hp := tendsto_rpow_atTop hα
  have hc := hp.eventually (DenominatorUniformError.eventually_log_coefficient hα)
  have hsmall := (isLittleO_log_rpow_atTop hα).def (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hc, hsmall] with T hT hl hcT hs
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hN0 : 0 < T ^ α := Real.rpow_pos_of_pos hT0 α
  have hN1 := Real.one_le_rpow hT1 hα.le
  have hlog : Real.log (T ^ α) = α * Real.log T := Real.log_rpow hT0 α
  rw [hlog] at hcT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log T),
    abs_of_nonneg hN0.le] at hs
  refine ⟨hT, hl, hN1, by nlinarith, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hαhalf
  · nlinarith

theorem approximation {T N C1 C2 K : ℝ} {Z : ZeroSample T}
    {M1 M2 : TwiceDifferentiableModel}
    (hT : 0 ≤ T) (hl : 1 ≤ Real.log T) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hK : 0 ≤ K) (hQ : Real.log T * (coefficientSum N) ^ 2 ≤ eulerMass N)
    (hD : ∀ δ : ℝ, |δ| ≤ 1 / Real.log T → Z.denominator N δ ≤ 2 * T * Real.log T * eulerMass N)
    (hAFE : ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
      ‖Z.numerator N δ - firstNumerator Z N (4 / 5) δ - secondNumerator chiStandard Z N (4 / 5) δ‖ ≤ K * Z.denominator N δ)
    (h1 : ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
      ‖firstNumerator Z N (4 / 5) δ - M1.value δ‖ ≤ C1 * T * (Real.log T) ^ 2 * (coefficientSum N) ^ 2)
    (h2 : ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
      ‖secondNumerator chiStandard Z N (4 / 5) δ - M2.value δ‖ ≤ C2 * T * eulerMass N) :
    ∀ δ : ℝ, |δ| ≤ 1 / Real.log T →
      ‖Z.numerator N δ - (M1.value δ + M2.value δ)‖ ≤
        (C1 + C2 + 2 * K) * T * Real.log T * eulerMass N := by
  intro δ hδ
  have hl0 : 0 ≤ Real.log T := by linarith
  have he : Z.numerator N δ - (M1.value δ + M2.value δ) =
      (Z.numerator N δ - firstNumerator Z N (4 / 5) δ - secondNumerator chiStandard Z N (4 / 5) δ) +
      (firstNumerator Z N (4 / 5) δ - M1.value δ) +
      (secondNumerator chiStandard Z N (4 / 5) δ - M2.value δ) := by ring
  have ha := (hAFE δ hδ).trans (mul_le_mul_of_nonneg_left (hD δ hδ) hK)
  have hq := mul_le_mul_of_nonneg_left hQ (show 0 ≤ C1 * T * Real.log T by positivity)
  have h1' : ‖firstNumerator Z N (4 / 5) δ - M1.value δ‖ ≤ C1 * T * Real.log T * eulerMass N := by
    exact (h1 δ hδ).trans (by nlinarith [hq])
  have h2scale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (mul_nonneg hC2 hT)) (eulerMass_pos N).le
  have h2' : ‖secondNumerator chiStandard Z N (4 / 5) δ - M2.value δ‖ ≤
      C2 * T * Real.log T * eulerMass N :=
    (h2 δ hδ).trans (by simpa only [mul_one] using h2scale)
  rw [he]
  have hn := (norm_add_le
    ((Z.numerator N δ - firstNumerator Z N (4 / 5) δ - secondNumerator chiStandard Z N (4 / 5) δ) +
      (firstNumerator Z N (4 / 5) δ - M1.value δ))
    (secondNumerator chiStandard Z N (4 / 5) δ - M2.value δ)).trans
      (add_le_add_right (norm_add_le _ _) _)
  nlinarith [hn, ha, h1', h2']

end HardyNearZeros.AnalyticAssemblyBounds
end
end

/-! ## HardyNearZeros.AnalyticAssembly -/
section



/-! Construct the actual package from the three checked propositions, the
functional equation and the proved Euler gain. Zeros Result 2 stays explicit. -/
noncomputable section
open Filter
namespace HardyNearZeros.AnalyticAssembly

theorem construction (hZ2 : TwistedZerosObligation chiStandard) : AnalyticConstruction := by
  obtain ⟨ε0, hε0, hGain⟩ := EulerGainProposition.euler_gain
  refine ⟨ε0, hε0, ?_⟩
  intro ε hε hεsmall hGRH
  obtain ⟨η, hη, hηsmall, Tg, hTg, hgain⟩ := hGain ε hε hεsmall
  let α : ℝ := 1 / 5 - η
  have hα : 0 < α := by dsimp [α]; linarith
  have hαhalf : α ≤ 1 / 2 := by dsimp [α]; linarith
  obtain ⟨C1, a1, hC1, ha1, hp1⟩ := Numerator1Proposition.proposition1 hGRH.1
  obtain ⟨C2, hC2, hp2⟩ := Numerator2Proposition.proposition2 hZ2 hGRH
  obtain ⟨ε1, hε1, h1⟩ := hp1 (4 / 5) (by norm_num) (by norm_num)
  obtain ⟨ε2, hε2, h2⟩ := hp2 (4 / 5) (by norm_num) (by norm_num)
  let θ : ℝ := min (η / 2) (min (ε1 / 2) (ε2 / 2))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθη : θ ≤ η / 2 := min_le_left _ _
  have hθε1 : θ < ε1 := by
    have hh : θ ≤ ε1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hθε2 : θ < ε2 := by
    have hh : θ ≤ ε2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨B1, hB1, T1, hT1, hm1⟩ := h1 θ hθ hθε1
  obtain ⟨a2, ha2, B2, hB2, T2, hT2, hm2⟩ := h2 θ hθ hθε2
  obtain ⟨K, hK, hAFE⟩ := AFEErrorBound.balanced_numerator_decomposition
  have hC1pos : 0 < C1 (4 / 5) := hC1 _ (by norm_num) (by norm_num)
  have hC2pos := hC2 θ hθ
  have hdata : ∀ᶠ T : ℝ in atTop,
      Nonempty (AtHeightData T (T ^ α) (a1 θ) (B1 + B2)
        (C1 (4 / 5) + C2 θ + 2 * K) 2 (growthRate ε T)) := by
    filter_upwards [AnalyticAssemblyBounds.eventually_parameters hα hαhalf,
      AnalyticAssemblyBounds.eventually_denominator hGRH.1,
      eventually_ge_atTop T1, eventually_ge_atTop T2, eventually_ge_atTop Tg]
      with T hp hden hT1T hT2T hTgT
    obtain ⟨hT, hl, hN1, hNlog, hNsqrt, hQ⟩ := hp
    have hT0 : 0 < T := by linarith
    have hTbase : 1 ≤ T := by linarith
    have hN0 : 0 < T ^ α := Real.rpow_pos_of_pos hT0 α
    have hbound1 : T ^ α ≤ T ^ ((4 / 5 : ℝ) - θ) :=
      Real.rpow_le_rpow_of_exponent_le hTbase (by dsimp [α]; linarith)
    have hbound2 : T ^ α ≤ T ^ (1 - (4 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hTbase (by dsimp [α]; linarith)
    have hlower : T ^ θ ≤ T ^ α :=
      Real.rpow_le_rpow_of_exponent_le hTbase (by dsimp [α]; linarith)
    have hbound3 : T ^ α ≤ T ^ ((4 / 5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hTbase (by dsimp [α]; linarith)
    have hbound4 : T ^ α ≤ T ^ (1 - (4 / 5 : ℝ) - θ) :=
      Real.rpow_le_rpow_of_exponent_le hTbase (by dsimp [α]; linarith)
    let Z := canonicalZeroSample T
    have hZ : Z.IsComplete := canonicalZeroSample_complete T
    obtain ⟨M1, happ1, hslope1, hcurv1⟩ := hm1 T (T ^ α) hT1T hN1 hbound1 hbound2 Z hZ
    obtain ⟨M2, happ2, hslope2, hcurv2⟩ := hm2 T (T ^ α) hT2T hlower hbound3 hbound4 Z hZ
    have hdenAll (x : ℝ) := hden (T ^ α) x hNlog hNsqrt Z hZ
    have happrox := AnalyticAssemblyBounds.approximation hT0.le hl hC1pos.le hC2pos.le hK.le hQ
      (fun x hx => (hdenAll x).2) (fun x hx => hAFE T (T ^ α) x hT hx Z) happ1 happ2
    refine ⟨{
      zeros := Z
      complete := hZ
      N_pos := hN0
      M1 := M1.value
      M2 := M2.value
      dM1 := M1.first
      dM2 := M2.first
      ddM1 := M1.second
      ddM2 := M2.second
      derivative1 := fun x hx => M1.derivative x
      derivative2 := fun x hx => M2.derivative x
      secondDerivative1 := fun x hx => M1.secondDerivative x
      secondDerivative2 := fun x hx => M2.secondDerivative x
      slope1 := hslope1
      slope2 := ?_
      secondBound := ?_
      approximation := happrox
      denominator_pos := fun x hx => (hdenAll x).1
      denominator_upper := fun x hx => (hdenAll x).2
      euler_gain := hgain T hTgT }⟩
    · have hH := resonatorGain_nonneg (T ^ α)
      exact (show 0 ≤ a2 * T * (Real.log T) ^ 2 * resonatorGain (T ^ α) by positivity).trans hslope2
    · intro x hx
      calc
        _ ≤ ‖M1.second x‖ + ‖M2.second x‖ := norm_add_le _ _
        _ ≤ B1 * T * (Real.log T) ^ 3 * resonatorGain (T ^ α) +
            B2 * T * (Real.log T) ^ 3 * resonatorGain (T ^ α) := add_le_add (hcurv1 x hx) (hcurv2 x hx)
        _ = _ := by ring
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hdata
  exact ⟨{
    eta := η
    eta_pos := hη
    eta_small := hηsmall
    a := a1 θ
    b := B1 + B2
    e := C1 (4 / 5) + C2 θ + 2 * K
    d := 2
    a_pos := ha1 θ hθ
    b_nonneg := by positivity
    e_nonneg := by positivity
    d_pos := by norm_num
    T0 := T0
    estimates := hT0 }⟩

end HardyNearZeros.AnalyticAssembly
end
end
