import HardyNearZeros.AnalyticInputs

/-!
# The final resonance argument, conditional on explicit analytic certificates

This file supplies proof scripts for the reduction. It does not prove the
analytic certificates, and none of the scripts has yet been checked in Lean.
-/

noncomputable section
namespace HardyNearZeros

/-- Pointwise quantitative form of the deduction in manuscript Section 2. -/
theorem extreme_at_height
    {T N a b e d g delta : Real} (D : AtHeightData T N a b e d g)
    (ha : 0 < a) (hb : 0 <= b) (hd : 0 < d)
    (hT : 0 < T) (hL : 1 <= Real.log T)
    (hLL : 1 <= Real.log (Real.log T))
    (hE : 8 * e <= a * Real.log T)
    (hB : 4 * b <= a * Real.log (Real.log T))
    (hShiftLow : Real.exp (-g) <= |delta|)
    (hShiftUp : |delta| <= upperShift T) :
    ∃ gamma : Real, T <= gamma ∧ gamma <= 2 * T ∧
      riemannZeta (criticalPoint gamma) = 0 ∧
      (a / (2 * d)) * |delta| * Real.exp g <= ‖shiftedZeta gamma delta‖ := by
  have hLpos : 0 < Real.log T := lt_of_lt_of_le (by norm_num) hL
  have hP : 0 <= eulerMass N := (eulerMass_pos N).le
  have hH : 0 <= resonatorGain N := resonatorGain_nonneg N
  obtain ⟨hRadius, hQuadSmall⟩ :=
    small_shift_controls hL hLL ha.le hB hShiftUp
  have hLower := mass_le_shift_gain hP D.euler_gain hShiftLow
  obtain ⟨hQuad, hError⟩ := error_budgets ha.le hT.le hLpos.le hP hH
    hLower hQuadSmall hE
  have hBnonneg : 0 <= b * T * (Real.log T) ^ 3 * resonatorGain N := by positivity
  have hTaylor := quadratic_remainder
    (fun x => D.M1 x + D.M2 x)
    (fun x => D.dM1 x + D.dM2 x)
    (fun x => D.ddM1 x + D.ddM2 x)
    delta (b * T * (Real.log T) ^ 3 * resonatorGain N) hBnonneg
    (fun x hx => (D.derivative1 x (hx.trans hRadius)).add
      (D.derivative2 x (hx.trans hRadius)))
    (fun x hx => (D.secondDerivative1 x (hx.trans hRadius)).add
      (D.secondDerivative2 x (hx.trans hRadius)))
    (fun x hx => D.secondBound x (hx.trans hRadius))
  have hZeroRadius : |(0 : Real)| <= 1 / Real.log T := by
    simpa only [abs_zero] using (one_div_nonneg.mpr hLpos.le)
  have hAtZero : ‖D.M1 0 + D.M2 0‖ <= e * T * Real.log T * eulerMass N := by
    have h := D.approximation 0 hZeroRadius
    simpa only [ZeroSample.numerator_zero, zero_sub, norm_neg] using h
  have hLinear := no_cancellation D.slope1 D.slope2
  have hNumerator := first_order_lower_bound_absorbed hLinear hAtZero
    (D.approximation delta hRadius) hTaylor hQuad hError
  have hDenomPos := D.denominator_pos delta hRadius
  obtain ⟨j, hj⟩ := exists_zero_ge_resonance_ratio D.zeros N delta hDenomPos
  have hDivide :
      (|delta| * (a * T * (Real.log T) ^ 2 * resonatorGain N) / 2) /
        D.zeros.denominator N delta <= ‖shiftedZeta (D.zeros.ordinate j) delta‖ := by
    exact (div_le_div_of_nonneg_right hNumerator hDenomPos.le).trans hj
  have hNormalize := normalized_lower_bound (delta := delta) ha hd hT.le hL hH hDenomPos
    (D.denominator_upper delta hRadius) D.euler_gain
  exact ⟨D.zeros.ordinate j, (D.zeros.lower j).le, D.zeros.upper j,
    D.zeros.isZero j, hNormalize.trans hDivide⟩

/-- All constants and thresholds are chosen before the shift. This proves the
uniform conclusion from an analytic package, not from GRH by itself. -/
theorem uniform_extreme_of_analytic_package (epsilon : Real)
    (P : AnalyticPackage epsilon) : UniformExtreme epsilon := by
  unfold UniformExtreme
  let cutoff := max 2 (max P.T0 (heightThreshold P.a P.b P.e))
  refine ⟨P.a / (2 * P.d), div_pos P.a_pos (mul_pos (by norm_num) P.d_pos),
    cutoff, le_max_left _ _, ?_⟩
  intro T hT delta hAllowed
  have hInner : max P.T0 (heightThreshold P.a P.b P.e) <= T :=
    (le_max_right _ _).trans hT
  have hAnalytic : P.T0 <= T := (le_max_left _ _).trans hInner
  have hThreshold : heightThreshold P.a P.b P.e <= T :=
    (le_max_right _ _).trans hInner
  obtain ⟨hTpos, hL, hLL, hE, hB⟩ := threshold_bounds P.a_pos hThreshold
  obtain ⟨D⟩ := P.estimates T hAnalytic
  exact extreme_at_height D P.a_pos P.b_nonneg P.d_pos hTpos hL hLL hE hB
    hAllowed.1 hAllowed.2

/-- HONEST CONDITIONAL⟩POINT. The analytic-construction argument is an
additional hypothesis. Removing it requires formalizing the analytic estimates. -/
theorem main_from_analytic_construction (h : AnalyticConstruction) : MainClaim := by
  intro hGRH
  obtain ⟨epsilon0, hepsilon0, hpackages⟩ := h
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon hsmall
  obtain ⟨P⟩ := hpackages epsilon hepsilon hsmall hGRH
  exact uniform_extreme_of_analytic_package epsilon P

end HardyNearZeros
