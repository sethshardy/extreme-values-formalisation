import HardyNearZeros.Taylor

/-!
# Quantitative error absorption and explicit height threshold

Keeping the extra log T in the resonance quotient permits a clean quantitative
proof. The two main errors each consume at most a quarter of the linear term.
-/

noncomputable section
namespace HardyNearZeros

/-- The exponent restriction responsible for 1/5, not an analytic assertion. -/
theorem optimal_resonator_exponent {alpha c : Real}
    (h1 : alpha <= 1 - c) (h2 : alpha <= c / 4) : alpha <= 1 / 5 := by
  linarith

/-- The balanced choice realizes both exponent barriers. -/
theorem balanced_exponents :
    (1 / 5 : Real) = 1 - 4 / 5 ∧
    (1 / 5 : Real) = (4 / 5) / 4 := by
  constructor <;> norm_num

/-- The selected powers satisfy the exponent-level constraints of both numerator
propositions. Passing to real powers of T is a separate monotonicity step. -/
theorem feasible_exponents {eta : Real} (heta : 0 < eta) (hetaSmall : eta <= 1 / 10) :
    eta <= 1 / 5 - eta ∧
    1 / 5 - eta <= (4 / 5) / 4 ∧
    1 / 5 - eta <= 1 - 4 / 5 - eta ∧
    1 / 5 - eta <= 4 / 5 - eta ∧
    1 / 5 - eta <= 1 - 4 / 5 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The lower allowed shift guarantees a main term of at least constant size. -/
theorem one_le_shift_exp {g delta : Real}
    (h : Real.exp (-g) <= |delta|) : 1 <= |delta| * Real.exp g := by
  calc
    1 = Real.exp (-g) * Real.exp g := by
      rw [← Real.exp_add]
      simp
    _ <= |delta| * Real.exp g :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos g).le

/-- Euler-product gain plus the lower shift bound is what absorbs absolute
analytic errors uniformly, including the smallest allowed shifts. -/
theorem mass_le_shift_gain {P H g delta : Real} (hP : 0 <= P)
    (hGain : P * Real.exp g <= H)
    (hShift : Real.exp (-g) <= |delta|) : P <= |delta| * H := by
  calc
    P = P * 1 := by ring
    _ <= P * (|delta| * Real.exp g) :=
      mul_le_mul_of_nonneg_left (one_le_shift_exp hShift) hP
    _ = |delta| * (P * Real.exp g) := by ring
    _ <= |delta| * H := mul_le_mul_of_nonneg_left hGain (abs_nonneg delta)

/-- Arithmetic of the two error budgets. All positivity assumptions are explicit. -/
theorem error_budgets {a b e T L P H delta : Real}
    (ha : 0 <= a) (hT : 0 <= T) (hL : 0 <= L)
    (hP : 0 <= P) (hH : 0 <= H)
    (hLower : P <= |delta| * H)
    (hQuadSmall : b * |delta| * L <= a / 4)
    (hErrorSmall : 8 * e <= a * L) :
    (b * T * L ^ 3 * H) * delta ^ 2 <=
      |delta| * (a * T * L ^ 2 * H) / 4 ∧
    e * T * L * P + e * T * L * P <=
      |delta| * (a * T * L ^ 2 * H) / 4 := by
  constructor
  · have hX : 0 <= |delta| * T * L ^ 2 * H := by positivity
    calc
      (b * T * L ^ 3 * H) * delta ^ 2 =
          (b * |delta| * L) * (|delta| * T * L ^ 2 * H) := by
        rw [← sq_abs delta]
        ring
      _ <= (a / 4) * (|delta| * T * L ^ 2 * H) :=
        mul_le_mul_of_nonneg_right hQuadSmall hX
      _ = |delta| * (a * T * L ^ 2 * H) / 4 := by ring
  · have hTP : 0 <= T * L * P := by positivity
    have hAL : 0 <= a * T * L ^ 2 := by positivity
    calc
      e * T * L * P + e * T * L * P = (8 * e * (T * L * P)) / 4 := by ring
      _ <= ((a * L) * (T * L * P)) / 4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hErrorSmall hTP) (by norm_num)
      _ = (a * T * L ^ 2 * P) / 4 := by ring
      _ <= (a * T * L ^ 2 * (|delta| * H)) / 4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLower hAL) (by norm_num)
      _ = |delta| * (a * T * L ^ 2 * H) / 4 := by ring

/-- Convert numerator and denominator scales into the stated exponential scale.
No asymptotic notation, and no constant depending on delta, appears here. -/
theorem normalized_lower_bound {a d T L P H D delta g : Real}
    (ha : 0 < a) (hd : 0 < d) (hT : 0 <= T) (hL : 1 <= L)
    (hH : 0 <= H) (hD : 0 < D)
    (hDup : D <= d * T * L * P) (hGain : P * Real.exp g <= H) :
    (a / (2 * d)) * |delta| * Real.exp g <=
      (|delta| * (a * T * L ^ 2 * H) / 2) / D := by
  apply (le_div_iff₀ hD).2
  have hL0 : 0 <= L := le_trans (by norm_num) hL
  have hcoef : 0 <= (a / (2 * d)) * |delta| * Real.exp g := by positivity
  have hprefix : 0 <= |delta| / 2 * a * T * L := by positivity
  have hQ : 0 <= |delta| / 2 * a * T * L * H := by positivity
  calc
    (a / (2 * d) * |delta| * Real.exp g) * D <=
        (a / (2 * d) * |delta| * Real.exp g) * (d * T * L * P) :=
      mul_le_mul_of_nonneg_left hDup hcoef
    _ = (|delta| / 2 * a * T * L) * (P * Real.exp g) := by
      field_simp [ne_of_gt hd] <;> ring
    _ <= (|delta| / 2 * a * T * L) * H :=
      mul_le_mul_of_nonneg_left hGain hprefix
    _ <= ((|delta| / 2 * a * T * L) * H) * L := by
      nlinarith [mul_nonneg hQ (sub_nonneg.mpr hL)]
    _ = |delta| * (a * T * L ^ 2 * H) / 2 := by ring

/-- This deliberately generous cutoff makes every later smallness condition
explicit. No effective estimate for the paper's analytic constants is claimed. -/
def logThreshold (a b e : Real) : Real :=
  max (max 1 (8 * e / a)) (Real.exp (max 1 (4 * b / a)))

def heightThreshold (a b e : Real) : Real := Real.exp (logThreshold a b e)

theorem threshold_bounds {a b e T : Real} (ha : 0 < a)
    (hT : heightThreshold a b e <= T) :
    0 < T ∧ 1 <= Real.log T ∧ 1 <= Real.log (Real.log T) ∧
      8 * e <= a * Real.log T ∧ 4 * b <= a * Real.log (Real.log T) := by
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hLog : logThreshold a b e <= Real.log T := by
    have h := Real.log_le_log (Real.exp_pos (logThreshold a b e)) hT
    simpa [heightThreshold] using h
  have hLeft : max 1 (8 * e / a) <= Real.log T :=
    (le_max_left _ _).trans hLog
  have hL1 : 1 <= Real.log T := (le_max_left _ _).trans hLeft
  have hEa : 8 * e / a <= Real.log T := (le_max_right _ _).trans hLeft
  have hE : 8 * e <= a * Real.log T := by
    have h := (div_le_iff₀ ha).mp hEa
    nlinarith
  have hExp : Real.exp (max 1 (4 * b / a)) <= Real.log T :=
    (le_max_right _ _).trans hLog
  have hLogLog : max 1 (4 * b / a) <= Real.log (Real.log T) := by
    have h := Real.log_le_log (Real.exp_pos (max 1 (4 * b / a))) hExp
    simpa using h
  have hLL1 : 1 <= Real.log (Real.log T) := (le_max_left _ _).trans hLogLog
  have hBa : 4 * b / a <= Real.log (Real.log T) :=
    (le_max_right _ _).trans hLogLog
  have hB : 4 * b <= a * Real.log (Real.log T) := by
    have h := (div_le_iff₀ ha).mp hBa
    nlinarith
  exact ⟨hTpos, hL1, hLL1, hE, hB⟩

theorem small_shift_controls {L LL a b delta : Real}
    (hL : 1 <= L) (hLL : 1 <= LL) (ha : 0 <= a)
    (hBL : 4 * b <= a * LL) (hShift : |delta| <= 1 / (L * LL)) :
    |delta| <= 1 / L ∧ b * |delta| * L <= a / 4 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hLLpos : 0 < LL := lt_of_lt_of_le (by norm_num) hLL
  have hprod : |delta| * (L * LL) <= 1 :=
    (le_div_iff₀ (mul_pos hLpos hLLpos)).mp hShift
  have hdeltaL : 0 <= |delta| * L := mul_nonneg (abs_nonneg delta) hLpos.le
  have hdeltaLle : |delta| * L <= 1 := by
    nlinarith [mul_nonneg hdeltaL (sub_nonneg.mpr hLL)]
  constructor
  · exact (le_div_iff₀ hLpos).2 hdeltaLle
  · have hb := mul_le_mul_of_nonneg_right hBL hdeltaL
    have hp := mul_le_mul_of_nonneg_left hprod ha
    nlinarith

end HardyNearZeros
