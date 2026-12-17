import HardyNearZeros.ZeroWindowSplit

/-! The literal chi-twisted weight is holomorphic above its Gamma poles.
This supplies the analytic-weight hypothesis in the checked residue theorem. -/
noncomputable section
open scoped Topology
namespace HardyNearZeros.TwistedZerosWeight

def weight (x δ : ℝ) (z : ℂ) : ℂ :=
  chiStandard (z + (δ : ℂ) * Complex.I) * (x : ℂ) ^ (z + (δ : ℂ) * Complex.I)

theorem chi_differentiableAt {s : ℂ} (hs : 0 < s.im) :
    DifferentiableAt ℂ chiStandard s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (z - 1 / 2)) s := by
    simp_rw [Complex.cpow_def_of_ne_zero hpi]
    fun_prop
  have hn : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
    intro m he
    have hh := congrArg Complex.im he
    norm_num [Complex.div_im] at hh
    linarith
  have harg : DifferentiableAt ℂ (fun z : ℂ => (1 - z) / 2) s := by fun_prop
  have hnum := (Complex.differentiableAt_Gamma _ hn).comp s harg
  have harg2 : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
  have hden := Complex.differentiable_one_div_Gamma.differentiableAt.comp s
    harg2
  simpa only [chiStandard, div_eq_mul_inv] using (hp.mul hnum).mul hden

theorem chi_analyticAt {s : ℂ} (hs : 0 < s.im) : AnalyticAt ℂ chiStandard s := by
  have hd : DifferentiableOn ℂ chiStandard {z : ℂ | 0 < z.im} :=
    fun z hz => (chi_differentiableAt hz).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hs)

theorem analyticAt_weight {x δ : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.im + δ) :
    AnalyticAt ℂ (weight x δ) z := by
  have hs : 0 < (z + (δ : ℂ) * Complex.I).im := by simpa using hz
  have hshift : AnalyticAt ℂ (fun w : ℂ => w + (δ : ℂ) * Complex.I) z := by fun_prop
  have hchi := (chi_analyticAt hs).comp (f := fun w : ℂ => w + (δ : ℂ) * Complex.I) hshift
  have hpow : Differentiable ℂ (fun w : ℂ => (x : ℂ) ^ w) := fun w =>
    (Complex.hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hx.ne'))).differentiableAt
  exact hchi.mul ((hpow.analyticAt _).comp (f := fun w : ℂ => w + (δ : ℂ) * Complex.I) hshift)

def zeroSum {A B : ℝ} (Z : ComplexZeroSample A B) (x δ : ℝ) : ℂ :=
  ∑ j, weight x δ (Z.zero j)

def integrand (x δ : ℝ) (z : ℂ) : ℂ := weight x δ z * logDeriv riemannZeta z

theorem rectangle {a b A B x δ : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A) (hx : 0 < x) (hshift : 0 < A + δ)
    (hboundary : ∀ z ∈ HardySupport.RectangleBoundary.boundary a b A B, riemannZeta z ≠ 0)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    HardySupport.RectangleKernel.boundaryIntegral (integrand x δ) a b A B =
      (2 * Real.pi * Complex.I) * zeroSum Z x δ := by
  have h1 := ZetaFiniteContours.one_not_mem_of_positive_height (a := a) (b := b) (d := B) hA
  have hh := ZetaRectangleFormula.weighted_rectangle hab hAB h1 hboundary
    (H := weight x δ) (fun z hz => analyticAt_weight hx (by linarith [hz.2.1]))
  rw [ZeroSampleRectangle.weighted_sum_eq ha hb hA h1 hboundary Z hZ] at hh
  exact hh

theorem normalized_rectangle {a b A B x δ : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hA : 0 < A) (hx : 0 < x) (hshift : 0 < A + δ)
    (hboundary : ∀ z ∈ HardySupport.RectangleBoundary.boundary a b A B, riemannZeta z ≠ 0)
    (Z : ComplexZeroSample A B) (hZ : Z.IsComplete) :
    zeroSum Z x δ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      HardySupport.RectangleKernel.boundaryIntegral (integrand x δ) a b A B := by
  rw [rectangle hab hAB ha hb hA hx hshift hboundary Z hZ]
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end HardyNearZeros.TwistedZerosWeight
