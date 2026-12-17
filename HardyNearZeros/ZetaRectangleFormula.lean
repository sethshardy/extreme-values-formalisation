import HardySupport.RectangleResidues
import HardyNearZeros.ZetaRegularParts

/-!
The qualitative global rectangle-to-zero identity for the actual zeta function.
Boundary nonvanishing is explicit. No quantitative Landau--Gonek error is asserted.
-/
noncomputable section
namespace HardyNearZeros.ZetaRectangleFormula
open HardySupport.RectangleKernel (boundaryIntegral)
open HardySupport.RectangleBoundary (closedRect boundary)

def zeros (a b c d : ℝ) (h1 : (1 : ℂ) ∉ closedRect a b c d) : Finset ℂ :=
  (ZetaFiniteContours.finite_zeros_in_rectangle (by exact h1)).toFinset

theorem mem_zeros {a b c d : ℝ} (h1 : (1 : ℂ) ∉ closedRect a b c d) (z : ℂ) :
    z ∈ zeros a b c d h1 ↔ z ∈ closedRect a b c d ∧ riemannZeta z = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  rfl

theorem weighted_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h1 : (1 : ℂ) ∉ closedRect a b c d)
    (hboundary : ∀ z ∈ boundary a b c d, riemannZeta z ≠ 0)
    {H : ℂ → ℂ} (hH : ∀ z ∈ closedRect a b c d, AnalyticAt ℂ H z) :
    boundaryIntegral (fun w => H w * (deriv riemannZeta w / riemannZeta w)) a b c d =
      (2 * Real.pi * Complex.I) * (zeros a b c d h1).sum
        (fun z => ((analyticOrderAt riemannZeta z).toNat : ℂ) * H z) := by
  apply HardySupport.RectangleResidues.integral_eq_sum_residues _ hab hcd
  · intro p hp
    obtain ⟨hpK, hpzero⟩ := (mem_zeros h1 p).mp hp
    have hra : p.re ≠ a := fun he => hboundary p ⟨hpK, Or.inl he⟩ hpzero
    have hrb : p.re ≠ b := fun he => hboundary p ⟨hpK, Or.inr (Or.inl he)⟩ hpzero
    have hic : p.im ≠ c := fun he => hboundary p ⟨hpK, Or.inr (Or.inr (Or.inl he))⟩ hpzero
    have hid : p.im ≠ d := fun he => hboundary p ⟨hpK, Or.inr (Or.inr (Or.inr he))⟩ hpzero
    exact ⟨lt_of_le_of_ne hpK.1.1 hra.symm, lt_of_le_of_ne hpK.1.2 hrb,
      lt_of_le_of_ne hpK.2.1 hic.symm, lt_of_le_of_ne hpK.2.2 hid⟩
  · intro z hz hzs
    have hz1 : z ≠ 1 := fun he => h1 (he ▸ hz)
    have hzn : riemannZeta z ≠ 0 := by
      intro he
      exact hzs ((mem_zeros h1 z).mpr ⟨hz, he⟩)
    have ha := ZetaLocalMultiplicity.analyticOn_compl_one z (by simpa using hz1)
    exact (hH z hz).differentiableAt.mul (ha.deriv.differentiableAt.div ha.differentiableAt hzn)
  · intro p hp
    have hpK := ((mem_zeros h1 p).mp hp).1
    have hp1 : p ≠ 1 := fun he => h1 (he ▸ hpK)
    obtain ⟨G, hG, he⟩ := ZetaRegularParts.exists_weighted_regular_part hp1 (hH p hpK)
    exact ⟨G, hG.continuousAt, he⟩

theorem power_weighted_rectangle {a b c d x : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hx : 0 < x) (h1 : (1 : ℂ) ∉ closedRect a b c d)
    (hboundary : ∀ z ∈ boundary a b c d, riemannZeta z ≠ 0) :
    boundaryIntegral (fun w => (x : ℂ) ^ w * (deriv riemannZeta w / riemannZeta w)) a b c d =
      (2 * Real.pi * Complex.I) * (zeros a b c d h1).sum
        (fun z => ((analyticOrderAt riemannZeta z).toNat : ℂ) * (x : ℂ) ^ z) := by
  apply weighted_rectangle hab hcd h1 hboundary
  intro z hz
  have hd : Differentiable ℂ (fun w : ℂ => (x : ℂ) ^ w) := fun _ =>
    (Complex.hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hx.ne'))).differentiableAt
  exact hd.analyticAt z

end HardyNearZeros.ZetaRectangleFormula
