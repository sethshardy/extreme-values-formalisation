import HardySupport.RectangleKernel
import HardySupport.FiniteSingularityPatch

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardySupport.RectangleBoundary -/
section


/-! Finite-sum calculus on a positively oriented rectangle boundary. -/
noncomputable section
open MeasureTheory
namespace HardySupport.RectangleBoundary
open RectangleKernel (boundaryIntegral)

def closedRect (a b c d : ℝ) : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
def boundary (a b c d : ℝ) : Set ℂ :=
  {w ∈ closedRect a b c d | w.re = a ∨ w.re = b ∨ w.im = c ∨ w.im = d}

def EdgesIntegrable (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b ∧
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b ∧
  IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d ∧
  IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d

theorem point_mem_closedRect {a b c d x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ closedRect a b c d := by
  change ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ Set.Icc a b ∧
    ((x : ℂ) + (y : ℂ) * Complex.I).im ∈ Set.Icc c d
  simpa using And.intro hx hy

theorem horizontal_mem_boundary {a b c d x y : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hx : x ∈ Set.Icc a b) (hy : y = c ∨ y = d) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ boundary a b c d := by
  rcases hy with hy | hy
  · subst y
    exact ⟨point_mem_closedRect hx ⟨le_rfl, hcd⟩, Or.inr (Or.inr (Or.inl (by simp)))⟩
  · subst y
    exact ⟨point_mem_closedRect hx ⟨hcd, le_rfl⟩, Or.inr (Or.inr (Or.inr (by simp)))⟩

theorem vertical_mem_boundary {a b c d x y : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hy : y ∈ Set.Icc c d) (hx : x = a ∨ x = b) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ boundary a b c d := by
  rcases hx with hx | hx
  · subst x
    exact ⟨point_mem_closedRect ⟨le_rfl, hab⟩ hy, Or.inl (by simp)⟩
  · subst x
    exact ⟨point_mem_closedRect ⟨hab, le_rfl⟩ hy, Or.inr (Or.inl (by simp))⟩

theorem edgesIntegrable_of_continuousAt {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ∀ w ∈ boundary a b c d, ContinuousAt f w) :
    EdgesIntegrable f a b c d := by
  have hh : ∀ y : ℝ, y = c ∨ y = d →
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
    intro y hy
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hfx : ContinuousAt f ((x : ℂ) + (y : ℂ) * Complex.I) :=
      hf _ (horizontal_mem_boundary hab hcd (by simpa only [Set.uIcc_of_le hab] using hx) hy)
    have hpath : ContinuousAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) x := by fun_prop
    have hc : ContinuousAt (fun u : ℝ => f ((u : ℂ) + (y : ℂ) * Complex.I)) x :=
      hfx.tendsto.comp hpath.tendsto
    exact hc.continuousWithinAt
  have hv : ∀ x : ℝ, x = a ∨ x = b →
      IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume c d := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hfy : ContinuousAt f ((x : ℂ) + (y : ℂ) * Complex.I) :=
      hf _ (vertical_mem_boundary hab hcd (by simpa only [Set.uIcc_of_le hcd] using hy) hx)
    have hpath : ContinuousAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * Complex.I) y := by fun_prop
    have hc : ContinuousAt (fun u : ℝ => f ((x : ℂ) + (u : ℂ) * Complex.I)) y :=
      hfy.tendsto.comp hpath.tendsto
    exact hc.continuousWithinAt
  exact ⟨hh c (Or.inl rfl), hh d (Or.inr rfl), hv b (Or.inr rfl), hv a (Or.inl rfl)⟩

theorem integral_congr {f g : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hfg : Set.EqOn f g (boundary a b c d)) :
    boundaryIntegral f a b c d = boundaryIntegral g a b c d := by
  have hh : ∀ y : ℝ, y = c ∨ y = d →
      (∫ x in a..b, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ x in a..b, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro x hx
    exact hfg (horizontal_mem_boundary hab hcd (by simpa only [Set.uIcc_of_le hab] using hx) hy)
  have hv : ∀ x : ℝ, x = a ∨ x = b →
      (∫ y in c..d, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in c..d, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    exact hfg (vertical_mem_boundary hab hcd (by simpa only [Set.uIcc_of_le hcd] using hy) hx)
  unfold boundaryIntegral
  rw [hh c (Or.inl rfl), hh d (Or.inr rfl), hv b (Or.inr rfl), hv a (Or.inl rfl)]

theorem integral_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : EdgesIntegrable f a b c d) (hg : EdgesIntegrable g a b c d) :
    boundaryIntegral (fun w => f w - g w) a b c d =
      boundaryIntegral f a b c d - boundaryIntegral g a b c d := by
  simp only [boundaryIntegral, intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem integral_const_mul (f : ℂ → ℂ) (v : ℂ) (a b c d : ℝ) :
    boundaryIntegral (fun w => v * f w) a b c d = v * boundaryIntegral f a b c d := by
  simp only [boundaryIntegral, intervalIntegral.integral_const_mul]
  ring

theorem integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (a b c d : ℝ)
    (hf : ∀ i ∈ s, EdgesIntegrable (f i) a b c d) :
    boundaryIntegral (fun w => s.sum (fun i => f i w)) a b c d =
      s.sum (fun i => boundaryIntegral (f i) a b c d) := by
  simp only [boundaryIntegral,
    intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).1),
    intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).2.1),
    intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).2.2.1),
    intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).2.2.2),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

end HardySupport.RectangleBoundary
end
end

/-! ## HardySupport.RectangleResidues -/
section



/-! The standard finite simple-pole residue theorem for a rectangle. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HardySupport.RectangleResidues
open RectangleKernel (boundaryIntegral)
open RectangleBoundary
open FiniteSingularityPatch

def principalParts (s : Finset ℂ) (r : ℂ → ℂ) (w : ℂ) : ℂ :=
  s.sum (fun p => r p / (w - p))

theorem principalParts_analyticAt (s : Finset ℂ) (r : ℂ → ℂ) {z : ℂ} (hz : z ∉ s) :
    AnalyticAt ℂ (principalParts s r) z := by
  apply Finset.analyticAt_fun_sum
  intro p hp
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr (by intro he; exact hz (he ▸ hp)))

theorem not_mem_of_boundary {s : Finset ℂ} {a b c d : ℝ}
    (hs : ∀ p ∈ s, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    {z : ℂ} (hz : z ∈ boundary a b c d) : z ∉ s := by
  intro hzs
  obtain ⟨ha, hb, hc, hd⟩ := hs z hzs
  rcases hz.2 with he | he | he | he <;> linarith

theorem integral_principalParts {s : Finset ℂ} (r : ℂ → ℂ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hs : ∀ p ∈ s, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) :
    boundaryIntegral (principalParts s r) a b c d =
      (2 * Real.pi * Complex.I) * s.sum r := by
  have hint : ∀ p ∈ s, EdgesIntegrable (fun w => r p / (w - p)) a b c d := by
    intro p hp
    apply edgesIntegrable_of_continuousAt hab hcd
    intro w hw
    exact continuousAt_const.div (continuousAt_id.sub_const p)
      (sub_ne_zero.mpr (by intro he; exact not_mem_of_boundary hs hw (he ▸ hp)))
  unfold principalParts
  rw [integral_sum s (fun p w => r p / (w - p)) a b c d hint, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [div_eq_mul_inv]
  rw [integral_const_mul, RectangleKernel.integral_kernel (hs p hp).1 (hs p hp).2.1
    (hs p hp).2.2.1 (hs p hp).2.2.2]
  ring

theorem regular_part_of_principalParts {F : ℂ → ℂ} {s : Finset ℂ} {r : ℂ → ℂ}
    {p : ℂ} (hp : p ∈ s) {G : ℂ → ℂ} (hG : ContinuousAt G p)
    (hFG : (fun w => F w - r p / (w - p)) =ᶠ[𝓝[≠] p] G) :
    ∃ H : ℂ → ℂ, ContinuousAt H p ∧
      (fun w => F w - principalParts s r w) =ᶠ[𝓝[≠] p] H := by
  refine ⟨fun w => G w - principalParts (s.erase p) r w,
    hG.sub (principalParts_analyticAt (s.erase p) r (by simp)).continuousAt, ?_⟩
  filter_upwards [hFG] with w hw
  have hsum : principalParts s r w = principalParts (s.erase p) r w + r p / (w - p) :=
    (Finset.sum_erase_add s (fun q => r q / (w - q)) hp).symm
  rw [hsum]
  linear_combination hw

theorem boundaryIntegral_eq_zero_off_finite {G : ℂ → ℂ} {s : Finset ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hG : ContinuousOn G (closedRect a b c d))
    (hd : ∀ z ∈ (Set.Ioo a b ×ℂ Set.Ioo c d) \ (s : Set ℂ), DifferentiableAt ℂ G z) :
    boundaryIntegral G a b c d = 0 := by
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    G (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) (s : Set ℂ) s.countable_toSet
    (by simpa only [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] using hG)
    (by simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hd)
  simpa only [boundaryIntegral, smul_eq_mul] using hh

theorem integral_eq_sum_residues {F : ℂ → ℂ} {s : Finset ℂ} (r : ℂ → ℂ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hs : ∀ p ∈ s, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hF : ∀ z ∈ closedRect a b c d, z ∉ s → DifferentiableAt ℂ F z)
    (hreg : ∀ p ∈ s, ∃ G : ℂ → ℂ, ContinuousAt G p ∧
      (fun w => F w - r p / (w - p)) =ᶠ[𝓝[≠] p] G) :
    boundaryIntegral F a b c d = (2 * Real.pi * Complex.I) * s.sum r := by
  let raw : ℂ → ℂ := fun w => F w - principalParts s r w
  let G := patch raw s
  have hraw : ∀ z ∈ closedRect a b c d, z ∉ s → DifferentiableAt ℂ raw z := by
    intro z hz hzs
    exact (hF z hz hzs).sub (principalParts_analyticAt s r hzs).differentiableAt
  have hGc : ContinuousOn G (closedRect a b c d) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hzs : z ∈ s
    · obtain ⟨g, hg, hfg⟩ := hreg z hzs
      obtain ⟨h, hh, hrawh⟩ := regular_part_of_principalParts hzs hg hfg
      exact continuousAt_patch_of_regular_part hzs hh hrawh
    · exact (hraw z hz hzs).continuousAt.congr_of_eventuallyEq (patch_eventuallyEq_off raw hzs)
  have hGd : ∀ z ∈ (Set.Ioo a b ×ℂ Set.Ioo c d) \ (s : Set ℂ), DifferentiableAt ℂ G z := by
    intro z hz
    have hzK : z ∈ closedRect a b c d := ⟨⟨hz.1.1.1.le, hz.1.1.2.le⟩, ⟨hz.1.2.1.le, hz.1.2.2.le⟩⟩
    exact (hraw z hzK hz.2).congr_of_eventuallyEq (patch_eventuallyEq_off raw hz.2)
  have hz := boundaryIntegral_eq_zero_off_finite hab hcd hGc hGd
  have he : boundaryIntegral G a b c d = boundaryIntegral raw a b c d := by
    apply integral_congr hab hcd
    intro w hw
    exact patch_eq (not_mem_of_boundary hs hw)
  have hFi : EdgesIntegrable F a b c d := edgesIntegrable_of_continuousAt hab hcd
    (fun w hw => (hF w hw.1 (not_mem_of_boundary hs hw)).continuousAt)
  have hPi : EdgesIntegrable (principalParts s r) a b c d :=
    edgesIntegrable_of_continuousAt hab hcd
      (fun w hw => (principalParts_analyticAt s r (not_mem_of_boundary hs hw)).continuousAt)
  rw [he, show raw = (fun w => F w - principalParts s r w) from rfl,
    integral_sub hFi hPi, integral_principalParts r hab hcd hs] at hz
  exact sub_eq_zero.mp hz

end HardySupport.RectangleResidues
end
end
