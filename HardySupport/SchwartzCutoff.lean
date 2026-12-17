/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao

Local specialization and compatibility port of Mathlib's Schwartz compact-support
density proof, commit 0867942e5a66912b3b3a2fe9d7f7201ead9bbdde.
The original reference and SHA256 are recorded under validation/.
-/
import Mathlib

noncomputable section
open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace HardySupport.SchwartzCutoff
open SchwartzMap

def multiplier (g : ℝ → ℝ) : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) := by
  classical
  exact if hg : g.HasTemperateGrowth then
    SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℂ →L[ℝ] ℝ →L[ℝ] ℂ) hg
  else 0

theorem multiplier_apply {g : ℝ → ℝ} (hg : g.HasTemperateGrowth) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    multiplier g f x = g x • f x := by
  classical
  unfold multiplier
  rw [dif_pos hg]
  rfl

theorem compact_temperate {g : ℝ → ℝ} (hc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) :
    g.HasTemperateGrowth := (hc.toSchwartzMap hg).hasTemperateGrowth

theorem scaled_temperate {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ε : ℝ) :
    (fun x => φ (ε • x)).HasTemperateGrowth := by
  by_cases hε : ε = 0
  · subst ε
    simpa using Function.HasTemperateGrowth.const (φ 0)
  · exact compact_temperate (hc.comp_smul hε) (hφ.comp (contDiff_const_smul ε))

theorem norm_scaled_derivative {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ε : ℝ) (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun y => g (ε • y)) x‖ =
      ‖ε‖ ^ n * ‖iteratedFDeriv ℝ n g (ε • x)‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (fun y : ℝ => g (ε • y)) = (fun y => g (ε * y)) from rfl,
    iteratedDeriv_comp_const_mul (hg.of_le (by exact_mod_cast le_top)),
    norm_mul, norm_pow, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [smul_eq_mul]

theorem derivative_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ A := by
  let g := hc.toSchwartzMap hφ
  let A : ℝ := ∑ i ∈ range (n + 1), g.seminorm ℝ 0 i
  have hn (i : ℕ) : 0 ≤ g.seminorm ℝ 0 i := apply_nonneg _ _
  refine ⟨A, sum_nonneg (fun i _ => hn i), ?_⟩
  intro i hi x
  have hh : ‖iteratedFDeriv ℝ i φ x‖ ≤ g.seminorm ℝ 0 i := by
    simpa only [pow_zero, one_mul] using le_seminorm ℝ 0 i g x
  exact hh.trans (single_le_sum (fun j _ => hn j) (mem_range.mpr (by omega)))

variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
  (hφ1 : φ =ᶠ[𝓝 0] 1) (f : 𝓢(ℝ, ℂ))

include hφ hc hφ1 in
theorem seminorm_cutoff_limit (k n : ℕ) :
    Tendsto (fun ε : ℝ => (multiplier (fun x => φ (ε • x)) f - f).seminorm ℝ k n)
      (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := derivative_bound hφ hc n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z => φ z - 1) y‖ ≤ A + 1 := by
    intro i hi y
    cases i with
    | zero =>
      simp only [norm_iteratedFDeriv_zero]
      have hh := norm_sub_le (φ y) 1
      have hb := hA 0 hi y
      simp only [norm_iteratedFDeriv_zero, norm_one] at hb hh
      linarith
    | succ i =>
      rw [show (fun z => φ z - 1) = (fun z => φ z + (-1)) by funext z; ring,
        iteratedFDeriv_add_apply' (hφ.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
      exact (hA (i + 1) hi y).trans (by linarith)
  refine squeeze_zero' (g := fun ε => ‖ε‖ *
    (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ => apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y => φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [norm_scaled_derivative (hφ.sub contDiff_const)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(multiplier (fun x => φ (ε • x)) f - f) = fun x => (φ (ε • x) - 1) • f x := by
    funext x
    change multiplier (fun x => φ (ε • x)) f x - f x = _
    rw [multiplier_apply (scaled_temperate hφ hc ε) f x, sub_smul, one_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x => ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have he : (fun y => (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      change (φ (ε • y) - 1) • f y = 0
      have hh : φ (ε • y) = 1 := hφr (ε • y) hy
      rw [hh, sub_self, zero_smul]
    have hz : iteratedFDeriv ℝ n (fun y => (φ (ε • y) - 1) • f y) x = 0 := by
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      exact congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := n)) x
    calc
      _ = (0 : ℝ) := by rw [hz, norm_zero, mul_zero, zero_mul]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (φ (ε • y) - 1) • f y) x‖ *
          (‖ε‖ * ‖x‖) := by gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
          ‖iteratedFDeriv ℝ i (fun y => φ (ε • y) - 1) x‖ *
          (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
        grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
        simp only [mul_sum, sum_mul]
        exact (sum_congr rfl fun _ _ => by ring).le
      _ ≤ _ := by
        gcongr with i hi
        · exact hg i (Nat.le_of_lt_succ (mem_range.mp hi)) x
        · exact le_seminorm ℝ _ _ f x

include hφ hc hφ1 in
theorem cutoff_limit :
    Tendsto (fun ε : ℝ => multiplier (fun x => φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (seminorm_cutoff_limit hφ hc hφ1 f k n).eventually (isOpen_Iio.mem_nhds hδ)

theorem dense_compact_support : Dense {f : 𝓢(ℝ, ℂ) | HasCompactSupport (f : ℝ → ℂ)} := by
  intro f
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine mem_closure_of_tendsto ((cutoff_limit b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := by simpa using hε
  have hcs : HasCompactSupport (fun x : ℝ => b (ε • x)) := b.hasCompactSupport.comp_smul hε0
  have he : (multiplier (fun x => b (ε • x)) f : ℝ → ℂ) = fun x => b (ε • x) • f x := by
    funext x
    exact multiplier_apply (scaled_temperate b.contDiff b.hasCompactSupport ε) f x
  rw [he]
  exact hcs.smul_right

end HardySupport.SchwartzCutoff
