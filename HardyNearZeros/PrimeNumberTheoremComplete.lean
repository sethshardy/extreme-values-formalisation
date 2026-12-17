import HardySupport.WienerIkehara
import HardyNearZeros.MertensInterval
import HardyNearZeros.PaperStatements

/-! Qualitative PNT from the Wiener--Ikehara theorem, the existing
Chebyshev bound and Mathlib's continuous pole-corrected Mangoldt series.
No RH or GRH assumption occurs. -/
noncomputable section
namespace HardyNearZeros.PrimeNumberTheoremComplete
open Set Filter
open scoped Topology

theorem chebyshev_bound (n : ℕ) :
    (∑ i ∈ Finset.range n, ArithmeticFunction.vonMangoldt i) ≤ mangoldtChebyshevConstant * n := by
  have hh := mangoldt_prefix_le n
  have he : (∑ i ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt i) =
      HardySupport.AbelUpper.prefix (fun k => ArithmeticFunction.vonMangoldt (k + 1)) n := by
    rw [Finset.sum_range_succ']
    simp [HardySupport.AbelUpper.prefix]
  have hs : (∑ i ∈ Finset.range n, ArithmeticFunction.vonMangoldt i) ≤
      ∑ i ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact ArithmeticFunction.vonMangoldt_nonneg
  rw [he] at hs
  exact hs.trans hh

def poleRemainder : ℂ → ℂ := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1

theorem remainder_continuous : ContinuousOn poleRemainder {s : ℂ | 1 ≤ s.re} :=
  ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux 1

theorem remainder_eq : EqOn poleRemainder
    (fun s => LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s - 1 / (s - 1))
    {s : ℂ | 1 < s.re} := by
  intro s hs
  have hh := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
  unfold poleRemainder
  rw [hh]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, one_div]
  congr 1
  apply LSeries_congr
  intro n _
  simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 1]

theorem psi_ratio_limit : Tendsto
    (fun x : ℝ => (∑ n ∈ positiveIntegersUpTo x, ArithmeticFunction.vonMangoldt n) / x)
    atTop (𝓝 1) := by
  have hh := WienerIkehara.tendsto_sum_div chebyshev_bound remainder_continuous remainder_eq
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have he (x : ℝ) : (∑ n ∈ Finset.Icc 0 (Nat.floor x), ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ positiveIntegersUpTo x, ArithmeticFunction.vonMangoldt n := by
    unfold positiveIntegersUpTo
    have hs : Finset.Icc 0 (Nat.floor x) = insert 0 (Finset.Icc 1 (Nat.floor x)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp)]
    simp
  simpa only [he] using hh

theorem prime_number_theorem : ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, 2 ≤ X0 ∧
    ∀ x : ℝ, X0 ≤ x →
      |(∑ n ∈ positiveIntegersUpTo x, ArithmeticFunction.vonMangoldt n) - x| ≤ ε * x := by
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp psi_ratio_limit ε hε
  refine ⟨max 2 M, le_max_left _ _, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith [le_max_left (2 : ℝ) M]
  have hh := hM x ((le_max_right _ _).trans hx)
  rw [Real.dist_eq] at hh
  have he : (∑ n ∈ positiveIntegersUpTo x, ArithmeticFunction.vonMangoldt n) / x - 1 =
      ((∑ n ∈ positiveIntegersUpTo x, ArithmeticFunction.vonMangoldt n) - x) / x := by
    field_simp
  rw [he, abs_div, abs_of_pos hx0] at hh
  exact (div_le_iff₀ hx0).mp hh.le

end HardyNearZeros.PrimeNumberTheoremComplete
