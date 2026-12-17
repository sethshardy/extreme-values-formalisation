import HardySupport.EulerProducts

/-!
# Coprime convolution, explicit cutoffs, and a gain-product Rankin bound

The results have only elementary hypotheses;
no estimate on primes, zeros, or an analytic construction is postulated here.
-/

noncomputable section
namespace HardySupport

/-- Dirichlet convolution agrees with the sum of the prime weights on
squarefree arguments. This uses Mathlib's squarefree convolution identity. -/
theorem sfCoeff_add_of_squarefree (a b : Nat -> Real) {n : Nat}
    (hn : Squarefree n) :
    sfCoeff (fun p => a p + b p) n = (sfFunction a * sfFunction b) n := by
  classical
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simpa using hn
  have h := (sfFunction_isMultiplicative a).prodPrimeFactors_add_of_squarefree
    (sfFunction_isMultiplicative b) hn
  rw [ArithmeticFunction.prodPrimeFactors_apply hn0] at h
  rw [sfCoeff_of_squarefree _ hn]
  calc
    n.primeFactors.prod (fun p => a p + b p) =
        n.primeFactors.prod (fun p => (sfFunction a + sfFunction b) p) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [ArithmeticFunction.add_apply,
        sfCoeff_prime a (Nat.prime_of_mem_primeFactors hp),
        sfCoeff_prime b (Nat.prime_of_mem_primeFactors hp)]
    _ = (sfFunction a * sfFunction b) n := h

/-- The coprimality restriction is essential: it removes repeated primes.
This identity also handles nonsquarefree arguments and zero. -/
theorem sfCoeff_add_coprime_convolution (a b : Nat -> Real) (n : Nat) :
    sfCoeff (fun p => a p + b p) n =
      n.divisorsAntidiagonal.sum (fun dm =>
        if Nat.Coprime dm.1 dm.2 then sfCoeff a dm.1 * sfCoeff b dm.2 else 0) := by
  classical
  by_cases hn : Squarefree n
  · rw [sfCoeff_add_of_squarefree a b hn, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro dm hdm
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hdm).1
    have hsq : Squarefree (dm.1 * dm.2) := by rwa [hmul]
    have hc := Nat.coprime_of_squarefree_mul hsq
    simp only [sfFunction_apply, if_pos hc]
  · rw [sfCoeff_of_not_squarefree _ hn]
    symm
    apply Finset.sum_eq_zero
    intro dm hdm
    split_ifs with hc
    · have hmul := (Nat.mem_divisorsAntidiagonal.mp hdm).1
      by_cases hleft : Squarefree dm.1
      · have hright : ¬ Squarefree dm.2 := by
          intro hr
          apply hn
          rw [<- hmul]
          exact (Nat.squarefree_mul hc).mpr ⟨hleft, hr⟩
        simp [sfCoeff_of_not_squarefree b hright]
      · simp [sfCoeff_of_not_squarefree a hleft]
    · rfl

private theorem Ioc_zero_eq_Icc_one (K : Nat) :
    Finset.Ioc 0 K = Finset.Icc 1 K := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Reindex an arbitrary finite sum by the product of its two positive indices.
The proof explicitly deals with empty intervals and the cutoff endpoints. -/
theorem sum_divisor_pairs (F : Nat -> Nat -> Real) (K : Nat) :
    (Finset.Icc 1 K).sum (fun n =>
      n.divisorsAntidiagonal.sum (fun dm => F dm.1 dm.2)) =
    (Finset.Icc 1 K).sum (fun d => (Finset.Icc 1 K).sum
      (fun m => if d * m <= K then F d m else 0)) := by
  classical
  let s := Finset.Icc 1 K
  have hconvert : ∀ n ∈ s, n.divisorsAntidiagonal =
      (s.product s).filter (fun dm => dm.1 * dm.2 = n) := by
    intro n hn
    have hpos : 1 <= n := (Finset.mem_Icc.mp hn).1
    have hle : n <= K := (Finset.mem_Icc.mp hn).2
    ext dm
    constructor
    · intro hdm
      obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
      have hd : 1 ≤ dm.1 := by nlinarith
      have hm : 1 ≤ dm.2 := by nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd, by nlinarith⟩, Finset.mem_Icc.mpr ⟨hm, by nlinarith⟩⟩, hmul⟩
    · intro hdm
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hdm).2, by omega⟩
  calc
    s.sum (fun n => n.divisorsAntidiagonal.sum (fun dm => F dm.1 dm.2)) =
        s.sum (fun n => (s.product s).sum (fun dm =>
          if dm.1 * dm.2 = n then F dm.1 dm.2 else 0)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hconvert n hn, Finset.sum_filter]
    _ = (s.product s).sum (fun dm => s.sum (fun n =>
          if dm.1 * dm.2 = n then F dm.1 dm.2 else 0)) := Finset.sum_comm
    _ = (s.product s).sum (fun dm =>
          if dm.1 * dm.2 <= K then F dm.1 dm.2 else 0) := by
      apply Finset.sum_congr rfl
      intro dm hdm
      rcases Finset.mem_product.mp hdm with ⟨hd, hm⟩
      have hd1 : 1 <= dm.1 := (Finset.mem_Icc.mp hd).1
      have hm1 : 1 <= dm.2 := (Finset.mem_Icc.mp hm).1
      have hprod1 : 1 <= dm.1 * dm.2 := by nlinarith
      by_cases hle : dm.1 * dm.2 <= K
      · rw [if_pos hle]
        have hmem : dm.1 * dm.2 ∈ s := Finset.mem_Icc.mpr ⟨hprod1, hle⟩
        calc
          s.sum (fun n => if dm.1 * dm.2 = n then F dm.1 dm.2 else 0) =
              (if dm.1 * dm.2 = dm.1 * dm.2 then F dm.1 dm.2 else 0) := by
            apply Finset.sum_eq_single (dm.1 * dm.2)
            · intro n _ hne
              exact if_neg (Ne.symm hne)
            · intro hnot
              exact (hnot hmem).elim
          _ = F dm.1 dm.2 := if_pos rfl
      · rw [if_neg hle]
        apply Finset.sum_eq_zero
        intro n hn
        apply if_neg
        intro heq
        apply hle
        rw [heq]
        exact (Finset.mem_Icc.mp hn).2
    _ = s.sum (fun d => s.sum (fun m =>
          if d * m <= K then F d m else 0)) := Finset.sum_product _ _ _

/-- Natural floor and real division express the same hyperbolic cutoff. -/
theorem cutoff_product_filter {X : Real} (hX : 0 <= X) {d : Nat} (hd : 1 <= d) :
    (Finset.Icc 1 (Nat.floor X)).filter (fun m => d * m <= Nat.floor X) =
      Finset.Icc 1 (Nat.floor (X / (d : Real))) := by
  classical
  have hdR : 0 < (d : Real) := by exact_mod_cast (show 0 < d by omega)
  have hdiv : 0 <= X / (d : Real) := div_nonneg hX hdR.le
  ext m
  constructor
  · intro hm
    rcases Finset.mem_filter.mp hm with ⟨hmem, hprod⟩
    apply Finset.mem_Icc.mpr
    refine ⟨(Finset.mem_Icc.mp hmem).1, ?_⟩
    apply Nat.le_floor
    apply (le_div_iff₀ hdR).mpr
    have hc := (Nat.le_floor_iff hX).mp hprod
    simpa only [Nat.cast_mul, mul_comm] using hc
  · intro hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmf⟩
    have hc := (Nat.le_floor_iff hdiv).mp hmf
    have hcm := (le_div_iff₀ hdR).mp hc
    have hprod : d * m <= Nat.floor X := by
      apply Nat.le_floor
      simpa only [Nat.cast_mul, mul_comm] using hcm
    have hmle : m <= Nat.floor X := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmle⟩, hprod⟩

/-- The hyperbolic coprime sum appearing in the resonator argument. -/
def coprimeGain (a b : Nat -> Real) (X : Real) : Real :=
  (Finset.Icc 1 (Nat.floor X)).sum (fun d => sfCoeff a d *
    ((Finset.Icc 1 (Nat.floor (X / (d : Real)))).filter
      (fun m => Nat.Coprime d m)).sum (sfCoeff b))

/-- No reindexing identity is hidden in a hypothesis: the double sum really is
one squarefree multiplicative sum with prime weight a(p)+b(p). -/
theorem coprimeGain_eq_cutoff (a b : Nat -> Real) {X : Real} (hX : 0 <= X) :
    coprimeGain a b X =
      (Finset.Icc 1 (Nat.floor X)).sum (sfCoeff (fun p => a p + b p)) := by
  classical
  symm
  calc
    (Finset.Icc 1 (Nat.floor X)).sum (sfCoeff (fun p => a p + b p)) =
        (Finset.Icc 1 (Nat.floor X)).sum (fun n => n.divisorsAntidiagonal.sum
          (fun dm => if Nat.Coprime dm.1 dm.2 then
            sfCoeff a dm.1 * sfCoeff b dm.2 else 0)) := by
      apply Finset.sum_congr rfl
      intro n _
      exact sfCoeff_add_coprime_convolution a b n
    _ = (Finset.Icc 1 (Nat.floor X)).sum (fun d =>
        (Finset.Icc 1 (Nat.floor X)).sum (fun m =>
          if d * m <= Nat.floor X then
            (if Nat.Coprime d m then sfCoeff a d * sfCoeff b m else 0) else 0)) :=
      sum_divisor_pairs (fun d m =>
        if Nat.Coprime d m then sfCoeff a d * sfCoeff b m else 0) (Nat.floor X)
    _ = coprimeGain a b X := by
      unfold coprimeGain
      apply Finset.sum_congr rfl
      intro d hd
      rw [<- Finset.sum_filter, cutoff_product_filter hX (Finset.mem_Icc.mp hd).1]
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]

/-- Exact Euler-product truncation bound for the coprime gain. -/
theorem coprimeGain_rankin (a b : Nat -> Real) (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime)
    (has : ∀ p, p ∉ s -> a p = 0)
    (hbs : ∀ p, p ∉ s -> b p = 0)
    (ha : ∀ p, 0 <= a p) (hb : ∀ p, 0 <= b p)
    {X sigma : Real} (hX : 0 < X) (hsigma : 0 <= sigma) :
    0 <= s.prod (fun p => 1 + a p + b p) - coprimeGain a b X ∧
    s.prod (fun p => 1 + a p + b p) - coprimeGain a b X <=
      X ^ (-sigma) * s.prod (fun p => 1 + (a p + b p) * (p : Real) ^ sigma) := by
  rw [coprimeGain_eq_cutoff a b hX.le]
  simpa only [add_assoc] using sfCoeff_rankin (fun p => a p + b p) s hs
      (fun p hp => by dsimp; rw [has p hp, hbs p hp]; ring)
    (fun p => add_nonneg (ha p) (hb p)) hX hsigma

end HardySupport
