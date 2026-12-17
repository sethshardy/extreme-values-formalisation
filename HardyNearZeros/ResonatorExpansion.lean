import HardyNearZeros.PaperStatements
import HardySupport.PrimePowerDistance

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.ModelOperations -/
section


/-! Finite algebra of actual twice differentiable models. Each constructor
supplies derivative proofs; no analytic estimate is postulated. -/
noncomputable section
namespace HardyNearZeros.TwiceDifferentiableModel

def add (f g : TwiceDifferentiableModel) : TwiceDifferentiableModel where
  value t := f.value t + g.value t
  first t := f.first t + g.first t
  second t := f.second t + g.second t
  derivative t := (f.derivative t).add (g.derivative t)
  secondDerivative t := (f.secondDerivative t).add (g.secondDerivative t)

def neg (f : TwiceDifferentiableModel) : TwiceDifferentiableModel where
  value t := -f.value t
  first t := -f.first t
  second t := -f.second t
  derivative t := (f.derivative t).neg
  secondDerivative t := (f.secondDerivative t).neg

def scale (a : ℂ) (f : TwiceDifferentiableModel) : TwiceDifferentiableModel where
  value t := a * f.value t
  first t := a * f.first t
  second t := a * f.second t
  derivative t := (f.derivative t).const_mul a
  secondDerivative t := (f.secondDerivative t).const_mul a

def mul (f g : TwiceDifferentiableModel) : TwiceDifferentiableModel where
  value t := f.value t * g.value t
  first t := f.first t * g.value t + f.value t * g.first t
  second t := f.second t * g.value t + 2 * f.first t * g.first t + f.value t * g.second t
  derivative t := (f.derivative t).mul (g.derivative t)
  secondDerivative t := by
    have h := ((f.secondDerivative t).mul (g.derivative t)).add
      ((f.derivative t).mul (g.secondDerivative t))
    convert h using 1 <;> ring

def finiteSum {I : Type*} (s : Finset I) (f : I → TwiceDifferentiableModel) : TwiceDifferentiableModel where
  value t := s.sum (fun i => (f i).value t)
  first t := s.sum (fun i => (f i).first t)
  second t := s.sum (fun i => (f i).second t)
  derivative t := HasDerivAt.fun_sum (fun i hi => (f i).derivative t)
  secondDerivative t := HasDerivAt.fun_sum (fun i hi => (f i).secondDerivative t)

end HardyNearZeros.TwiceDifferentiableModel
end
end

/-! ## HardyNearZeros.ResidueDistance -/
section



/-! A residue majorant for the excluded-prime-power distance in Proposition 1.
Integer residues are retained; no inverse distance to the nearest integer
is used at an integer, where that expression would be singular. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.ResidueDistance

def majorant (d r : ℕ) : ℝ :=
  (if r = 0 then 1 else 0) + (d : ℝ) * (1 / (r : ℝ) + 1 / ((d - r : ℕ) : ℝ))

theorem majorant_nonneg (d r : ℕ) : 0 ≤ majorant d r := by
  unfold majorant
  split_ifs <;> positivity

theorem reciprocal_range_succ (d : ℕ) :
    (∑ r ∈ Finset.range d, 1 / ((r : ℝ) + 1)) = (harmonic d : ℝ) := by
  simp [harmonic, one_div]

theorem reciprocal_reflect {d : ℕ} (hd : 0 < d) :
    (∑ r ∈ Finset.range d, 1 / ((d - r : ℕ) : ℝ)) = (harmonic d : ℝ) := by
  rw [← reciprocal_range_succ, ← Finset.sum_range_reflect (fun r : ℕ => 1 / ((r : ℝ) + 1)) d]
  apply Finset.sum_congr rfl
  intro r hr
  have he : d - r = (d - 1 - r) + 1 := by have := Finset.mem_range.mp hr; omega
  rw [he, Nat.cast_add, Nat.cast_one]

theorem majorant_sum_le {d : ℕ} (hd : 0 < d) :
    (∑ r ∈ Finset.range d, majorant d r) ≤ 3 * (d : ℝ) * (1 + Real.log (d : ℝ)) := by
  have hrec : (∑ r ∈ Finset.range d, 1 / (r : ℝ)) ≤ (harmonic d : ℝ) := by
    have hh : (∑ r ∈ Finset.range d, 1 / (r : ℝ)) ≤
        ∑ r ∈ Finset.range (d + 1), 1 / (r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ d))
        (fun r hr hn => by positivity)
    rw [Finset.sum_range_succ'] at hh
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, div_zero, add_zero, reciprocal_range_succ] using hh
  have h0 : (∑ r ∈ Finset.range d, (if r = 0 then (1 : ℝ) else 0)) = 1 := by simp [hd]
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hh := harmonic_le_one_add_log d
  have he : (∑ r ∈ Finset.range d, majorant d r) =
      1 + (d : ℝ) * ((∑ r ∈ Finset.range d, 1 / (r : ℝ)) + (harmonic d : ℝ)) := by
    simp only [majorant, Finset.sum_add_distrib, ← Finset.mul_sum, h0, reciprocal_reflect hd]
  rw [he]
  nlinarith

theorem integer_residue_separation (a d j : ℕ) (hd : 0 < d) :
    min ((a % d : ℕ) : ℝ) ((d - a % d : ℕ) : ℝ) / (d : ℝ) ≤
      dist ((a : ℝ) / (d : ℝ)) (j : ℝ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hrem : a % d < d := Nat.mod_lt _ hd
  have he : (a : ℝ) = ((a / d : ℕ) : ℝ) * (d : ℝ) + ((a % d : ℕ) : ℝ) := by
    exact_mod_cast (show a = a / d * d + a % d by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod a d).symm)
  have hsub : ((d - a % d : ℕ) : ℝ) = (d : ℝ) - ((a % d : ℕ) : ℝ) :=
    Nat.cast_sub hrem.le
  have hid : (a : ℝ) / (d : ℝ) - (j : ℝ) =
      ((a : ℝ) - (j : ℝ) * (d : ℝ)) / (d : ℝ) := by field_simp
  rw [Real.dist_eq, hid, abs_div, abs_of_pos hdR]
  apply div_le_div_of_nonneg_right _ hdR.le
  rcases le_or_gt j (a / d) with hj | hj
  · have hh : (j : ℝ) * (d : ℝ) ≤ ((a / d : ℕ) : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hdR.le
    exact (min_le_left _ _).trans ((by linarith : ((a % d : ℕ) : ℝ) ≤
      (a : ℝ) - (j : ℝ) * (d : ℝ)).trans (le_abs_self _))
  · have hh : (((a / d : ℕ) : ℝ) + 1) * (d : ℝ) ≤ (j : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hj)) hdR.le
    exact (min_le_right _ _).trans ((by linarith : ((d - a % d : ℕ) : ℝ) ≤
      -((a : ℝ) - (j : ℝ) * (d : ℝ))).trans (neg_le_abs _))

theorem inverse_distance_le (a d : ℕ) (hd : 0 < d) :
    1 / otherPrimePowerDistance ((a : ℝ) / (d : ℝ)) ≤ majorant d (a % d) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases hr : a % d = 0
  · have ha : (a : ℝ) / (d : ℝ) = ((a / d : ℕ) : ℝ) := by
      apply (div_eq_iff hdR.ne').mpr
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr)).symm
    rw [ha]
    have hh := HardySupport.PrimePowerDistance.integer_distance_lower (a / d)
    have hi : 1 / otherPrimePowerDistance (((a / d : ℕ) : ℝ)) ≤ 1 := by
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh).trans_eq (by norm_num)
    refine hi.trans ?_
    unfold majorant
    rw [hr, if_pos rfl]
    exact le_add_of_nonneg_right (by positivity)
  · have hrem : a % d < d := Nat.mod_lt _ hd
    have hrR : 0 < ((a % d : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hsR : 0 < ((d - a % d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrem
    have hmin : 0 < min ((a % d : ℕ) : ℝ) ((d - a % d : ℕ) : ℝ) := lt_min hrR hsR
    have hl : min ((a % d : ℕ) : ℝ) ((d - a % d : ℕ) : ℝ) / (d : ℝ) ≤
        otherPrimePowerDistance ((a : ℝ) / (d : ℝ)) := by
      apply (Metric.le_infDist (HardySupport.PrimePowerDistance.otherPrimePowers_nonempty _)).mpr
      rintro y ⟨p, e, hp, he, rfl, hne⟩
      simpa only [Nat.cast_pow] using integer_residue_separation a d (p ^ e) hd
    have hi := one_div_le_one_div_of_le (div_pos hmin hdR) hl
    rw [one_div_div] at hi
    refine hi.trans ?_
    unfold majorant
    rw [if_neg hr]
    rcases le_total ((a % d : ℕ) : ℝ) ((d - a % d : ℕ) : ℝ) with h | h
    · rw [min_eq_left h]
      have hn : 0 ≤ (d : ℝ) / ((d - a % d : ℕ) : ℝ) := by positivity
      calc
        _ ≤ (d : ℝ) / ((a % d : ℕ) : ℝ) + (d : ℝ) / ((d - a % d : ℕ) : ℝ) :=
          le_add_of_nonneg_right hn
        _ = _ := by ring
    · rw [min_eq_right h]
      have hn : 0 ≤ (d : ℝ) / ((a % d : ℕ) : ℝ) := by positivity
      calc
        _ ≤ (d : ℝ) / ((a % d : ℕ) : ℝ) + (d : ℝ) / ((d - a % d : ℕ) : ℝ) :=
          le_add_of_nonneg_left hn
        _ = _ := by ring

end HardyNearZeros.ResidueDistance
end
end

/-! ## HardyNearZeros.ResidueBlocks -/
section


/-! The coprime residue permutation and finite block covering used in the
remaining distance error of Proposition 1. No analytic input is assumed. -/
noncomputable section
open scoped BigOperators
namespace HardyNearZeros.ResidueBlocks
open ResidueDistance

theorem coprime_residue_sum {d a : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range d, f ((r * a) % d)) = ∑ r ∈ Finset.range d, f r := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let t : Fin d → Fin d := fun r => ⟨(r.val * a) % d, Nat.mod_lt _ hd⟩
  have hinj : Function.Injective t := by
    intro r s hrs
    have hmod : (r.val * a) % d = (s.val * a) % d := congrArg Fin.val hrs
    have hz : (r.val : ZMod d) * (a : ZMod d) = (s.val : ZMod d) * (a : ZMod d) := by
      simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (r.val * a) (s.val * a) d).mpr hmod
    have hz' : (r.val : ZMod d) = (s.val : ZMod d) :=
      (Units.mulRight (ZMod.unitOfCoprime a ha)).injective hz
    have hm := (ZMod.natCast_eq_natCast_iff' r.val s.val d).mp hz'
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] using hm
  have hs := Fintype.sum_bijective t hinj.bijective_of_finite
    (fun r : Fin d => f ((r.val * a) % d)) (fun r : Fin d => f r.val) (fun r => rfl)
  rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ => f ((r * a) % d)) d,
    ← Fin.sum_univ_eq_sum_range f d]
  exact hs

theorem complete_blocks (d a q : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (q * d), f ((k * a) % d)) =
      (q : ℝ) * ∑ r ∈ Finset.range d, f ((r * a) % d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have he : (∑ r ∈ Finset.range d, f (((q * d + r) * a) % d)) =
        ∑ r ∈ Finset.range d, f ((r * a) % d) := by
      apply Finset.sum_congr rfl
      intro r hr
      congr 1
      simp [Nat.add_mul, Nat.add_mod, Nat.mul_mod]
    rw [he, Nat.cast_add, Nat.cast_one]
    ring

theorem coprime_distance_sum_le {d a : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d)
    {K : ℝ} (hK : 1 ≤ K) :
    (∑ k ∈ positiveIntegersUpTo K,
      1 / otherPrimePowerDistance (((k * a : ℕ) : ℝ) / (d : ℝ))) ≤
        3 * (K + (d : ℝ)) * (1 + Real.log (d : ℝ)) := by
  let M := ⌊K⌋₊
  let q := M / d + 1
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ 1 + Real.log (d : ℝ) := by have hh := Real.log_nonneg hd1; linarith
  have hM : M < q * d := by
    have hdiv := Nat.div_add_mod M d
    have hmod := Nat.mod_lt M hd
    dsimp only [q]
    nlinarith
  have hsub : positiveIntegersUpTo K ⊆ Finset.range (q * d) := by
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hk).2.trans_lt hM)
  have hqd : ((q * d : ℕ) : ℝ) ≤ K + (d : ℝ) := by
    have hdiv := Nat.div_mul_le_self M d
    have hf : (M : ℝ) ≤ K := Nat.floor_le (by linarith : 0 ≤ K)
    have hnat : q * d ≤ M + d := by dsimp only [q]; nlinarith
    have hh : ((q * d : ℕ) : ℝ) ≤ (M : ℝ) + (d : ℝ) := by exact_mod_cast hnat
    linarith
  calc
    _ ≤ ∑ k ∈ positiveIntegersUpTo K, majorant d ((k * a) % d) :=
      Finset.sum_le_sum (fun k hk => inverse_distance_le (k * a) d hd)
    _ ≤ ∑ k ∈ Finset.range (q * d), majorant d ((k * a) % d) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk hn => majorant_nonneg _ _)
    _ = (q : ℝ) * ∑ r ∈ Finset.range d, majorant d r := by
      rw [complete_blocks, coprime_residue_sum hd ha]
    _ ≤ (q : ℝ) * (3 * (d : ℝ) * (1 + Real.log (d : ℝ))) :=
      mul_le_mul_of_nonneg_left (majorant_sum_le hd) (Nat.cast_nonneg q)
    _ = 3 * ((q * d : ℕ) : ℝ) * (1 + Real.log (d : ℝ)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqd (by norm_num)) hlog

/-- An absolute constant 3 works before m,n,K, including the integer
residues. This is the finite estimate P1c in the dependency blueprint. -/
theorem distance_sum_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {K : ℝ} (hK : 1 ≤ K) :
    (∑ k ∈ positiveIntegersUpTo K,
      1 / otherPrimePowerDistance (((k * n : ℕ) : ℝ) / (m : ℝ))) ≤
        3 * (K + (m : ℝ)) * (1 + Real.log (m : ℝ)) := by
  obtain ⟨g, d, a, hg, hda, hmg, hng⟩ :=
    Nat.exists_coprime' (m := m) (n := n) (Nat.gcd_pos_of_pos_left n hm)
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, zero_mul] at hmg
    omega
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, zero_mul] at hng
    omega
  have hdm : d ≤ m := by
    calc
      d = d * 1 := by omega
      _ ≤ d * g := Nat.mul_le_mul_left d (by omega : 1 ≤ g)
      _ = m := hmg.symm
  have he (k : ℕ) : ((k * n : ℕ) : ℝ) / (m : ℝ) = ((k * a : ℕ) : ℝ) / (d : ℝ) := by
    rw [hmg, hng]
    push_cast
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    <;> ring
  simp_rw [he]
  refine (coprime_distance_sum_le hd hda.symm hK).trans ?_
  have hdmR : (d : ℝ) ≤ m := by exact_mod_cast hdm
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog := Real.log_le_log (by linarith : 0 < (d : ℝ)) hdmR
  apply mul_le_mul
  · linarith
  · linarith
  · have hh := Real.log_nonneg hd1; linarith
  · positivity

end HardyNearZeros.ResidueBlocks
end
end

/-! ## HardyNearZeros.ResonatorExpansion -/
section


/-! Exact phase and finite-sum identities at manuscript lines 443--445.
No zero formula or analytic estimate is assumed here. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace HardyNearZeros.ResonatorExpansion

def wave (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))

theorem wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_add (x t u : ℝ) : wave x (t + u) = wave x t * wave x u := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_conj (x t : ℝ) : conj (wave x t) = wave x (-t) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem wave_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    wave (x * y) t = wave x t * wave y t := by
  unfold wave
  rw [Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem wave_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    wave (x / y) t = wave x t * wave y (-t) := by
  unfold wave
  rw [Real.log_div hx.ne' hy.ne', Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem critical_power {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ criticalPoint t = (Real.sqrt x : ℂ) * wave x t := by
  have hxn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hs : (Real.sqrt x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]
    norm_num
  rw [criticalPoint, Complex.cpow_add _ _ hxn, ← hs]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hxn, ← Complex.ofReal_log hx.le]
  unfold wave
  congr 1
  ring

theorem inverse_critical_power {k : ℕ} (hk : 0 < k) (t : ℝ) :
    1 / (k : ℂ) ^ criticalPoint t =
      ((1 / Real.sqrt (k : ℝ) : ℝ) : ℂ) * wave k (-t) := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he := critical_power hkp t
  simp only [Complex.ofReal_natCast] at he
  rw [he]
  have hw : wave (k : ℝ) t * wave k (-t) = 1 := by
    rw [← wave_add]
    simp [wave]
  have hs : (Real.sqrt (k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hkp).ne'
  have hn : wave (k : ℝ) t ≠ 0 := by exact Complex.exp_ne_zero _
  push_cast
  field_simp
  exact hw.symm

theorem dirichletPhase_eq (n : ℕ) (t : ℝ) : dirichletPhase n t = wave n (-t) := by
  unfold dirichletPhase wave
  congr 1
  push_cast
  ring

theorem resonator_norm_sq_expansion (N t : ℝ) :
    ((‖resonator N t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        ((resonatorCoeff N m * resonatorCoeff N n : ℝ) : ℂ) *
          (wave m t * wave n (-t)) := by
  classical
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  unfold resonator
  simp only [map_sum, map_mul, Complex.conj_ofReal, dirichletPhase_eq, wave_conj, neg_neg,
    Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem resonator_dirichlet_term (N t : ℝ) {k : ℕ} (hk : 0 < k) :
    ((‖resonator N t‖ ^ 2 : ℝ) : ℂ) / (k : ℂ) ^ criticalPoint t =
      ∑ m ∈ positiveIntegersUpTo N, ∑ n ∈ positiveIntegersUpTo N,
        ((resonatorCoeff N m * resonatorCoeff N n / Real.sqrt (k : ℝ) : ℝ) : ℂ) *
          wave ((m : ℝ) / ((k : ℝ) * (n : ℝ))) t := by
  rw [div_eq_mul_one_div, resonator_norm_sq_expansion, inverse_critical_power hk t]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [wave_div hm0 (mul_pos hk0 hn0), wave_mul hk0 hn0]
  push_cast
  ring

end HardyNearZeros.ResonatorExpansion
end
end
