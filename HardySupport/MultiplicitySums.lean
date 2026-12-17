import HardySupport.MultiplicityEnumeration

/-! Finite indexed sums depend only on the multiplicities of their values. -/
noncomputable section

namespace HardySupport.MultiplicitySums

theorem sum_eq_weighted {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {n : ℕ} (f : Fin n → α) (S : Finset α) (m : α → ℕ)
    (hf : ∀ j, f j ∈ S)
    (hm : ∀ a ∈ S, (Finset.univ.filter (fun j => f j = a)).card = m a)
    (F : α → M) :
    ∑ j, F (f j) = ∑ a ∈ S, m a • F a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (fun j _ => hf j) F]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_const, hm a ha]

theorem card_eq_sum {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (S : Finset α) (m : α → ℕ) (hf : ∀ j, f j ∈ S)
    (hm : ∀ a ∈ S, (Finset.univ.filter (fun j => f j = a)).card = m a) :
    n = ∑ a ∈ S, m a := by
  simpa using sum_eq_weighted f S m hf hm (fun _ => (1 : ℕ))

end HardySupport.MultiplicitySums
