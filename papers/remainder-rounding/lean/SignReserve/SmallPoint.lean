import SignReserve.Freeze

namespace SignReserve
open Finset
noncomputable section

def pointBits (m k b : ℕ) := systemBits m (k+m) b

variable {ι κ : Type} [DecidableEq ι] {b : ℕ}
    {B : Finset ι} {f : ι → ℝ} {A : ι → κ → ℤ} {y : κ → ℤ}

theorem lock_height (ha : ∀ i j, |A i j| ≤ 2^b) (C : Finset ι)
    (i : ι) (j : κ ⊕ ↥C) : |lock A C i j| ≤ 2^b := by
  cases j with
  | inl j => exact ha i j
  | inr j =>
    have t : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
    rw [lock]
    split <;> simp only [abs_zero,abs_one] <;> omega

theorem frozen_height (hy : ∀ j, |y j| ≤ 2^b) (B C : Finset ι) (f : ι → ℝ)
    (j : κ ⊕ ↥C) : |frozen B C f y j| ≤ 2^b := by
  cases j with
  | inl j => exact hy j
  | inr j =>
    rw [frozen]
    split
    · rw [(near_bit _).abs]; exact one_le_pow₀ (by decide)
    · rw [abs_zero]; positivity

theorem pointBits_mono {m k m' k' : ℕ} (a : m ≤ m') (c : k ≤ k') (b : ℕ) :
    pointBits m k b ≤ pointBits m' k' b :=
  Nat.mul_le_mul (Nat.add_le_add a (Nat.add_le_add_right (Nat.add_le_add c a) _)) a

/-- Bounded and unrestricted variables may be used together. The same point
satisfies all input-height bounds. -/
theorem small_point [Fintype ι] [Fintype κ] (feas : ∃ f, Mixed B A y f) :
    ∃ f, Mixed B A y f ∧ (movable B f).card ≤ Fintype.card κ ∧
      ∀ b : ℕ, (∀ i j, |A i j| ≤ 2^b) → (∀ j, |y j| ≤ 2^b) →
      Short (pointBits (Fintype.card ι) (Fintype.card κ) b) f := by
  obtain ⟨f,ok,ind⟩ := freeze feas
  refine ⟨f,ok,locked_count ind,fun b ha hy => ?_⟩
  have sm := system_short ind (locked ok) (lock_height ha (cold B f))
    (frozen_height hy B (cold B f) f)
  apply sm.weaken
  rw [Fintype.card_sum,Fintype.card_coe]
  unfold pointBits systemBits minorBits
  have t := card_le_univ (cold B f)
  exact Nat.mul_le_mul_right _ (by omega)

end
end SignReserve
