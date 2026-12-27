import SignReserve.PinFace

namespace SignReserve
open Finset
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {B : Finset ι} {A : ι → κ → ℤ} {y : κ → ℤ} {p : Pins ι} {f : ι → ℝ}

theorem MaxPins.pinned (ma : MaxPins B A y p) (e : agrees p f)
    {t : ι × ℤ} (ht : t ∈ p) : t.1 ∈ cold B f := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  have law := ma.2.1 t ht
  rw [movable_iff,e t ht]
  by_cases bi : t.1 ∈ B
  · rw [if_pos bi] at law ⊢
    rw [← Int.cast_abs,law.abs,Int.cast_one]
    exact lt_irrefl _
  · rw [if_neg bi] at law ⊢
    simp [law]

theorem MaxPins.rank (ma : MaxPins B A y p) :
    Independent (pinRows A p) := by
  have feas : ∃ f, Mixed B (pinRows A p) (pinRhs y p) f :=
    ma.1.imp fun _ h => agrees_iff.mpr h
  obtain ⟨z,h,ind⟩ := freeze feas
  obtain ⟨hz,e⟩ := agrees_iff.mp h
  intro c eq
  apply ind c
  rintro (j | j)
  · exact eq j
  · obtain ⟨t,mt,et⟩ := ma.2.2 z hz e j.val j.property
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mt
    have zero := (pin_row A p c i).symm.trans (eq (.inr i))
    rw [et] at zero
    simpa [productRow,lock,mul_ite] using zero

theorem MaxPins.locked (ma : MaxPins B A y p) (e : agrees p f) :
    Independent (lock A (cold B f)) := by
  intro c eq
  apply ma.rank c
  rintro (j | j)
  · exact eq (.inl j)
  · have zero := eq (.inr ⟨_,ma.pinned e (List.get_mem p j)⟩)
    rw [pin_row]
    simpa [productRow,lock,mul_ite] using zero

variable [Fintype κ]

theorem MaxPins.short (ma : MaxPins B A y p) (h : Mixed B A y f) (e : agrees p f) (b : ℕ)
    (ha : ∀ i j, |A i j| ≤ 2^b) (hy : ∀ j, |y j| ≤ 2^b) :
    Short (pointBits (Fintype.card ι) (Fintype.card κ) b) f := by
  have sm := system_short (ma.locked e) (SignReserve.locked h) (lock_height ha (cold B f))
    (frozen_height hy B (cold B f) f)
  apply sm.weaken
  rw [Fintype.card_sum,Fintype.card_coe]
  unfold pointBits systemBits minorBits
  have t := card_le_univ (cold B f)
  exact Nat.mul_le_mul_right _ (by omega)

end
end SignReserve
