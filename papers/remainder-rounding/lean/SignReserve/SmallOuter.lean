import SignReserve.SmallPoint
import SignReserve.Exterior

namespace SignReserve
open Finset
noncomputable section

variable {r : ℕ} {S : Finset ℕ} {V : ℕ → ZV r} {a : ZV r}

theorem on_subset (V : ℕ → ZV r) (S : Finset ℕ) (f : ℕ → ℝ) (j : Fin r) :
    (∑ i ∈ S, f i • realCol V i) j =
      productRow (fun i : ↥S => V i) (fun i : ↥S => f i) j := by
  rw [sum_apply,productRow]
  apply sum_bij (fun i hi => (⟨i,hi⟩ : ↥S))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · exact fun i _ => ⟨i,i.property,rfl⟩
  · exact fun _ _ => rfl

theorem small_outer (h : Box V S 1 (toR a)) :
    ∃ z : ℕ → ℝ, (∀ i ∈ S, |z i| ≤ 1) ∧ ∑ i ∈ S, z i • realCol V i = toR a ∧
      (interior S z).card ≤ r ∧
      ∀ b : ℕ, (∀ i ∈ S, ∀ j, |V i j| ≤ 2^b) → (∀ j, |a j| ≤ 2^b) →
      Short (pointBits S.card r b) (fun i : ↥S => z i) := by
  classical
  let A (i : ↥S) := V i
  have feas : ∃ f, Mixed univ A a f := by
    obtain ⟨z,cap,rep⟩ := h
    exact ⟨fun i => z i,⟨fun i _ => cap i i.property,
      fun j => (on_subset V S z j).symm.trans (congrFun rep j)⟩⟩
  obtain ⟨f,⟨ok,rep⟩,num,sm⟩ := small_point feas
  let z (i : ℕ) := if h : i ∈ S then f ⟨i,h⟩ else 0
  have ez (i : ↥S) : z i = f i := by simp [z]
  refine ⟨z,fun i hi => ?_,?_,?_,?_⟩
  · rw [show z i = f ⟨i,hi⟩ from ez ⟨i,hi⟩]
    exact ok _ (mem_univ _)
  · ext j
    rw [on_subset,funext ez]
    exact rep j
  · rw [Fintype.card_fin] at num
    have sub : interior S z ⊆ (movable univ f).image Subtype.val := by
      intro i hi
      obtain ⟨si,small⟩ := mem_filter.mp hi
      refine mem_image.mpr ⟨⟨i,si⟩,?_,rfl⟩
      simp only [movable_iff,mem_univ,if_true]
      rwa [← ez]
    exact (card_le_card sub).trans (card_image_le.trans num)
  · intro b col rhs
    have low := sm b (fun i => col i i.property) rhs
    rw [funext ez]
    rw [Fintype.card_coe,Fintype.card_fin] at low
    exact low

end
end SignReserve
