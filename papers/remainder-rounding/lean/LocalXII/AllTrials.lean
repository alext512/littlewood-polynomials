import LocalXII.TrialStart

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

variable {P : Batch → ℕ}

def hits (p : Layout P) (t : ℕ) := (range (t%3+1)).image (chosen p t)

theorem trials (p : Layout P) (ht : t < 48) :
    (hits p t).card = t%3+1 ∧ hits p t ⊆ range height ∧ Disjoint (hits p t) (reserve P) := by
  have inj : Set.InjOn (chosen p t) ↑(range (t%3+1)) := by
    intro i hi a ha eq
    by_contra x
    have := spaced ht (mem_range.mp hi) (mem_range.mp ha) x
    have ra := chosen_spec p t a
    have ri := chosen_spec p t i
    omega
  unfold hits
  refine ⟨by rw [card_image_of_injOn inj,card_range],?_,?_⟩
  · intro j h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (chosen_spec p _ _).2.2.1
  · apply disjoint_left.mpr
    intro j h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact (chosen_spec p _ _).2.2.2.1

theorem forty_eight (p : Layout P) (ht : t < 48) :
    let F := hits p t
    let w := word P F
    F.card = t%3+1 ∧
    Obstruction.Signs height w ∧
    (∀ i ∉ reserve P, w i = if i ∈ F then -pattern i else pattern i) ∧
    (∑ j ∈ range height, w j) = 0 ∧
    (∑ j ∈ range height, w j * (j:ℤ)) = 0 ∧
    (∑ j ∈ range height, w j * (-1:ℤ)^(j%2)) = 0 ∧
    (∑ j ∈ range height, w j * (j.choose 2:ℤ)) ≠ 0 := by
  obtain ⟨ct,sub,out⟩ := trials p ht
  exact ⟨ct,signs _ _,fun _ => on_outside P _,four_read p sub (by omega) out⟩

theorem all_trials (l : List Batch) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    ∃ P r, Greedy l P r ∧ ∃ p : Layout P, (reserve P).card = 171864 ∧
    ∀ t < 48,
      let w := word P (hits p t)
      Obstruction.Signs height w ∧
      (∑ j ∈ range height, w j) = 0 ∧
      (∑ j ∈ range height, w j * (j:ℤ)) = 0 ∧
      (∑ j ∈ range height, w j * (-1:ℤ)^(j%2)) = 0 ∧
      (∑ j ∈ range height, w j * (j.choose 2:ℤ)) ≠ 0 := by
  obtain ⟨P,r,g⟩ := completes l
  have p := g.layout nd all
  exact ⟨P,r,g,p,p.reserved.2,fun _ h => ⟨(forty_eight p h).2.1,(forty_eight p h).2.2.2⟩⟩

end Tracks

end Demo

end
end LocalXII
