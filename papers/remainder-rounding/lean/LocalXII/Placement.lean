import LocalXII.NextStride

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
attribute [local irreducible] Finset.univ
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

/-- The order of the input list is reverse insertion order. -/
inductive Greedy : List Batch → (Batch → ℕ) → ℕ → Prop
  | start : Greedy [] (fun _ => 0) 0
  | next {P : Batch → ℕ} {r t : ℕ} {b : Batch} {l : List Batch}
      (past : Greedy l P r) (first : First l.toFinset P r b.1 t) :
      Greedy (b::l) (Function.update P b t) t

variable {l : List Batch} {P : Batch → ℕ} {r : ℕ}

theorem completes (l : List Batch) : ∃ P r, Greedy l P r := by
  induction l with
  | nil => exact ⟨_,_,Greedy.start⟩
  | cons b l ih =>
    obtain ⟨P,r,done⟩ := ih
    obtain ⟨_,first⟩ := next_free l.toFinset P r b.1
    exact ⟨_,_,.next done first⟩

theorem Greedy.success (g : Greedy l P r) (nd : l.Nodup) : Good l.toFinset P r := by
  induction g with
  | start => exact ⟨by simp,by simp,by simp⟩
  | next _ f ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    exact augment (ih d) (by simpa) f

def Layout (P : Batch → ℕ) := ∃ r, Good univ P r

theorem Greedy.layout (g : Greedy l P r) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    Layout P := by
  have eq : l.toFinset = univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
  exact ⟨r,eq ▸ g.success nd⟩

theorem Layout.small (p : Layout P) (a : Batch) : P a ≤ top := by
  obtain ⟨r,h⟩ := p
  apply (h.bound a (mem_univ a)).2.trans
  simpa [top,Batch,Anchor,Fintype.card_prod] using h.budget

theorem Layout.nodup (p : Layout P) : Function.Injective (spot P) := by
  obtain ⟨_,h⟩ := p
  exact fun u v => h.inj u v (mem_univ u.1) (mem_univ v.1)

theorem Layout.inside (p : Layout P) (u : Item) :
    0 ≤ spot P u ∧ spot P u < (13:ℤ)^30 :=
  Tracks.inside u.1.1 _ (p.small _) u.2

def idx (P : Batch → ℕ) (u : Wire) := 4 * (spot P u.1).toNat + u.2.val

def reserve (P : Batch → ℕ) := univ.image (idx P)

theorem Layout.width (p : Layout P) (u : Wire) : idx P u < height := by
  have h := p.inside u.1
  unfold idx height
  omega

theorem Layout.unique (p : Layout P) : Function.Injective (idx P) := by
  intro u v e
  have f := p.inside u.1
  have g := p.inside v.1
  unfold idx at e
  exact Prod.ext (p.nodup (by omega)) (Fin.ext (by omega))

theorem Layout.reserved (p : Layout P) :
    reserve P ⊆ range height ∧ (reserve P).card = 171864 := by
  constructor
  · intro j hj
    rw [reserve,mem_image] at hj
    obtain ⟨u,_,rfl⟩ := hj
    exact mem_range.mpr (p.width _)
  · rw [reserve,card_image_of_injective _ p.unique,card_univ]
    simp [Wire,Item,Batch,Anchor,Fintype.card_prod]

end Tracks

end Demo

end
end LocalXII
