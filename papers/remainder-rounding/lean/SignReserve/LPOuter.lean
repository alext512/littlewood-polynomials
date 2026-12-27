import SignReserve.Recover
import SignReserve.Oracle
import Mathlib.Data.Finset.Sort

namespace SignReserve
open Finset

def outerKeys (S : Finset ℕ) : List ↥S := univ.sort (· ≤ ·)

theorem outer_all (S : Finset ℕ) (i : ↥S) : i ∈ outerKeys S := by simp [outerKeys]

theorem outer_size (S : Finset ℕ) : (outerKeys S).length = S.card := by
  simp [outerKeys]

def outerSolver (Q : Query) (D : DetZ) (r : ℕ) : OuterFn r := fun V S x i =>
  if hi : i ∈ S then
    if solve Q D univ (fun j : ↥S => V j) x (outerKeys S) ⟨i,hi⟩ < 0 then -1 else 1
  else 1

variable {Q : Query} {D : DetZ}

/-- Solve the exterior problem using only an ordered list, Boolean feasibility
and integer determinants. The sign of a zero coordinate is taken positive. -/
theorem outer_exact (q : ExactQuery Q) (d : ExactDet D) (r : ℕ) :
    ShortOuter (outerSolver Q D r) := by
  intro V S a h
  let A (i : ↥S) := V i
  have feas : ∃ f, Mixed univ A a f := by
    obtain ⟨z,cap,rep⟩ := h
    exact ⟨fun i => z i,⟨fun i _ => cap i i.property,
      fun j => (on_subset V S z j).symm.trans (congrFun rep j)⟩⟩
  let f (i : ↥S) : ℝ := solve Q D univ A a (outerKeys S) i
  obtain ⟨⟨ok,rep⟩,num,sm⟩ := solve_spec q d (outer_all S) feas
  let z (i : ℕ) := if h : i ∈ S then f ⟨i,h⟩ else 0
  have ez (i : ↥S) : z i = f i := by simp [z]
  refine ⟨z,fun i hi => ?_,?_,?_,?_,?_⟩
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
  · intro i hi
    simp [outerSolver,near,z,hi,f,A]
  · intro b col rhs
    have low := sm b (fun i => col i i.property) rhs
    rw [funext ez]
    rw [Fintype.card_coe,Fintype.card_fin] at low
    exact low

end SignReserve
