import Sw.Target

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Reflection
namespace Positions
variable {r n k i : ℕ} {u f : Word} {A B : Finset ℕ}

def Holds (n : ℕ) (f : Word) (A B : Finset ℕ) :=
  Disjoint A B ∧ A ∪ B = range n ∧ (∀ i ∈ A, f i = 1) ∧ (∀ i ∈ B, f i = -1)

theorem canonical (s : Signs n f) :
    Holds n f ((range n).filter fun i => f i=1) ((range n).filter fun i => f i= -1) := by
  refine ⟨disjoint_left.mpr ?_,?_,fun _ h => (mem_filter.mp h).2,fun _ h => (mem_filter.mp h).2⟩
  · intro j a b
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  ext i
  simp only [mem_union,mem_filter,mem_range]
  exact ⟨fun h => h.elim And.left And.left,fun h => (s i h).imp (And.intro h) (And.intro h)⟩

theorem realize (d : Disjoint A B) (h : A ∪ B = range n) : ∃ f, Holds n f A B := by
  refine ⟨fun i => if i ∈ A then 1 else -1,d,h,fun _ a => if_pos a,fun _ b => if_neg ?_⟩
  exact fun a => disjoint_left.mp d a b

theorem Holds.valid (p : Holds n f A B) : Signs n f := by
  intro i hi
  have t := mem_range.mpr hi
  rw [←p.2.1,mem_union] at t
  exact t.imp (p.2.2.1 _) (p.2.2.2 _)

theorem Holds.value (p : Holds n f A B) (i : ℕ) :
    moment n f i = (∑ j ∈ A, (j:ℤ)^i) - (∑ j ∈ B, (j:ℤ)^i) := by
  rw [moment,←p.2.1,sum_union p.1,sub_eq_add_neg,←sum_neg_distrib]
  exact congrArg₂ (·+·) (sum_congr rfl fun j t => by rw [p.2.2.1 j t,one_mul])
    (sum_congr rfl fun j t => by rw [p.2.2.2 j t,neg_one_mul])

theorem Holds.criterion (p : Holds n f A B) :
    (X-1)^r ∣ poly n f ↔ ∀ i < r, (∑ j ∈ A, j^i) = ∑ j ∈ B, j^i := by
  rw [←order_iff,Vanishes]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [p.value,sub_eq_zero]
  norm_cast

end Positions

end
end Shortest.Frequency
