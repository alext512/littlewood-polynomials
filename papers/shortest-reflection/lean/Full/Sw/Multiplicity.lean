import Sw.Profiles

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {i j : ℕ} {a b : Bool} {z f : Word}

/-- Distinction is required within the word, regardless of extensions after n. -/
def ManyAt (n r : ℕ) (y : ClassVector) :=
  ∃ g : (Fin (n/2^300) → Bool) → Word,
    (∀ a, Signs n (g a) ∧ Exact n r (g a) ∧ actual n (g a) = y) ∧
    ∀ a b, (∀ i < n, g a i = g b i) → a = b

theorem many_if {n r : ℕ} {y : ClassVector}
    (p : ∀ E u, Requests n E u →
      ∃ f, Signs n f ∧ Exact n r f ∧ actual n f = y ∧ Follows E u f) :
    ManyAt n r y := by
  let m := n/2^300
  let read (x : Fin m → Bool) : Word :=
    fun i => if h : i < m then (if x ⟨i,h⟩ then 1 else -1) else 0
  have b : m ≤ n := Nat.div_le_self _ _
  have ok (x : Fin m → Bool) : Requests n (range m) (read x) := by
    refine ⟨range_mono b,?_,?_⟩
    · intro i hi
      unfold read
      rw [dif_pos (mem_range.mp hi)]
      split <;> simp
    rw [card_range]
    exact Nat.mul_div_le n _
  choose g h using fun x => p _ _ (ok x)
  refine ⟨g,fun a => ⟨(h a).1,(h a).2.1,(h a).2.2.1⟩,?_⟩
  intro a c eq
  funext i
  have m' : i.val ∈ range m := mem_range.mpr i.isLt
  have v := eq i (i.isLt.trans_le b)
  rw [(h a).2.2.2 _ m',(h c).2.2.2 _ m'] at v
  unfold read at v
  rw [dif_pos i.isLt,dif_pos i.isLt] at v
  cases t : a i <;> cases u : c i <;> simp [t,u] at v ⊢

theorem many_profiles (y : ClassVector) (p : attained y) : ManyAt (3*large) 1028812403774 y :=
  many_if fun _ _ => retain_profile p

theorem all_profiles :
    Nat.card {y // attained y} = 2^29792 ∧
    (∀ y, attained y ↔ ∃! x : Choice31, pattern x = y) ∧
    (∀ y, attained y → ManyAt (3*large) 1028812403774 y) := by
  refine ⟨pattern_count,?_,many_profiles⟩
  intro y
  constructor
  · intro p
    obtain ⟨x,h⟩ := no_more p
    exact ⟨x,h,fun z l => different (l.trans h.symm)⟩
  rintro ⟨x,rfl,_⟩
  exact patterns x

end
end Shortest.Frequency
