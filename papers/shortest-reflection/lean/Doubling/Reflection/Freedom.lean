import Reflection.Action
import Reflection.Simultaneous

namespace Reflection

/-- An admissible change before adding its mate. P may retain any side
conditions, for example membership in a fixed additive polynomial ideal. -/
def Available (P : (ℕ → ℤ) → Prop) (n l : ℕ) (c : ℤ) (G : Family) :=
  ∃ g, P g ∧ Lower n l g ∧ Represents l c (jet n l g 2) G

def AdditiveLaw (P : (ℕ → ℤ) → Prop) := ∀ f g, P f → P g → P (fun i => f i + g i)

/-- The only freedom used from (36) is one common direction and arbitrary
simultaneous multiples of 18, before taking the signed reversal. -/
structure Freedom (P : (ℕ → ℤ) → Prop) (n l : ℕ) (c : ℤ) (U : Family) : Prop where
  closed : AdditiveLaw P
  common : Available P n l c U
  localMoves : ∀ T : Family, Available P n l c (fun i => times 18 (T i))

variable {n l : ℕ} {c : ℤ} {X Y U : Family} {f g : ℕ → ℤ} {P : (ℕ → ℤ) → Prop}

theorem Lower.add (a : Lower n l f) (b : Lower n l g) :
    Lower n l (fun i => f i + g i) := by
  intro d hd i hi
  rw [jet_add,basis_add,a _ hd _ hi,b _ hd _ hi,add_zero]

theorem Available.add (a : Available P n l c X) (b : Available P n l c Y)
    (law : AdditiveLaw P) : Available P n l c (fun i => X i + Y i) := by
  obtain ⟨f,pf,lf,sf⟩ := a
  obtain ⟨g,pg,lg,sg⟩ := b
  refine ⟨_,law f g pf pg, lf.add lg, ?_⟩
  intro i hi
  rw [jet_add,basis_add,sf i hi,sg i hi,times_add]

theorem zero_times (x : Coord) : times 0 x = 0 := by
  ext <;> simp [times]

theorem one_times (x : Coord) : times 1 x = x := by
  ext <;> simp [times]

theorem two_times (x : Coord) : times 2 x = x+x := by
  ext <;> simp [times,two_mul]

theorem Freedom.realize (a : Freedom P n l c U) {k : ℤ} (hk : Three k) (T : Family) :
    Available P n l c (change U k T) := by
  unfold change
  have b := a.localMoves T
  rcases hk with rfl|rfl|rfl
  · simpa only [zero_times,zero_add] using b
  · simpa only [one_times] using a.common.add b a.closed
  · simpa only [two_times] using (a.common.add a.common a.closed).add b a.closed

end Reflection
