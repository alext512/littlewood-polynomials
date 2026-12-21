import Reflection.Pairs
import Reflection.Sites

namespace Reflection

/-- For block i the entries come from residue classes i, i+l and i+2l. -/
def basis (l : ℕ) (R : ℕ → ℤ) (i : ℕ) := coords (R i) (R (i+l)) (R (i+2*l))

/-- The basis coordinates of the raw moment are 2c times those of V. -/
def Represents (l : ℕ) (c : ℤ) (R : ℕ → ℤ) (X : Family) :=
  ∀ i < l, basis l R i = times (2*c) (X i)

/-- The signed mate on the cycle, when the word length is divisible by 3l. -/
def reverseCycle (l : ℕ) (R : ℕ → ℤ) (i : ℕ) := -R (turn (3*l) i)

variable {l i : ℕ} {R S : ℕ → ℤ} {c : ℤ} {X : Family}

theorem cycle_mate (hi : i < l) (R : ℕ → ℤ) :
    basis l (reverseCycle l R) (turn l i) = mate (basis l R i) := by
  have a : turn (3*l) (turn l i) = i+2*l := by unfold turn; omega
  have b : turn (3*l) (turn l i+l) = i+l := by unfold turn; omega
  have d : turn (3*l) (turn l i+2*l) = i := by unfold turn; omega
  rw [basis, basis, reverseCycle, reverseCycle, reverseCycle, a,b,d,eq34]

theorem basis_add (l : ℕ) (R S : ℕ → ℤ) (i : ℕ) :
    basis l (fun j => R j + S j) i = basis l R i + basis l S i := by
  ext <;> simp [basis,coords] <;> ring

theorem Represents.mate_of (a : Represents l c R X) (hi : i < l) :
    basis l (reverseCycle l R) i = times (2*c) (mate (X (turn l i))) := by
  have e := cycle_mate (turn_lt hi) R
  rwa [turn_turn hi,a _ (turn_lt hi),mate_times] at e

theorem Represents.invariant (a : Represents l c R X) (hc : 0 < c)
    (inv : ∀ i < l, basis l (reverseCycle l R) i = basis l R i) :
    Invariant l X := by
  intro i hi
  apply times_inj (by positivity : 2*c ≠ 0)
  rw [← a _ (turn_lt hi), ← inv _ (turn_lt hi), a.mate_of (turn_lt hi), turn_turn hi]

theorem times_add (x y : Coord) (a : ℤ) : times a (x+y) = times a x + times a y := by
  ext <;> simp [times,mul_add]

/-- Equality in power coordinates only. The underlying triples can
differ by any constant before and after the adjustment. -/
def Acts (l : ℕ) (c : ℤ) (R : ℕ → ℤ) (G : Family) (S : ℕ → ℤ) :=
  ∃ E, Represents l c E G ∧ ∀ i < l, basis l S i =
    basis l (fun j => R j + E j + reverseCycle l E j) i

theorem Represents.after {G : Family} (a : Represents l c R X) (step : Acts l c R G S) :
    Represents l c S (update l X G) := by
  obtain ⟨E,g,es⟩ := step
  intro i hi
  rw [es i hi, basis_add, basis_add, a _ hi, g _ hi, g.mate_of hi, update,
    times_add, times_add]

end Reflection
