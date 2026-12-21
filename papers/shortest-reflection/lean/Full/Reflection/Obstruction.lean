import Reflection.Triple

namespace Reflection

/-- Arithmetic conclusions supplied by the lower-order argument at (15). -/
structure RowLaws (m D : ℕ) (S : ℕ → ℤ) : Prop where
  divide : ∀ i < 3*m, (D : ℤ) ∣ S i
  balance : ∀ i < m, S i + S (i+m) + S (i+2*m) = 0

/-- Divisibility of both ordinary coordinates in every triple. -/
def Differences (m D : ℕ) (S : ℕ → ℤ) :=
  ∀ i < m, 3*(D : ℤ) ∣ S i - S (i+2*m) ∧ 3*(D : ℤ) ∣ S (i+m) - S (i+2*m)

def Triples (m D : ℕ) (S : ℕ → ℤ) :=
  ∀ i < m, Shape D (S i) (S (i+m)) (S (i+2*m))

variable {n m D i : ℕ} {f S : ℕ → ℤ}

theorem triples (h : Layout n m D) (s : Signs n f)
    (a : RowLaws m D (weight n (3*m) f)) :
    Triples m D (weight n (3*m) f) := by
  intro i hi
  obtain ⟨t,ht,c,d,e⟩ := h.counts hi
  apply shape_of_bounds h.scale_pos (size_odd c s) (size_odd d s) _ _ _
    (a.divide _ (by omega)) (a.divide _ (by omega)) (a.balance i hi)
  · apply lt_of_le_of_lt (s.bound _ _)
    rw [c]
    omega
  · apply lt_of_le_of_lt (s.bound _ _)
    rw [d]
    omega
  · apply lt_of_le_of_lt (s.bound _ _)
    rw [e]
    omega

theorem center_swaps (h : Layout n m D) (a : Palindrome n f) :
    weight n (3*m) f (m/2+m) = weight n (3*m) f (m/2) := by
  have r : Signed n 1 f := fun j hj => by rw [one_mul]; exact a j hj
  have hp := h.pos
  exact (r.weights (by omega) (by omega) h.center).trans (one_mul _)

theorem Triples.reject (t : Triples m D S) (hm : 0 < m) (hd : 0 < D) :
    ¬ Differences m D S :=
  fun law => (t 0 hm).difference hd (law 0 hm).1

/-- The arithmetic obstruction at length n, including the middle pair. -/
theorem obstruction (h : Layout n m D) (s : Signs n f)
    (a : RowLaws m D (weight n (3*m) f)) :
    Triples m D (weight n (3*m) f) ∧ ¬ Palindrome n f ∧
      ¬ Differences m D (weight n (3*m) f) := by
  have t := triples h s a
  refine ⟨t,fun r => ?_, t.reject h.pos h.scale_pos⟩
  exact (t _ (odd_turn h.odd).1).opposite h.scale_pos (center_swaps h r).symm

end Reflection
