import Reflection.Jets

namespace Reflection

/-- Adding an actual integer change and its signed reversal. -/
def adjust (n : ℕ) (f g : ℕ → ℤ) (i : ℕ) := f i + g i + star n g i

variable {l i n : ℕ} {c : ℤ} {X G : Family} {f g : ℕ → ℤ}

theorem flip_basis (hi : i < l) (R : ℕ → ℤ) :
    basis l (reverseCycle l R) i = mate (basis l R (turn l i)) := by
  have e := cycle_mate (turn_lt hi) R
  rwa [turn_turn hi] at e

theorem primitive_action (hn : 3*l ∣ n) (low : Lower n l f) (hi : i < l) :
    basis l (jet n l (star n f) 2) i = basis l (reverseCycle l (jet n l f 2)) i := by
  have e : basis l (jet n l (star n f) 2) i = basis l (reverseCycle l (movedRaw n l f)) i := by
    rw [basis,basis,raw_expansion hn (by omega : i < 3*l),
      raw_expansion hn (by omega : i+l < 3*l),raw_expansion hn (by omega : i+2*l < 3*l)]
  rw [e,flip_basis hi,flip_basis hi,moved_basis low (turn_lt hi)]

theorem primitive_fixed (hn : 3*l ∣ n) (low : Lower n l f) (sig : Signed n (-1) f)
    (hc : 0 < c) (rep : Represents l c (jet n l f 2) X) : Invariant l X := by
  apply rep.invariant hc
  intro i hi
  have e : ∀ j < n, star n f j = f j := fun j hj => by rw [star,sig _ hj]; ring
  rw [← primitive_action hn low hi, jet_congr e]

theorem actual_change (hn : 3*l ∣ n) (low : Lower n l g)
    (rep : Represents l c (jet n l g 2) G) (f : ℕ → ℤ) :
    Acts l c (jet n l f 2) G (jet n l (adjust n f g) 2) := by
  refine ⟨_,rep,fun i hi => ?_⟩
  unfold adjust
  rw [jet_add,jet_add,basis_add,basis_add l (fun j => jet n l f 2 j + jet n l g 2 j)
    (reverseCycle l (jet n l g 2)), primitive_action hn low hi]

theorem actual_symmetry (sig : Signed n (-1) f) (g : ℕ → ℤ) :
    Signed n (-1) (adjust n f g) := by
  intro i hi
  simp only [adjust,star,turn_turn hi,sig i hi]
  ring

end Reflection
