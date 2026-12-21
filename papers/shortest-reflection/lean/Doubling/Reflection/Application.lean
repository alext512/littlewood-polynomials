import Reflection.Quadratic
import Reflection.PowerBasis

namespace Reflection

/-- A raw-moment application with the precise unpaired freedoms from (36)
and residue data from (35). The choice of admissibility predicate is free. -/
def Adjustment (n l : ℕ) (c : ℤ) :=
  ∀ (P : (ℕ → ℤ) → Prop) (f : ℕ → ℤ) (V : Family),
    Signed n (-1) f → Lower n l f → Represents l c (jet n l f 2) V →
    EvenPairs l V → Residue l V → Freedom P n l c (generator l) →
    ∃ g, P g ∧ Signed n (-1) (adjust n f g) ∧ Lower n l (adjust n f g) ∧
      ∀ j < 3*l, |project l (jet n l (adjust n f g) 2) j| ≤ 12*(c : ℝ)

theorem at_power {n l : ℕ} {c : ℤ} (e : ∃ t : ℕ, l = 3^t)
    (hn : 3*l ∣ n) (hc : 0 < c) : Adjustment n l c := by
  intro P f V sig low rep ev r free
  have hl : Odd l := by
    obtain ⟨t,rfl⟩ := e
    exact (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  exact eq35 hl hn hc sig low rep (r.regular e ev) (common_direction e) free

theorem at_scale {n : ℕ} (h : n % (6*2187) = 2*2187) :
    Adjustment n 729 (3^(3*38587+31)) := by
  have hn : 3*729 ∣ n := by omega
  exact at_power ⟨6,by decide⟩ hn (pow_pos (by decide : (0:ℤ) < 3) _)

end Reflection
