import Reflection.Residues

namespace Reflection

/-- The middle coordinates give precisely the centered triple (B,0,-B). -/
def Pinned (x : Coord) := x = (4,2) ∨ x = (-4,-2)

theorem Pinned.bound {x : Coord} (h : Pinned x) : Close x := by
  rcases h with rfl|rfl <;> unfold Close <;> decide

theorem middle_exact {x : Coord} (a : x.1 = 2*x.2) (h : Shifted x) :
    ∃ t : Coord, t.2 = 0 ∧ Pinned (x + times 18 t + mate (times 18 t)) := by
  rcases h with hz|hz
  · refine ⟨((2-x.2)/18,0),rfl,Or.inl ?_⟩
    ext <;> simp only [mate,times,Prod.fst_add,Prod.snd_add] <;> omega
  · refine ⟨((-2-x.2)/18,0),rfl,Or.inr ?_⟩
    ext <;> simp only [mate,times,Prod.fst_add,Prod.snd_add] <;> omega

/-- At most one independent local adjustment may be nonzero in each
noncentral pair. The fixed position only uses the first coordinate. -/
def Supported (l : ℕ) (T : Family) :=
  (∀ i < l, turn l i < i → T i = 0) ∧ (T (l/2)).2 = 0

def localStep (l : ℕ) (X T : Family) := update l X (fun i => times 18 (T i))

theorem off_center {l i : ℕ} {X T : Family} (h : Supported l T)
    (hi : i < l) (lt : i < turn l i) :
    localStep l X T i = X i + times 18 (T i) := by
  have z := h.1 _ (turn_lt hi) (by rwa [turn_turn hi])
  rw [localStep, update, z, times_zero, mate_zero, add_zero]

theorem center {l : ℕ} (hl : Odd l) (X T : Family) :
    localStep l X T (l/2) =
      X (l/2) + times 18 (T (l/2)) + mate (times 18 (T (l/2))) := by
  rw [localStep,update,(odd_turn hl).2]

end Reflection
