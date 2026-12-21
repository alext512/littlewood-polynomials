import Reflection.Pairs

namespace Reflection

/-- The centered residue window has width 18. -/
def representative (a : ℤ) := (a+8)%18 - 8

theorem rep_facts (a : ℤ) :
    -8 ≤ representative a ∧ representative a ≤ 9 ∧ (representative a - a)%18 = 0 := by
  unfold representative
  omega

/-- Repair exactly the exceptional pair in the nine-entry table. -/
def repair (a b : ℤ) : Coord := (a, if a = -8 ∧ b = 8 then -10 else b)

theorem nine {a b : ℤ} (ha : a = -8 ∨ a = -2 ∨ a = 4) (hb : b = -4 ∨ b = 2 ∨ b = 8) :
    Close (repair a b) ∧ ((repair a b).2 - b)%18 = 0 := by
  unfold Close
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide

theorem from_residue (x y : Coord) (a : (y.1-x.1)%18 = 0) (b : (y.2-x.2)%18 = 0) :
    ∃ t : Coord, x + times 18 t = y := by
  refine ⟨((y.1-x.1)/18,(y.2-x.2)/18), ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, times] <;> omega

theorem standard {x : Coord} (h : Regular x) (sx : x.1%3 = 1) :
    ∃ t, Close (x + times 18 t) := by
  let a := representative x.1
  let b := representative x.2
  have ea : -8 ≤ a ∧ a ≤ 9 ∧ (a - x.1)%18 = 0 := rep_facts _
  have eb : -8 ≤ b ∧ b ≤ 9 ∧ (b - x.2)%18 = 0 := rep_facts _
  unfold Regular at h
  have ha : a = -8 ∨ a = -2 ∨ a = 4 := by omega
  have hb : b = -4 ∨ b = 2 ∨ b = 8 := by omega
  obtain ⟨bound,e⟩ := nine ha hb
  obtain ⟨t,ht⟩ := from_residue x (repair a b) ea.2.2 (by omega)
  exact ⟨t, ht.symm ▸ bound⟩

theorem small_pair {x : Coord} (h : Regular x) :
    ∃ t, Close (x + times 18 t) := by
  by_cases a : x.1%3 = 1
  · exact standard h a
  unfold Regular at h
  have g : Regular (-x) := by
    simp only [Regular,Prod.fst_neg,Prod.snd_neg]
    omega
  obtain ⟨t,ht⟩ := standard g (by rw [Prod.fst_neg]; omega)
  have e : x + times 18 (-t) = -(-x + times 18 t) := by
    ext <;> simp [times] <;> ring
  exact ⟨-t, by rw [e]; exact ht.neg⟩

theorem repair_needed : ¬Close (-8,8) ∧ Close (-8,-10) := by unfold Close; decide

end Reflection
