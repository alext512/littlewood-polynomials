import Sw.Ratings

open Finset Block14
namespace Grid31

variable {p : Plan} {w C s i n : ℕ} {σ : ℤ}

def strip (rows : Bool) (p : Plan) (w C s : ℕ) (σ : ℤ) (i n : ℕ) : Bool :=
  if rows then ((p.rows.drop i).take n).all (rowTest w C s σ p.slots (p.cut+p.rest))
  else ((p.keep.drop i).take n).all (seedTest w C s σ)

def allFrom (rows : Bool) (p : Plan) (w C s : ℕ) (σ : ℤ) (i : ℕ) : Bool :=
  if rows then (p.rows.drop i).all (rowTest w C s σ p.slots (p.cut+p.rest))
  else (p.keep.drop i).all (seedTest w C s σ)

theorem split_off {α : Type} {L : List α} {f : α → Bool}
    (a : ((L.drop i).take n).all f = true)
    (b : (L.drop (i+n)).all f = true) : (L.drop i).all f = true := by
  rw [← List.take_append_drop n (L.drop i),List.all_append,List.drop_drop,a,b]
  rfl

theorem batch {rows : Bool} (a : strip rows p w C s σ i n = true)
    (b : allFrom rows p w C s σ (i+n) = true) : allFrom rows p w C s σ i = true := by
  cases rows
  all_goals
    simp only [strip,allFrom,Bool.false_eq_true,if_false,if_true] at *
    exact split_off a b

def front (p : Plan) (w C : ℕ) (σ : ℤ) := decide (w ≤ 31 ∧ C < 31) &&
    basisTest p.slots p.bases (p.cut+p.rest) w C && every (treated p w σ) 31

theorem stitched (l : front p w C σ = true) (a : allFrom true p w C s σ 0 = true)
    (b : allFrom false p w C s σ 0 = true) : ready p w C s σ = true := by
  simp only [front,allFrom,ready,Bool.and_eq_true,List.drop_zero,if_true,Bool.false_eq_true,
    if_false] at *
  exact ⟨⟨⟨l.1,a⟩,l.2⟩,b⟩

end Grid31
