import Reflection.Words

namespace Reflection

abbrev Coord := ℤ × ℤ
abbrev Family := ℕ → Coord

/-- Two ordinary coordinates, after discarding constant triples. -/
def coords (u v w : ℤ) : Coord := (u-w,v-w)

/-- Signed reversal in the two coordinates. -/
def mate (x : Coord) : Coord := (x.1,x.1-x.2)

def times (a : ℤ) (x : Coord) : Coord := (a*x.1,a*x.2)

theorem eq34 (a b c : ℤ) : coords (-c) (-b) (-a) = mate (coords a b c) := by
  ext <;> simp only [coords,mate] <;> ring

theorem mate_twice (x : Coord) : mate (mate x) = x := by
  ext <;> simp [mate]

theorem mate_add (x y : Coord) : mate (x+y) = mate x + mate y := by
  ext <;> simp [mate]
  ring

theorem mate_zero : mate 0 = 0 := by decide

theorem times_zero (a : ℤ) : times a 0 = 0 := by
  ext <;> simp [times]

theorem mate_fixed (x : Coord) : mate x = x ↔ x.1 = 2*x.2 := by
  rw [Prod.ext_iff]
  simp only [mate, true_and]
  omega

theorem times_inj {a : ℤ} (ha : a ≠ 0) {x y : Coord} (h : times a x = times a y) :
    x = y := by
  exact Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
    (mul_left_cancel₀ ha (congrArg Prod.snd h))

theorem mate_times (a : ℤ) (x : Coord) : mate (times a x) = times a (mate x) := by
  ext <;> simp [times,mate]
  ring

/-- Three times the three centered entries are 2A-B, 2B-A, -A-B. -/
def Close (x : Coord) :=
  |2*x.1-x.2| ≤ 18 ∧ |2*x.2-x.1| ≤ 18 ∧ |x.1+x.2| ≤ 18

theorem Close.mate_of {x : Coord} (h : Close x) : Close (mate x) := by
  simp only [Close,mate,abs_le] at *
  omega

theorem Close.neg {x : Coord} (h : Close x) : Close (-x) := by
  simp only [Close,Prod.fst_neg,Prod.snd_neg,abs_le] at *
  omega

/-- Pointwise version of the residue and evenness inputs. -/
def Regular (x : Coord) :=
  x.1%2 = 0 ∧ x.2%2 = 0 ∧ x.1%3 ≠ 0 ∧ (x.1+x.2)%3 = 0

def Direction (x : Coord) := (x.1+6)%18 = 0 ∧ (x.2-6)%18 = 0

def Invariant (l : ℕ) (X : Family) := ∀ i < l, X (turn l i) = mate (X i)

/-- A single change followed by its signed mate. -/
def update (l : ℕ) (X G : Family) (i : ℕ) := X i + G i + mate (G (turn l i))

variable {l : ℕ} {X : Family}

theorem Invariant.change (h : Invariant l X) (G : Family) :
    Invariant l (update l X G) := by
  intro i hi
  rw [update, turn_turn hi, h i hi, update, mate_add, mate_add, mate_twice]
  ac_rfl

theorem Invariant.middle (h : Invariant l X) (hl : Odd l) :
    (X (l/2)).1 = 2*(X (l/2)).2 := by
  apply (mate_fixed _).mp
  rw [← h (l/2) (odd_turn hl).1, (odd_turn hl).2]

theorem update_add (l : ℕ) (X G H : Family) :
    update l X (fun i => G i + H i) = update l (update l X G) H := by
  funext i
  simp only [update, mate_add]
  ac_rfl

end Reflection
