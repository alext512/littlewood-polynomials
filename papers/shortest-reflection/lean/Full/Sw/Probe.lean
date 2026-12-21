import Sw.Grid

namespace Grid31

variable {p : Plan} {u a b c d i j n q x : Nat}

def Probed (p : Plan) (a b : Nat) := ∀ x, a ≤ x → x < b → check p x = true

theorem Probed.join (h : Probed p a b) (g : Probed p b c) : Probed p a c := by
  intro x hx l
  rcases Nat.lt_or_ge x b with lt|le
  · exact h x hx lt
  exact g x le l

theorem of_run (h : run p a n = true) : Probed p a (a+n) := by
  induction n with
  | zero =>
    intro x hx l
    exact False.elim (Nat.not_lt.mpr hx l)
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    intro x hx l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|e
    · exact ih h.1 x hx lt
    rw [e]
    exact h.2

theorem chunk (h : run p a (b-a) = true) (le : a ≤ b) : Probed p a b := by
  have t := of_run h
  rwa [Nat.add_sub_of_le le] at t

def Limit (p : Plan) := (units p.bases p.cut p.rest+1)/2

end Grid31
