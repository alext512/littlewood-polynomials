import Nine.Constraints

namespace Nine
open Finset

/-! The table supplies congruence data, while the integer arguments
below apply to unrestricted lifts. Only one side is needed for odd rows. -/

variable {r : Remainder} {c : Column} {v : Vec}

theorem even_data : ∀ r c, ¬oddRow r →
    C r c = 0 ∨
    (C r c = 1 ∧ row r c 3%2 = 1) ∨
    (C r c = 3 ∧ row r c 3%2 = 1 ∧ r ≠ 0 ∧ row r c 0%3 = 0 ∧
        row r c 3%3 = 0 ∧ row r c 6%3 = 0) ∨
    (C r c = 4 ∧ r ≠ 0 ∧ row r c 0%3 = 2 ∧ row r c 3%3 = 2 ∧ row r c 6%3 = 2 ∧
        row r c 0%2 = 0 ∧ row r c 3%2 = 0 ∧ row r c 6%2 = 0) := by
  decide +kernel

theorem odd_data : ∀ r c, oddRow r →
    C r c = 0 ∨
    (C r c = 2 ∧ row r c 1%3 = 2 ∧ row r c 4%3 = 2 ∧ row r c 7%3 = 2) ∨
    (C r c = 3 ∧ row r c 1%2 = 1 ∧ row r c 1%3 = 0 ∧ row r c 4%3 = 0 ∧
        row r c 7%3 = 0) ∨
    (C r c = 6 ∧ r = 5 ∧ (row r c 4-row r c 1)%9 = 3 ∧
        row r c 1%3 = 0 ∧ row r c 4%3 = 0 ∧ row r c 7%3 = 0 ∧
        row r c 1%2 = 0 ∧ row r c 4%2 = 0 ∧ row r c 7%2 = 0) := by
  decide +kernel

theorem central_data : ∀ r c, relevant r →
    D c = 0 ∨ (D c = 6 ∧ row r c 3%2 = 1 ∧ row r c 6%2 = 1 ∧
        row r c 3%3 = 0 ∧ row r c 6%3 = 0) := by decide +kernel

theorem even_exclusion (h : Tests r c v) (e : ¬oddRow r) :
    C r c ≤ corr r v := by
  rw [corr,if_neg e]
  have z := ((flat_iff v).mp h.flat).1
  have p := h.parity 3
  rcases even_data r c e with a|⟨a,b⟩|⟨a,b,k,d,f,g⟩|⟨a,k,d,f,g,t,u,w⟩
  · omega
  · omega
  · have m := h.thirds k 0
    have n := h.thirds k 3
    have l := h.thirds k 6
    omega
  · have m := h.thirds k 0
    have n := h.thirds k 3
    have l := h.thirds k 6
    have q := h.parity 0
    have s := h.parity 6
    omega

theorem nonpositive {x : ℤ} (p : x%2 = 0) (t : x%3 = 0) (a : x < 6) : x ≤ 0 := by
  omega

theorem six_needed {x y z : ℤ} (tot : x+y+z = 0) (gap : (y-x)%9 = 3)
    (a : x%3 = 0) (b : y%3 = 0) (d : z%3 = 0)
    (f : x%2 = 0) (g : y%2 = 0) (h : z%2 = 0) : 6 ≤ max (max x y) z := by
  by_contra! e
  rw [max_lt_iff,max_lt_iff] at e
  have v := nonpositive f a e.1.1
  have w := nonpositive g b e.1.2
  have u := nonpositive h d e.2
  have j : x = 0 := by omega
  have k : y = 0 := by omega
  rw [j,k] at gap
  exact absurd gap (by decide)

theorem odd_exclusion (h : Tests r c v) (e : oddRow r) :
    C r c ≤ corr r v := by
  rw [corr,if_pos e]
  refine le_trans ?_ (le_max_left _ _)
  have z := ((flat_iff v).mp h.flat).2.1
  have ne : r ≠ 0 := by rintro rfl; exact absurd e (by decide)
  have m := h.thirds ne 1
  have n := h.thirds ne 4
  have l := h.thirds ne 7
  have p := h.parity 1
  rcases odd_data r c e with a|⟨a,b,k,d⟩|⟨a,b,k,d,f⟩|⟨a,b,k,d,f,g,t,u,w⟩
  · omega
  · omega
  · omega
  · have gap := h.extra b
    rw [a]
    exact six_needed z (gap.trans k) (m.trans d) (n.trans f) (l.trans g)
      (p.trans t) ((h.parity 4).trans u) ((h.parity 7).trans w)

theorem correction_min (h : Tests r c v) : C r c ≤ corr r v := by
  by_cases e : oddRow r
  · exact odd_exclusion h e
  · exact even_exclusion h e

theorem central_min (h : Tests r c v) (e : relevant r) : D c ≤ central v := by
  have a := abs_nonneg (v 0)
  have b := abs_nonneg (v 3)
  have d := abs_nonneg (v 6)
  unfold central
  rcases central_data r c e with h0|⟨h6,p,q,t,u⟩
  · omega
  · have ne : r ≠ 0 := by rintro rfl; exact absurd e (by decide)
    have m := h.thirds ne 3
    have n := h.thirds ne 6
    have p3 := h.parity 3
    have p6 := h.parity 6
    have j := le_abs_self (v 3)
    have k := le_abs_self (v 6)
    have l := neg_le_abs (v 3)
    have s := neg_le_abs (v 6)
    omega

end Nine
