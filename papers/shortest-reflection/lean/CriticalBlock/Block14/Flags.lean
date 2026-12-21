import Block14.Model

namespace Block14

def marks (k : ℕ) := 2^k ||| 2^(31-k)

def allowedOdd (C : ℕ) :=
  if C = 2 then marks 1 else marks 1 ||| marks 3

def allowedEven (C : ℕ) :=
  if C = 2 then 1 ||| marks 2 else 1 ||| marks 2 ||| marks 4

def flags (w C i : ℕ) := if i < w then allowedOdd C else allowedEven C

theorem flag_hit {w C i : ℕ} {x : ℤ} (hc : C = 2 ∨ C = 4) (p : Position w C i x) :
    (flags w C i).testBit (x%31).toNat = true := by
  obtain ⟨le,par⟩ := p
  rw [abs_le] at le
  by_cases lt : i < w
  · rw [flags,if_pos lt]
    rw [if_pos lt] at par
    rcases hc with rfl|rfl
    · rcases (show x = -1 ∨ x = 1 by omega) with rfl|rfl <;> decide
    · rcases (show x = -3 ∨ x = -1 ∨ x = 1 ∨ x = 3 by omega) with
        rfl|rfl|rfl|rfl <;> decide
  · rw [flags,if_neg lt]
    rw [if_neg lt] at par
    rcases hc with rfl|rfl
    · rcases (show x = -2 ∨ x = 0 ∨ x = 2 by omega) with rfl|rfl|rfl <;> decide
    · rcases (show x = -4 ∨ x = -2 ∨ x = 0 ∨ x = 2 ∨ x = 4 by omega) with
        rfl|rfl|rfl|rfl|rfl <;> decide

end Block14
