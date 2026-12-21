import Block14.Starts

namespace Block14

/-- Normalize a residue before consulting a subproblem. -/
def fix31 (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  match r%31 with
  | 0 => f 0
  | x+1 => f (x+1)

theorem fix31_eq (f : ℕ → ℕ) (r : ℕ) : fix31 f r = f (r%31) := by
  unfold fix31
  cases r%31 <;> rfl

/-- The mask for each digit goes in a separate interval of length h.
The contribution of digit t is a times (1-b+2t) modulo 31. -/
def layer (b h : ℕ) (g : ℕ → ℕ) (r a : ℕ) : ℕ :=
  let v := r+(32-b)*a
  let front := fix31 g v ||| (fix31 g (v+2*a) <<< h)
  if b=2 then front
  else front ||| (fix31 g (v+4*a) <<< (2*h)) ||| (fix31 g (v+6*a) <<< (3*h))

def screen (b allow : ℕ) (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => if allow.testBit r then 1 else 0
  | n+1, r => layer b (b ^ n) (screen b allow a n) r (a n)

theorem shifted {x k : ℕ} (h : x.testBit k = true) (d : ℕ) :
    (x <<< d).testBit (k+d) = true := by
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, h, decide_eq_true (by omega)]
  rfl

theorem layer_hit {b h r a t k : ℕ} {g : ℕ → ℕ}
    (hb : b = 2 ∨ b = 4) (ht : t < b)
    (sub : (g ((r+(32-b)*a+2*t*a)%31)).testBit k = true) :
    (layer b h g r a).testBit (k+t*h) = true := by
  let v := r+(32-b)*a
  by_cases e : t = 0
  · subst t
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at sub ⊢
    unfold layer
    split <;> simp only [Nat.testBit_or,fix31_eq,sub,Bool.true_or]
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with e | e | e
  · subst t
    change (g ((v + 2*a)%31)).testBit k = true at sub
    rw [one_mul]
    have at1 := shifted sub h
    unfold v at at1
    unfold layer
    split <;> simp only [Nat.testBit_or,fix31_eq,at1,Bool.or_true,Bool.true_or]
  · subst t
    change (g ((v + 4*a)%31)).testBit k = true at sub
    have at2 := shifted sub (2*h)
    unfold v at at2
    simp only [layer,if_neg (show b ≠ 2 by omega),Nat.testBit_or,fix31_eq,at2,
      Bool.or_true,Bool.true_or]
  · subst t
    change (g ((v + 6*a)%31)).testBit k = true at sub
    have at3 := shifted sub (3*h)
    unfold v at at3
    simp only [layer,if_neg (show b ≠ 2 by omega),Nat.testBit_or,fix31_eq,at3,Bool.or_true]

end Block14
