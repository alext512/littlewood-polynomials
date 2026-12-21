import Block14.Screen

open Finset
namespace Block14

def dot (a : ℕ → ℕ) (z : Word) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (a i : ℤ) * z i

theorem update {r a b t : ℕ} {x : ℤ} (hb : b = 2 ∨ b = 4)
    (e : x = 1-(b:ℤ)+2*t) :
    (((r+(32-b)*a+2*t*a)%31 : ℕ) : ℤ) ≡ r + (a:ℤ)*x [ZMOD 31] := by
  rw [Int.natCast_emod]
  change ((↑(r+(32-b)*a+2*t*a) : ℤ)%31)%31 = _
  rw [Int.emod_emod]
  apply Int.modEq_iff_dvd.mpr
  rw [e]
  push_cast [Nat.cast_sub (show b ≤ 32 by omega)]
  exact ⟨-(a:ℤ),by ring⟩

/-- Only the soundness direction for exclusion is needed. -/
theorem screen_hit {a : ℕ → ℕ} {z : Word} {b n r allow : ℕ} {x : ℤ}
    (hb : b = 2 ∨ b = 4) (s : Starts b n z) (hr : r < 31)
    (val : (r:ℤ) + dot a z n ≡ x [ZMOD 31])
    (yes : allow.testBit (x%31).toNat = true) :
    (screen b allow a n r).testBit (code b z n) = true := by
  induction n generalizing r with
  | zero =>
    have e : (x%31).toNat = r := by
      unfold Int.ModEq at val
      simp only [dot,range_zero,sum_empty,add_zero] at val
      omega
    rw [e] at yes
    rw [screen,code,if_pos yes]
    rfl
  | succ n ih =>
    rw [screen,code]
    apply layer_hit hb (s n (by omega)).1
    apply ih (shrink s) (Nat.mod_lt _ (by decide))
    apply Int.ModEq.trans _ val
    have u := update (r := r) (a := a n) hb (s n (by omega)).2
    rw [dot, dot, sum_range_succ]
    rw [← add_assoc, add_right_comm (r:ℤ)]
    exact Int.ModEq.add u (Int.ModEq.refl _)

end Block14
