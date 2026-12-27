import XII.Modulus
import F167.Formula

/-! Only the printed guards of Part A §§2, 3 and 5, with δ twice Δ. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- Z and R in Part A §5. -/
def jump (n k : ℕ) := n / (4*k)
def window (n : ℕ) := (n+3) / 4

structure Guards (n k : ℕ) : Prop extends Range n k where
  even : Even n
  many : 18 * (lengthD n k)^7 ≤ n
  margin : slack n k ≤ 1
  span : 4 * spanCost n k ≤ n
  step : 4 * (gain n k:ℝ) * 2^k / (window n * (jump n k:ℝ)^k) ≤ halfSlack n k

variable {n k : ℕ}

theorem Range.jump_pos (h : Range n k) : 0 < jump n k := by
  have hk := h.pos
  have ht := Nat.pow_le_pow_right (show 0 < 2*k by omega) (by decide : 2 ≤ 4)
  have he : 4*k ≤ n := le_trans (by nlinarith : 4*k ≤ (2*k)^2) (ht.trans h.long)
  exact (Nat.div_pos he (by omega))

theorem window_pos (hn : 0 < n) : 0 < window n := Nat.div_pos (by omega) (by decide)

theorem window_spec (n : ℕ) : n ≤ 4*window n ∧ 4*window n < n+4 := by
  unfold window
  omega

theorem jump_spec (n k : ℕ) : 4*(k*jump n k) ≤ n := by
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

theorem Guards.short (h : Guards n k) :
    window n - 1 + spanCost n k + k*jump n k < n := by
  have := h.npos
  have := h.span
  have := window_spec n
  have := jump_spec n k
  omega

theorem Guards.slack_pos (h : Guards n k) : 0 < halfSlack n k := by
  have := gain_pos n k
  have := window_pos h.npos
  have := h.jump_pos
  exact lt_of_lt_of_le (by positivity) h.step

theorem Guards.finite (h : Guards n k) : F167.Guard (raised n k) n (lengthD n k) :=
  ⟨h.fits,h.mono,h.rank_pos,h.many,by
    have hu := h.margin
    change halfSlack n k ≤ 1
    unfold slack at hu
    linarith⟩

theorem Guards.room (h : Guards n k) :
    (enlarged n k).natDegree ≤ n / 2 := by
  have ht : (enlarged n k).natDegree ≤ lengthD n k := h.fits.rank
  have := h.finite.spread
  omega

theorem Guards.mod_room (h : Guards n k) :
    (modulus n k).natDegree ≤ n / 2 :=
  (natDegree_le_of_dvd h.modulus_dvd h.monic_enlarged.ne_zero).trans h.room

theorem Guards.mod_short (h : Guards n k) : (modulus n k).natDegree < n :=
  h.mod_room.trans_lt (by have := h.npos; omega)

end
end XII
