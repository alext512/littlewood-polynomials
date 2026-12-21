import Sw.CapFinal
import Sw.LeanSeven

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Grid31 Reflection
variable {E : Finset ℕ} {u z : Word} {h l ρ : ℕ}


def Tiny (n r : ℕ) (f : Word) : Prop :=
  0 < Reflection.moment n f r ∧
  Reflection.moment n f r ≤ 4 * (r.factorial:ℤ)*frame31.cycle.eval 1 ∧
  4 * Real.sqrt (2*(r:ℝ)+1) * 4^r * (r.factorial:ℝ) * ↑(frame31.cycle.eval 1)
    / (n:ℝ)^(r+1) < 1 / n

theorem AlignedSites.top {y : Fin n → ℤ} (j : AlignedSites n r S E u A w)
    (b : BoundedMoment frame31.cycle r A)
    (d : Reached (joint n (r+1) 923521) (traceAt w n) (valuesOf A n) y)
    (pr : 1028811986701 ≤ r) (hr : r ≤ 1028812880430)
    (len : 2^5703028 ≤ n) : Tiny n r (extendFin y) := by
  have g : BoundedMoment frame31.cycle r (poly n (extendFin (valuesOf A n))) := by
    rw [polynomial_at j.len]; exact b
  have m := top_moment g
  have x : Reflection.moment n (extendFin y) r =
      Reflection.moment n (extendFin (valuesOf A n)) r := by
    rw [←read_moment 923521 _ (Nat.lt_succ_self _),
      ←read_moment 923521 _ (Nat.lt_succ_self _),section_extend,section_extend]
    exact d.total _
  rw [←x] at m
  have pn : 2^115 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 115 ≤ 5703028)).trans len
  exact ⟨m.1,m.2,ordinary_31 pr hr pn⟩

end Refinement

end
end Shortest.Frequency
