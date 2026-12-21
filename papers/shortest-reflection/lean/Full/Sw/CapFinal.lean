import Sw.CapFactorial
import Sw.CapMoment
import Sw.TrimConclusion

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

open Criteria

open Little

theorem bounded_sign (lo : 1 ≤ r) (hi : r ≤ H) :
    ∃ f, Signs small f ∧ Exact small r f ∧ (Odd r → Prescribed small r f) ∧
      0 < Reflection.moment small f r ∧
      Reflection.moment small f r ≤ 4 * (r.factorial:ℤ)*(basket frame3 (r+1)).eval 1 ∧
      4 * Real.sqrt (2*(r:ℝ)+1) * 4^r * (r.factorial:ℝ) * ↑((basket frame3 (r+1)).eval 1)
        / (small:ℝ)^(r+1) < 1 / small := by
  obtain ⟨B,w,t,_,p⟩ := paper_47 lo hi
  obtain ⟨y,a,b,c,h⟩ := t.success p hi size small_binary.2.le even_size
  have g : BoundedMoment (basket frame3 (r+1)) r
      (poly small (extendFin (valuesOf B small))) := by
    rw [polynomial_at t.len]; exact t.moment
  have m := top_moment g
  have x : Reflection.moment small (extendFin y) r =
      Reflection.moment small (extendFin (valuesOf B small)) r :=
    h ⟨r,Nat.lt_succ_self _⟩
  rw [←x] at m
  exact ⟨_,a,b,c,m.1,m.2,paper_48 lo hi⟩

end Refinement

end
end Shortest.Frequency
