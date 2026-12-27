import LocalXII.NetDualBound
import LocalXII.NetHull
import SignReserve.Scale

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
def topWidth (n q u : ℕ) := (n-1)/q^u+1

theorem top_iff (n : ℕ) (hn : 0 < n) (hq : 0 < q) :
    j < topWidth n q u ↔ j*q^u < n := by
  rw [topWidth,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (pow_pos hq u)]
  omega

theorem represent (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (u : ℕ) (room : N d * q^u < n) (hi : i < n) :
    ∃ c : RV (topWidth n q u), ∑ j, |c j| ≤ 2 * (G.natDegree : ℝ) ∧
      ∑ j, c j • realCol (column G) (j.val*q^u) = realCol (column G) i := by
  have hr := (g.rank h).1
  apply from_dual (a:=2 * (G.natDegree : ℝ)) (Y:=fun j : Fin (topWidth n q u) =>
    realCol (column G) (j.val*q^u)) (by positivity)
  intro f b nb hit
  apply dual_estimate g h hq qd u room hi f nb
  exact fun j hj => hit ⟨j,(top_iff n (by omega) hq.pos).mpr hj⟩

end Sampling

end
end LocalXII
