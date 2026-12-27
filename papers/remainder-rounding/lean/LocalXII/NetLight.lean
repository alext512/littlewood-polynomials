import LocalXII.NetSample
import SignReserve.Spanner

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
variable {v : ZV G.natDegree}
theorem compressed (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (u : ℕ) (room : N d * q^u < n) (hv : Light (column G) n v) :
    ∃ c : RV (topWidth n q u), ∑ j, |c j| ≤ 2 * (G.natDegree : ℝ)^2 ∧
      ∑ j, c j • realCol (column G) (j.val*q^u) = toR v := by
  have hr := (g.rank h).1
  obtain ⟨p,hp,e⟩ := hv
  apply from_dual (a:=2 * (G.natDegree : ℝ)^2) (Y:=fun j : Fin (topWidth n q u) =>
    realCol (column G) (j.val*q^u)) (by positivity)
  intro f b nb hit
  have bound (j : ℕ) (hj : j < n) :
      |f (realCol (column G) j)| ≤ 2 * G.natDegree * b :=
    dual_estimate g h hq qd u room hj f nb
      fun t ht => hit ⟨t,(top_iff n (by omega) hq.pos).mpr ht⟩
  rw [← e,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range n, |p j| * (2 * G.natDegree * b) := by
      apply sum_le_sum
      intro j hj
      rw [map_smul,smul_eq_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (bound j (mem_range.mp hj)) (abs_nonneg _)
    _ ≤ (G.natDegree:ℝ) * (2 * G.natDegree * b) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

end Sampling

end
end LocalXII
