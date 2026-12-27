import LocalXII.NetPad
import LocalXII.NetTightGrid

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
variable {v : ZV G.natDegree}
variable {V : ℕ → ZV r}
def Packet (V : ℕ → ZV r) (d q u w : ℕ) (x : ZV r) :=
  ∃ c : ℕ → ℤ, (∀ i < w, |c i| ≤ (C0 d q : ℤ)) ∧ total V q u w c = x

theorem make_packet (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (large : W d ≤ w) (z : ℕ → ℤ) (e : ℕ → ℝ)
    (cap : ∀ i, |e i| ≤ (allow d:ℝ))
    (ez : total (column G) q u w z = v)
    (ee : total (realCol (column G)) q u w e = toR v) :
    Packet (column G) d q u w v := by
  obtain ⟨c,hc,ec⟩ := tight_grid large g h hq qd u 0 v
    ⟨z,by simpa only [grid,zero_add] using ez⟩
    ⟨e,fun i _ => cap i,by simpa only [grid,zero_add] using ee⟩
  exact ⟨c,hc,by simpa only [total,grid,zero_add] using ec⟩

theorem sizes (g : GcdOf L d G) (h : Signed L d) (hq : 0 < q) :
    G.natDegree < N d ∧ N d ≤ M d q ∧ ∀ i : Fin G.natDegree, i.val*q < M d q := by
  have lg : G.natDegree < N d := by
    refine (g.rank h).2.trans_lt (lt_of_lt_of_le ?_ (N_big d))
    unfold W
    nlinarith
  refine ⟨lg,(Nat.le_mul_of_pos_left _ hq).trans (Nat.le_succ _),?_⟩
  intro i
  rw [mul_comm]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left q (i.isLt.trans lg).le)

end Sampling

end
end LocalXII
