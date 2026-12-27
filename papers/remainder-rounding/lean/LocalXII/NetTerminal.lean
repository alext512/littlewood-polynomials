import LocalXII.NetAdjacent
import LocalXII.NetLight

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
theorem terminal (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (room : N d * q^u < n) (hv : Light (column G) n v)
    (t : Point (column G) q u v) :
    Packet (column G) d q u (topWidth n q u) (base (column G) q u t.z) := by
  obtain ⟨len,_,_⟩ := sizes g h hq.pos
  have wide := (top_iff n (by omega) hq.pos).mpr room
  obtain ⟨c,hc,ec⟩ := compressed g h hq qd u room hv
  let a := fun i : Fin G.natDegree => i.val
  let b := fun i : Fin (topWidth n q u) => i.val
  have ha : ∀ i, a i < topWidth n q u := fun i => (i.isLt.trans len).trans wide
  have hb : ∀ i, b i < topWidth n q u := fun i => i.isLt
  apply make_packet g h hq qd ((N_big d).trans wide.le) (gather a t.z)
    (fun i => gather b c i - gather a t.e i)
  · intro j
    refine (abs_sub _ _).trans ((add_le_add ((spread_cost b c j).trans hc)
      (sparse_cost t a j)).trans ?_)
    have le : (G.natDegree:ℝ) ≤ d := by exact_mod_cast (g.rank h).2
    unfold allow
    push_cast
    nlinarith
  · exact spread_at _ _ _ ha
  · rw [reduce,spread_at _ _ _ hb,spread_at _ _ _ ha,ec]
    exact sub_eq_of_eq_add t.eq.symm

end Sampling

end
end LocalXII
