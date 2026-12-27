import LocalXII.NetPacket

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
theorem adjacent (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (t : Point (column G) q u v) (s : Point (column G) q (u+1) v) :
    Packet (column G) d q u (M d q)
      (base (column G) q u t.z - base (column G) q (u+1) s.z) := by
  obtain ⟨len,wide,hb⟩ := sizes g h hq.pos
  let a := fun i : Fin G.natDegree => i.val
  let b := fun i : Fin G.natDegree => i.val*q
  have ha : ∀ i, a i < M d q := fun i => (i.isLt.trans len).trans_le wide
  have hb' : ∀ i, b i < M d q := hb
  have eq (i : Fin G.natDegree) : b i * q^u = i.val * q^(u+1) := by
    rw [pow_succ',← mul_assoc]
  apply make_packet g h hq qd ((N_big d).trans wide)
    (fun i => gather a t.z i - gather b s.z i)
    (fun i => gather b s.e i - gather a t.e i)
  · intro j
    refine (abs_sub _ _).trans ((add_le_add (sparse_cost s b j) (sparse_cost t a j)).trans ?_)
    have le : (G.natDegree:ℝ) ≤ d := by exact_mod_cast (g.rank h).2
    unfold allow
    push_cast
    nlinarith
  · rw [reduce,spread_at _ _ _ ha,spread_at _ _ _ hb']
    simp only [eq]
    rfl
  · rw [reduce,spread_at _ _ _ hb',spread_at _ _ _ ha,toR_sub]
    simp only [eq]
    change errorRow _ q (u+1) s.e - errorRow _ q u t.e = _
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm, s.eq, t.eq]

end Sampling

end
end LocalXII
