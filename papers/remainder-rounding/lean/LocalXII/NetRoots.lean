import LocalXII.NetTurns
import SignReserve.Window

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {z w : ℂ}
def roster (G : ℤ[X]) := (SignReserve.lifts ℂ G).roots.toFinset

theorem roster_root (g : GcdOf L d G) (h : Signed L d) (hz : z ∈ roster G) :
    z ≠ 0 ∧ 0 < orderOf z ∧ orderOf z ≤ d :=
  g.root h ((mem_roots (g.monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp hz))

theorem roster_size (G : ℤ[X]) : (roster G).card ≤ G.natDegree := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  exact (lift_degree _ _).le

theorem roster_turn (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (u : ℕ) : Turn (roster G) d (q^u) := by
  refine ⟨(roster_size G).trans (g.rank h).2,?_,?_⟩
  · intro z hz
    exact Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one z)
      (roster_root g h hz).2.1.ne'
  · intro z hz w hw ne
    obtain ⟨nz,pz,sz⟩ := roster_root g h hz
    obtain ⟨_,pw,sw⟩ := roster_root g h hw
    exact short_ratio nz pw sw pz sz ne hq qd u

end Sampling

end
end LocalXII
