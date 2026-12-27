import LocalXII.NetTerminal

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
def payments (y : ℕ → ZV r) (s u : ℕ) :=
  if u = s then y u else y u - y (u+1)

theorem telescope (y : ℕ → ZV r) (s : ℕ) :
    ∑ u ∈ range (s+1), payments y s u = y 0 := by
  have e : (∑ u ∈ range s, payments y s u) = y 0 - y s := by
    rw [← sum_range_sub' y]
    apply sum_congr rfl
    intro u hu
    exact if_neg (mem_range.mp hu).ne
  rw [Finset.sum_range_succ,e,payments,if_pos rfl,sub_add_cancel]

theorem rows (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (long : N d < n) (hv : Light (column G) n v) :
    ∃ y : ℕ → ZV G.natDegree, y 0 = v ∧ ∀ u ≤ last d q n,
      Packet (column G) d q u (widthAt d q n u) (payments y (last d q n) u) := by
  choose t ht using (fun u => coordinates g h hq qd u v)
  refine ⟨fun u => base (column G) q u (t u).z,ht 0 rfl,?_⟩
  intro u _
  by_cases hu : u = last d q n
  · subst u
    rw [widthAt,payments,if_pos rfl,if_pos rfl]
    exact terminal g h hq qd (last_room long hq.pos) hv (t _)
  · rw [widthAt,payments,if_neg hu,if_neg hu]
    exact adjacent g h hq qd (t u) (t (u+1))

end Sampling

end
end LocalXII
