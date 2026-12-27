import LocalXII.NetRows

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
/-- Part C (5). Every coefficient uses the literal grid beginning at zero,
with width qN+1 at the lower scales and the full fitting width at the top. -/
theorem unshifted (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (long : N d < n) (hv : Light (column G) n v) :
    ∃ c : ℕ → ℕ → ℤ,
      (∀ u ≤ last d q n, N d < widthAt d q n u ∧ widthAt d q n u ≤ M d q ∧
        ∀ i < widthAt d q n u, i*q^u < n ∧ |c u i| ≤ (C0 d q : ℤ)) ∧
      ∑ u ∈ range (last d q n+1), ∑ i ∈ range (widthAt d q n u),
        c u i • column G (i*q^u) = v := by
  obtain ⟨y,e,hy⟩ := rows g h hq qd long hv
  unfold Packet at hy
  choose! c hc using hy
  refine ⟨c,?_,?_⟩
  · intro u hu
    refine ⟨?_,?_,fun i hi => ⟨fits long hq.one_lt hu hi,(hc u hu).1 i hi⟩⟩
    · by_cases eq : u = last d q n
      · subst u; rw [widthAt,if_pos rfl]; exact (last_size long hq.one_lt).1
      · rw [widthAt,if_neg eq]
        exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hq.pos)
    · by_cases eq : u = last d q n
      · subst u; rw [widthAt,if_pos rfl]; exact (last_size long hq.one_lt).2.le
      · rw [widthAt,if_neg eq]
  · refine Eq.trans ?_ ((telescope y (last d q n)).trans e)
    exact sum_congr rfl fun u hu => (hc u (Nat.le_of_lt_succ (mem_range.mp hu))).2

end Sampling

end
end LocalXII
