import LocalXII.NetFunctional

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {z w : ℂ}
theorem column_expansion (g : GcdOf L d G) (h : Signed L d) (f : Dual G) :
    ∃ c : Coeffs G, ∀ j, (f (realCol (column G) j) : ℂ) =
      signal (roster G) (piece c) j := by
  obtain ⟨c,hc⟩ := description g h (linear g.monic f) (linear_kill g.monic f)
  exact ⟨c,fun j => (linear_at g.monic f j).symm.trans (hc j)⟩

theorem dual_estimate (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (u : ℕ) (room : 32*(d+1)^6*q^u < n) (hi : i < n) (f : Dual G)
    (nn : 0 ≤ x) (cap : ∀ j, j*q^u<n → |f (realCol (column G) (j*q^u))| ≤ x) :
    |f (realCol (column G) i)| ≤ 2 * G.natDegree * x := by
  obtain ⟨c,hc⟩ := column_expansion g h f
  have hn := (g.rank h).1.trans_le (g.rank h).2
  rw [← Real.norm_eq_abs,← Complex.norm_real,hc]
  apply (roster_turn g h hq qd u).samples (piece_degree g h c) hn
    (pow_pos hq.pos u) room hi _ nn (roster_size G)
  intro j hj
  rw [← hc,Complex.norm_real,Real.norm_eq_abs]
  exact cap j hj

end Sampling

end
end LocalXII
