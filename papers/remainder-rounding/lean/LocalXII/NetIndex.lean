import LocalXII.NetFinal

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
abbrev Tile (d q n : ℕ) := Σ u : Fin (last d q n + 1), Fin (widthAt d q n u)
def index (d q n : ℕ) (k : Tile d q n) := k.2.val*q^k.1.val

theorem anchors (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (long : N d < n) (hv : Light (column G) n v) :
    ∃ c : Tile d q n → ℤ, (∀ a, |c a| ≤ (C0 d q : ℤ)) ∧
      ∑ a, c a • column G (index d q n a) = v := by
  obtain ⟨c,hc,e⟩ := unshifted g h hq qd long hv
  refine ⟨fun a => c a.1.val a.2.val,fun a =>
    ((hc _ (Nat.le_of_lt_succ a.1.isLt)).2.2 _ a.2.isLt).2,?_⟩
  rw [Fintype.sum_sigma,← e]
  rw [← Fin.sum_univ_eq_sum_range
    (fun u => ∑ i ∈ range (widthAt d q n u), c u i • column G (i*q^u))]
  apply sum_congr rfl
  intro u _
  exact Fin.sum_univ_eq_sum_range (fun i => c u.val i • column G (i*q^u.val)) _

theorem tiles (long : N d < n) (hq : q.Prime) :
    Fintype.card (Tile d q n) ≤ M d q * (1+Nat.log 2 n) := by
  have le : last d q n ≤ Nat.log 2 n :=
    (Nat.log_anti_left (show 1 < 2 by decide) hq.two_le).trans
      (Nat.log_mono_right ((Nat.div_le_self _ _).trans (Nat.sub_le n 1)))
  unfold Tile
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _u : Fin (last d q n + 1), M d q := by
      apply sum_le_sum
      intro u _
      rw [Fintype.card_fin,widthAt]
      split
      · rename_i e; rw [e]; exact (last_size long hq.one_lt).2.le
      · exact le_rfl
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)

end Sampling

end
end LocalXII
