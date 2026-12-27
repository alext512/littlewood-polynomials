import LocalXII.NetIndex
import SignReserve.Main

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
theorem price (long : N d < n) (hq : q.Prime) :
    d * (univ : Finset (Tile d q n × Fin (2*C0 d q))).card ≤ J d q n := by
  rw [card_univ,Fintype.card_prod,Fintype.card_fin]
  unfold J J0
  refine (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (tiles long hq))).trans ?_
  exact le_of_eq (by ring)

/-- The correcting set from the literal unshifted grids, including the
prescribed-site extension. One set works for all exterior assignments and targets. -/
theorem literal (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) {B : Finset ℕ} (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n + B.card + 1) ≤ n) :
    ∃ S : Finset ℕ, Works (column G) d n (J d q n) B S := by
  have hd := h.pos
  have l : N d < n := by
    have le : J d q n + B.card + 1 ≤ n := le_trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d^2)) long
    have := J_big hd hq.pos n
    omega
  let j (k : Tile d q n × Fin (2*C0 d q)) := index d q n k.1
  have bound (k) : j k < n := fits l hq.one_lt (Nat.le_of_lt_succ k.1.1.isLt) k.1.2.isLt
  have card := price l hq
  have room := (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right card B.card) 1)).trans long
  obtain ⟨S,sub,dis,count,ok⟩ := placement h g j bound univ room
  refine ⟨S,works_of_reserve h g bs long sub dis (count.trans card) ?_⟩
  intro v light
  obtain ⟨c,cap,eq⟩ := anchors g h hq qd l light
  choose f hf es using fun t => digit_row (C0 d q) (c t) (cap t)
  have a := ok (fun k => f k.1 k.2) (fun k _ => hf _ _)
  simp only [Fintype.sum_prod_type,j,← Finset.sum_smul,es,mul_smul,← Finset.smul_sum] at a
  exact (congrArg (fun v => SignedOn (column G) S ((2:ℤ) • v)) eq).mp a

end Sampling

end
end LocalXII
