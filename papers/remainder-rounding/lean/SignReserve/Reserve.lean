import SignReserve.Placement
import SignReserve.Coefficients

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- A single set works for all eligible integer vectors simultaneously. -/
def Universal {r : ℕ} (V : ℕ → ZV r) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ v, Light V n v → SignedOn V S ((2:ℤ) • v)

theorem Universal.zero {r n : ℕ} {V : ℕ → ZV r} {S : Finset ℕ} (u : Universal V n S) :
    SignedOn V S 0 := by
  simpa only [smul_zero] using u 0 ⟨fun _ => 0,by simp,by simp⟩

variable {L G : ℤ[X]} {d q n : ℕ} {B : Finset ℕ}

theorem scale_of (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) {b : ℕ} (long : 16*d^2*(J d q n + b + 1) ≤ n) :
    Scale d G.natDegree q n :=
  ⟨(g.rank h).1,(g.rank h).2,pr,lo,hi,length_min h.pos pr.pos long⟩

theorem Scale.enough {r : ℕ} (s : Scale d r q n) : r ≤ n := by
  have := s.wide
  have a := s.room (Nat.zero_le _)
  rw [pow_zero,Nat.div_one] at a
  omega

theorem reserve_for (h : Signed L d) (g : GcdOf L d G) (s : Scale d G.natDegree q n)
    {A : Fin G.natDegree → Fin n} (b : Spanner (column G) A)
    (long : 16*d^2*(J d q n + B.card + 1) ≤ n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Disjoint S B ∧ S.card ≤ J d q n ∧
      Universal (column G) n S := by
  let H := bound d (width d q n)
  let T := Slot d G.natDegree q n
  let j (k : T × Fin (2*H)) := site d q A k.1
  have card : d * (univ : Finset (T × Fin (2*H))).card ≤ J d q n := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    convert slot_cost s using 1
    unfold H T
    ring
  have room := (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right card B.card) 1)).trans long
  obtain ⟨S,sub,dis,count,ok⟩ := placement h g j (fun k => site_lt s A k.1) univ room
  refine ⟨S,sub,dis,count.trans card,fun v light => ?_⟩
  obtain ⟨c,cap,eq⟩ := coefficients g h s b light
  choose f hf es using fun t => digit_row H (c t) (cap t)
  have a := ok (fun k => f k.1 k.2) (fun k _ => hf _ _)
  simp only [Fintype.sum_prod_type,j,← Finset.sum_smul,es,mul_smul,← Finset.smul_sum] at a
  exact (congrArg (fun v => SignedOn (column G) S ((2:ℤ) • v)) eq).mp a

theorem reserve (h : Signed L d) (g : GcdOf L d G) (s : Scale d G.natDegree q n)
    (long : 16*d^2*(J d q n + B.card + 1) ≤ n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Disjoint S B ∧ S.card ≤ J d q n ∧
      Universal (column G) n S := by
  obtain ⟨A,b⟩ := fixed_basis g s.enough
  exact reserve_for h g s b long

end
end SignReserve
