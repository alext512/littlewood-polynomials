import LocalXII.RequestBill

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → κ → ℤ} {y : κ → ℤ} {B : Finset ι} {keys : List ι}
variable {fee : ℕ → ℕ}

theorem price_solve (h : Budget Q B A y keys m k b) (sz : linear m k b ≤ e)
    (cd : ExactDet F) (charge : ∀ i, fee i ≤ i^a) :
    solver fee Q F B A y keys ≤ (e+2)^(7*a+3) := by
  obtain ⟨le,kb,bb,gb,rb⟩ := basic h sz
  unfold solver
  dsimp only
  apply square_add (j:=7*a+2)
  · refine (le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < e+2)
      (by omega : 7*a+1 ≤ 7*a+2)))
    rw [pow_succ']
    refine (list_sum _ _ (d:=(e+2)^(7*a)) ?_).trans
      (Nat.mul_le_mul_right _ (h.2.2.1.trans (by omega)))
    intro p hp
    obtain ⟨size,u,r⟩ := h.2.2.2 p (.inl hp)
    exact priced charge (lp_length le (size.trans kb) u r bb)
  · apply square_add (j:=7*a+1)
    · obtain ⟨u,v⟩ := h.recovery cd _ (.inl rfl)
      refine (priced charge (det_length le u v gb rb)).trans ?_
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · apply column_pay (j:=7*a) le
      intro i
      obtain ⟨u,v⟩ := h.recovery cd _ (.inr ⟨i,rfl⟩)
      exact priced charge (det_length le u v gb rb)

theorem identity_bound (h : Budget Q B A y keys m k b) (cd : ExactDet F) :
    solver id Q F B A y keys ≤ (linear m k b+2)^10 :=
  price_solve (a:=1) h le_rfl cd fun _ => (pow_one _).symm.le

end Requests

end
end LocalXII
