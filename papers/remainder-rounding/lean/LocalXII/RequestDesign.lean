import LocalXII.RequestBound

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {fee : ℕ → ℕ} {B : Finset ℕ} {p : ℕ → ℤ} {v : ZV G.natDegree}

def degrees (fee : ℕ → ℕ) (Q : Query) (F : DetZ) (L G : ℤ[X]) (d : ℕ) :=
  (∑ i ∈ range (d+1), fee (lp (design L.coeff d i) (unitAt (W d) i))) +
    solver fee Q F ∅ (design L.coeff d G.natDegree) (unitAt (W d) G.natDegree)
      (checkKeys d G.natDegree)

theorem sizes (sz : decoder d n ≤ e) :
    d+1 ≤ e ∧ n+1 ≤ e ∧
      linear (designWidth d) (W d) 0 ≤ e ∧
      linear n d (rhsBits d n) ≤ e ∧ linear (n+n) n (lpBits d n) ≤ e := by
  unfold decoder lpLimit at sz
  have p := sz
  unfold linear at p
  unfold linear
  omega

theorem degree_bound (h : Signed L d) (g : GcdOf L d G) (cd : ExactDet F)
    (budget : linear (designWidth d) (W d) 0 ≤ e) (low : d+1 ≤ e)
    (charge : ∀ i, fee i ≤ i^a) :
    degrees fee Q F L G d ≤ (e+2)^(7*a+4) := by
  apply square_add (j:=7*a+3)
  · refine (le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < e+2)
      (by omega : 7*a+1 ≤ 7*a+3)))
    rw [pow_succ']
    refine (sum_le_sum (g:=fun _ => (e+2)^(7*a)) ?_).trans ?_
    · intro i hi
      obtain ⟨entry,rhs,hb⟩ := first_limits h Q (Nat.le_of_lt_succ (mem_range.mp hi))
      obtain ⟨r,k,_,_,_⟩ := basic hb budget
      apply priced charge
      apply lp_length (b:=0) r (hb.2.1.trans (by omega))
      · simpa only [pow_zero] using entry
      · simpa only [pow_zero] using rhs
      · exact Nat.zero_le _
    · rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  · exact price_solve (first_limits h Q (g.rank h).2).2.2 budget cd charge

end Requests

end
end LocalXII
