import LocalXII.RequestLength

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → κ → ℤ} {y : κ → ℤ} {X₀ : ι → ι → ℤ}

theorem column_pay {f : ι → ℕ} (p : Fintype.card ι ≤ e)
    (bound : ∀ i, f i ≤ (e+2)^j) :
    ∑ i, f i ≤ (e+2)^(j+1) := by
  refine (sum_le_sum (s:=univ) (fun i _ => bound i)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

theorem framing (e : ℕ) : 4+2*e+e ≤ (e+2)^3 := by
  nlinarith [Nat.zero_le (e^3)]

theorem lp_length (r : Fintype.card ι ≤ e) (s : Fintype.card κ ≤ e)
    (entry : ∀ i j, |A i j| ≤ 2^b) (rhs : ∀ j, |y j| ≤ 2^b)
    (scale : b ≤ 2*e) : lp A y ≤ (e+2)^7 := by
  apply square_add (j:=6)
  · refine (le_trans ?_ (framing e)).trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6))
    omega
  · apply column_pay (j:=5) s
    intro j
    apply square_add (j:=4)
    · exact (scalar_encoded (rhs j) scale).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
    · exact column_pay (j:=3) r (fun i => scalar_encoded (entry i j) scale)

theorem det_length {x : ℤ} (r : Fintype.card ι ≤ e)
    (entry : ∀ i j, |X₀ i j| ≤ 2^b) (res : |x| ≤ 2^k)
    (scale : b ≤ 2*e) (reply : k ≤ 2*e) : det X₀ x ≤ (e+2)^7 := by
  apply square_add (j:=6)
  · refine (le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < e+2) (by decide : 4 ≤ 6)))
    exact square_add (j:=3) ((show 4+Fintype.card ι ≤ 4+2*e+e by omega).trans
      (framing e)) (scalar_encoded res reply)
  · refine (le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < e+2) (by decide : 5 ≤ 6)))
    exact column_pay (j:=4) r fun i =>
      column_pay (j:=3) r fun j => scalar_encoded (entry i j) scale

end Requests

end
end LocalXII
