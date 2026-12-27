import LocalXII.AdviceUniversal
import LocalXII.SparseE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

/-- The order-k input may start with any number of zero coefficients.
Convert to an auxiliary for the reader, without any further existence premise. -/
def doubled (t : Tape w) :=
  encode (2*w) (decode t * (1-X^((decode t).natDegree+1)))

theorem doubled_ok (t : Tape w) (h : Relation (decode t) k) :
    accept k (doubled t) = true ∧
    decode (doubled t) = decode t * (1-X^((decode t).natDegree+1)) := by
  obtain ⟨p,hp⟩ := one_more h
  have fit := hp.trans (Nat.mul_le_mul_left 2 (decoded_length t h.live))
  have eq := recover p fit
  exact ⟨(accept_iff k _).mpr (by rw [doubled,eq]; exact p), eq⟩

set_option exponentiation.threshold 5000 in
theorem lower_order (a : ℕ) :
    ∃ c : ℕ, ∀ {w k n : ℕ} {mode : Option ℤ} {t : Tape w},
      0 < k → w ≤ (2*k)^a → Relation (decode t) k → k < Spec.T n →
      (2*k:ℝ)^exponent (a+1) * B n k ≤ n → RightSign mode k →
      Report n k mode (doubled t) 0 (input n^c) := by
  obtain ⟨c,hc⟩ := any_width (a+1)
  refine ⟨c,?_⟩
  intro w k n mode t hk hw good cond len sg
  have fits : 2*w ≤ (2*k)^(a+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) hw
  exact hc hk fits (Nat.zero_le _) (doubled_ok t good).1 cond len sg

end Advice

end
end LocalXII
