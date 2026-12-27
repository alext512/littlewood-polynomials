import LocalXII.AdviceReport

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

/- Conditional only on the supplied tape and an optional natural-number
charge for obtaining it. The polynomial exponent is independent of the tape,
order, length, mode, reader invocation and charge. -/
set_option exponentiation.threshold 5000 in
theorem any_width (a : ℕ) :
    ∃ c : ℕ, ∀ {w k n cash : ℕ} {mode : Option ℤ} {t : Tape w},
      0 < k → w ≤ (2*k)^a → cash ≤ (2*k)^a → accept k t = true → k < Spec.T n →
      (2*k:ℝ)^exponent a * B n k ≤ n → RightSign mode k →
      Report n k mode t cash (input n^c) := by
  obtain ⟨c,p⟩ := double_uniform
  refine ⟨(3*a + (3*a+8) + 1) + (3*a+2)*c + 1,?_⟩
  intro w k n cash mode t hk hw pay yes cond len sg
  obtain ⟨low,sz,e⟩ := split_length hk cond len
  have rel := (accept_iff k t).mp yes
  have fit := decoded_length t rel.live
  have deg : (2*(decode t).natDegree)^100 ≤ n := by
    rw [mul_comm]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_of_succ_le fit).trans hw)) _).trans sz
  have bill := pair_scaled p hk cond rel sg (inflate (a:=2100) hk low) deg
  apply certify yes (Reader.enough hk cond low deg bill) bill
  have cost := pay.trans (Nat.pow_le_pow_left e a)
  rw [← pow_mul] at cost
  apply power_add (input_big n) (power_add (input_big n) cost (scan_bound hk e hw))
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ledger_base e hw fit) c

set_option exponentiation.threshold 5000 in
theorem single_string :
    ∃ c : ℕ, ∀ k : ℕ, 0 < k → ∃ t : Tape (advice k), accept k t = true ∧
      ∀ n : ℕ, k < Spec.T n → (2*k:ℝ)^4716 * B n k ≤ n → ∀ mode,
        RightSign mode k → Report n k mode t 0 (input n^c) := by
  obtain ⟨c,p⟩ := any_width 9
  refine ⟨c,?_⟩
  intro k hk
  obtain ⟨t,ht⟩ := advice_tape hk
  have yes := (accept_iff k t).mpr ((check_exact k t).mp ht)
  exact ⟨t,yes,fun _ cond len mode sg =>
    p hk (advice_coarse hk) (Nat.zero_le _) yes cond len sg⟩

end Advice

end
end LocalXII
