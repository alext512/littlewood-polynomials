import SignReserve.Work
import SignReserve.Repair
import SignReserve.Edge

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Boundary comparison for the *same* target and reserve. -/
theorem exterior_boundary {n : ℕ} (long : 16*1^2*(J 1 2 n+4+1) ≤ n)
    (parity : OddOn (column (X-C (1:ℤ))) n 0)
    (box : Box (column (X-C (1:ℤ))) (range n) (allowance 1 n (J 1 2 n) 4) 0) :
    let V := column (X-C (1:ℤ))
    ∃ S, Ordinary V 1 n (J 1 2 n) S ∧ Box V (range n \ S) 1 0 ∧
      (∃ f : ℕ → ℤ, (∀ i < n, Bit (f i)) ∧ ∑ i ∈ range n, f i • V i = 0 ∧
        (¬∀ i < n, f i = f (n-1-i)) ∧ (¬∀ i < n, f i = -f (n-1-i))) ∧
      ¬ ∃ f : ℕ → ℤ, (∀ i ∈ range n, Bit (f i)) ∧
        (∀ i ∈ range n \ S, f i = 1) ∧ ∑ i ∈ range n, f i • V i = 0 := by
  intro V
  have length : 16*1^2*(J 1 2 n+1) ≤ n := by omega
  obtain ⟨sg,g⟩ := count_pair
  obtain ⟨S,ok⟩ := ordinary sg g Nat.prime_two (by decide) (by decide) length
  have full : Box V (range n) (1-8*((1:ℕ):ℝ)^2*(J 1 2 n+8)/n) (toR 0) := by
    norm_num [allowance,V] at box ⊢
    exact box
  have strong : Box V (range n) (1-8*((1:ℕ):ℝ)^2*J 1 2 n/n) (toR 0) := by
    refine full.weaken (sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)) _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by norm_num)
  have out := (ok.2.2.2 0).1 strong
  rw [toR_zero] at out
  exact ⟨S,ok,out,neither sg g Nat.prime_two (by decide) (by decide) long parity full,
    all_plus_fails length S ok.1 ok.2.1⟩

end
end SignReserve
