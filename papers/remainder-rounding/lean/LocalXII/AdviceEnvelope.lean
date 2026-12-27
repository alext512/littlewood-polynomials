import LocalXII.AdviceGrowth

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

theorem power_add {x y N : ℕ} (hn : 2 ≤ N) (hx : x ≤ N^a) (hy : y ≤ N^b) :
    x+y ≤ N^(a+b+1) := by
  have x' := hx.trans (Nat.pow_le_pow_right (by omega : 0 < N) (Nat.le_add_right a b))
  have y' := hy.trans (Nat.pow_le_pow_right (by omega : 0 < N) (Nat.le_add_left b a))
  rw [pow_succ']
  exact (Nat.add_le_add x' y').trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hn)

theorem scan_bound (hk : 0 < k) (p : 2*k ≤ input n^3) (width : w ≤ (2*k)^a) :
    steps k w ≤ input n^(3*a+8) := by
  have v := input_big n
  have e := width.trans (Nat.pow_le_pow_left p a)
  rw [← pow_mul] at e
  have e₁ := power_add (b:=0) v e (show 1 ≤ input n^0 by simp)
  have e₂ := Nat.mul_le_mul ((show k+1 ≤ 2*k by omega).trans p) e₁
  rw [← pow_add] at e₂
  have u := Nat.pow_le_pow_left v 4
  have f := Nat.mul_le_mul u e₂
  rw [← pow_add] at f
  refine le_trans ?_ (f.trans (Nat.pow_le_pow_right (by omega)
    (show 4+(3+(3*a+0+1)) ≤ 3*a+8 by omega)))
  unfold steps
  nlinarith

theorem ledger_base (p : 2*k ≤ input n^3) (width : w ≤ (2*k)^a) (hl : d+1 ≤ w) :
    d+digits n+2 ≤ input n^(3*a+2) := by
  have e := width.trans (Nat.pow_le_pow_left p a)
  rw [← pow_mul] at e
  have h : d ≤ input n^(3*a) := by omega
  rw [add_assoc]
  exact power_add (a:=3*a) (b:=1) (input_big n) h (by rw [pow_one]; rfl)

end Advice

end
end LocalXII
