import Sw.Bern

namespace Shortest
open Reflection

variable {p q i g k n b : ℕ} {u : Word}

/-- Every prime through the endpoint is handled by the same two
inequalities. The extra endpoint step pays for the integer rounding. -/
theorem whole_cut (hp : Nat.Prime p) (pq : p ≤ q)
    (low : q^i + (g+1)*((q-1)*q^i) ≤ k) (high : n < q^g)
    (s : Signs n u) (o : Vanishes n k u) : p^(i+1) ∣ n := by
  let j := g*(q-1)/(p-1)+1
  have p2 := hp.two_le
  have l : g*(q-1) ≤ j*(p-1) := by
    unfold j
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add (a:=g*(q-1)) (by omega : 0 < p-1)).le
  have r : j*(p-1) ≤ (g+1)*(q-1) := by
    unfold j
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (by omega)
  have size : 0+p^i+j*((p-1)*p^i) ≤ k := by
    rw [zero_add,←mul_assoc]
    rw [←mul_assoc] at low
    have e := Nat.pow_le_pow_left pq i
    exact (Nat.add_le_add e (Nat.mul_le_mul r e)).trans low
  rw [pow_succ']
  apply balanced_multiple (Nat.mul_pos hp.pos (Nat.pow_pos hp.pos)) s
  intro a _
  exact row_vanish hp ⟨i,rfl⟩ s o size (by rw [pow_one]; exact high.trans_le (smaller_cap p2 pq l)) a

def Paid (n i q : ℕ) : Prop :=
  ∀ p : ℕ, 2 < p → Nat.Prime p → p ≤ q → p^(i+1) ∣ n

theorem paid_cut (low : q^i+(g+1)*((q-1)*q^i) ≤ k) (high : 2^b ≤ q^g)
    (cap : n < 2^b) (s : Signs n u) (o : Vanishes n k u) : Paid n i q :=
  fun _ _ hp pq => whole_cut hp pq low (cap.trans_le high) s o

end Shortest
