import Sw.Dyadic

/-! Integer comparison for the prime-power cap without logarithms. -/
namespace Shortest
open Reflection

theorem bern (x n : ℕ) (hn : n ≤ x) :
    (x+1-n)*(x+1)^n ≤ (x+1)*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : (x+1-(n+1))*(x+1) ≤ (x+1-n)*x := by
      rw [show x+1-n=x+1-(n+1)+1 by omega,Nat.add_mul,Nat.mul_succ,one_mul]
      omega
    rw [pow_succ (x+1),pow_succ x,←Nat.mul_assoc,←Nat.mul_assoc]
    calc
      _ = ((x+1-(n+1))*(x+1))*(x+1)^n := by ring
      _ ≤ ((x+1-n)*x)*(x+1)^n := Nat.mul_le_mul_right _ key
      _ = ((x+1-n)*(x+1)^n)*x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

theorem neighbour {x : ℕ} (h : 2 ≤ x) : (x+1)^(x-1) ≤ x^x := by
  have b := bern x (x-1) (by omega)
  rw [show x+1-(x-1)=2 by omega] at b
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ x)
  have he : x^x = x*x^(x-1) := by
    conv => lhs; rhs; rw [show x = x-1+1 by omega]
    rw [pow_succ']
  rw [he]
  calc
    _ ≤ (2*x)*(x+1)^(x-1) := Nat.mul_le_mul_right _ (by omega)
    _ = x*(2*(x+1)^(x-1)) := by ring
    _ ≤ x*((x+1)*x^(x-1)) := Nat.mul_le_mul_left x b
    _ = _ := by change _ = (x+1)*(x*x^(x-1)); ring

theorem monotone_base {p q : ℕ} (p2 : 2 ≤ p) (pq : p ≤ q) :
    q^(p-1) ≤ p^(q-1) := by
  induction q, pq using Nat.le_induction with
  | base => exact le_rfl
  | succ q h ih =>
    rw [Nat.add_sub_cancel]
    apply (Nat.pow_le_pow_iff_left (by omega : q-1 ≠ 0)).mp
    calc
      _ = ((q+1)^(q-1))^(p-1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ (q^q)^(p-1) := Nat.pow_le_pow_left (neighbour (by omega)) _
      _ = (q^(p-1))^q := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ (p^(q-1))^q := Nat.pow_le_pow_left ih _
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]

theorem smaller_cap {p q j g : ℕ} (p2 : 2 ≤ p) (pq : p ≤ q)
    (e : g*(q-1) ≤ j*(p-1)) : q^g ≤ p^j := by
  apply (Nat.pow_le_pow_iff_left (by omega : p-1 ≠ 0)).mp
  calc
    _ = (q^(p-1))^g := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (p^(q-1))^g := Nat.pow_le_pow_left (monotone_base p2 pq) _
    _ = p^(g*(q-1)) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ p^(j*(p-1)) := Nat.pow_le_pow_right (by omega) e
    _ = _ := by rw [pow_mul]

end Shortest
