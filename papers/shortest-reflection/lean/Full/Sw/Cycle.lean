import Sw.Forced

/-! Division by a cycle polynomial is exactly vanishing of the folded coefficients. -/
namespace Shortest
open Polynomial Finset Rays

variable {d n b : ℕ} {f : Word} {F : ℤ[X]}

theorem reduce_monomial (d i : ℕ) (a : ℤ) :
    (X^d-1 : ℤ[X]) ∣ C a * X^i - C a * X^(i%d) := by
  have ht (s : ℕ) : (X^d-1 : ℤ[X]) ∣ X^(d*s)-1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ,pow_add,show (X:ℤ[X])^(d*s)*X^d-1 =
         (X^(d*s)-1)*X^d + (X^d-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
  have he : C a * X^i - C a * X^(i%d) =
      C a * X^(i%d) * ((X:ℤ[X])^(d*(i/d))-1) := by
    rw [mul_sub,mul_one,mul_assoc,← pow_add,Nat.mod_add_div]
  rw [he]
  exact dvd_mul_of_dvd_right (ht _) _

theorem cycle_remainder (hd : 0 < d) (F : ℤ[X]) :
    X^d-1 ∣ F - ∑ i ∈ range d, C (slot d i F) * X^i := by
  induction F using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add,add_mul,sum_add_distrib]
    rw [add_sub_add_comm]
    exact dvd_add ha hb
  | monomial n a =>
    simp only [read_one,apply_ite C,map_zero,ite_mul,zero_mul,sum_ite_eq,mem_range,
      Nat.mod_lt _ hd,if_true]
    rw [← C_mul_X_pow_eq_monomial]
    exact reduce_monomial d n a

theorem cycle_iff (hd : 0 < d) : X^d-1 ∣ F ↔ ∀ i < d, slot d i F = 0 := by
  constructor
  · rintro ⟨g,rfl⟩ i _
    rw [mul_comm _ g,mul_sub,map_sub,wrap,mul_one,sub_self]
  · intro h
    have H := cycle_remainder hd F
    rwa [sum_eq_zero (fun i hi => by rw [h i (mem_range.mp hi),map_zero,zero_mul]),
      sub_zero] at H

theorem cancel_scalar_wrap (hd : 0 < d) {c : ℤ} (hc : c ≠ 0)
    (h : X^d-1 ∣ C c * X^d * F) : X^d-1 ∣ F := by
  apply (cycle_iff hd).mpr
  intro i hi
  have he := (cycle_iff hd).mp h i hi
  have aux (P : ℤ[X]) : slot d i (C c * P) = c * slot d i P := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,read_term,read_term]
      split <;> simp
  rw [mul_assoc,aux,mul_comm _ F,wrap] at he
  exact (mul_eq_zero.mp he).resolve_left hc

theorem weighted_cycle_iff (hd : 0 < d) :
    X^d-1 ∣ poly n (weight f b) ↔ ∀ i < d, row n f b d i = 0 := by
  simp only [cycle_iff hd,row_slot]

end Shortest
