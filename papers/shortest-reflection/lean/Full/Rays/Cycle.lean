import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

/-! Actual coefficient sums on a cycle. The first difference takes the
sign convention X−1. The input order is still expressed with 1−X. -/
namespace Rays
open Polynomial Finset

noncomputable def slot (q i : ℕ) : ℤ[X] →+ ℤ where
  toFun f := f.sum fun j a => if j % q = i then a else 0
  map_zero' := sum_zero_index _
  map_add' f g := sum_add_index f g _ (by simp) (by intros; split <;> simp)

theorem read_one (q i j : ℕ) (a : ℤ) :
    slot q i (monomial j a) = if j % q = i then a else 0 :=
  sum_monomial_index a (fun k v => if k % q = i then v else 0) (by simp)

theorem read_term (q i j : ℕ) (a : ℤ) :
    slot q i (C a * X^j) = if j % q = i then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, read_one]

theorem wrap (q i : ℕ) (f : ℤ[X]) : slot q i (f * X^q) = slot q i f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb]
  | monomial n a => rw [monomial_mul_X_pow, read_one, read_one, Nat.add_mod_right]

theorem next_index {q i j : ℕ} (hi : i+1 < q) :
    (j+1) % q = i+1 ↔ j % q = i := by
  have hq : 0 < q := by omega
  have hr := Nat.mod_lt j hq
  rw [← Nat.mod_add_mod]
  by_cases h : j % q + 1 < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show j % q + 1 = q by omega, Nat.mod_self]
    omega

theorem next_slot {q i : ℕ} (hi : i+1 < q) (f : ℤ[X]) :
    slot q (i+1) (f*X) = slot q i f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb]
  | monomial n a => simp only [monomial_mul_X, read_one, next_index hi]

theorem slope {q i : ℕ} (hi : i+1 < q) (f : ℤ[X]) :
    slot q (i+1) (f*(X-1)) = slot q i f - slot q (i+1) f := by
  rw [mul_sub, map_sub, mul_one, next_slot hi]

theorem partition {q : ℕ} (hq : 0 < q) (f : ℤ[X]) :
    ∑ i ∈ range q, slot q i f = f.eval 1 := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, sum_add_distrib, eval_add, ha, hb]
  | monomial n a =>
    simp only [read_one, sum_ite_eq, mem_range, Nat.mod_lt _ hq, if_true,
      eval_monomial, one_pow, mul_one]

theorem sum_zero {k q : ℕ} {f : ℤ[X]} (hq : 0 < q) (hk : 0 < k)
    (hf : (1-X)^k ∣ f) : ∑ i ∈ range q, slot q i f = 0 := by
  obtain ⟨g, rfl⟩ := hf
  rw [partition hq]
  simp [hk.ne']

theorem order_sign {k : ℕ} {f : ℤ[X]} (hf : (1-X)^k ∣ f) : (X-1)^k ∣ f := by
  obtain ⟨g,rfl⟩ := hf
  rw [show (1-X : ℤ[X]) = -(X-1) by ring, neg_pow, mul_comm ((-1 : ℤ[X])^k), mul_assoc]
  exact dvd_mul_right _ _

end Rays
