import Symmetry.Stencil
import Symmetry.Extension

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A scale is indexed by a positive multiple t of eight.
All exponents grow linearly in t. No list growing with the length
will be enumerated. -/

structure Setup (t s k L Z n : ℕ) : Prop where
  positive : 0 < t
  eight : 8 ∣ t
  index : s = 135488*t
  order : k = 28*s+4
  short : 0 < L
  small : L ≤ 2^(4608*t)
  prime : Nat.Coprime 29 L
  periods : ∀ i, 0 < i → i < 512 → i ∣ 29*L
  base : L ∣ Z
  factors : ∀ i, 0 < i → i < 29 → L*i ∣ Z
  lower : 2^(657000*t) ≤ n
  upper : n ≤ 2^(700000*t)

variable {a b d t s k L Z n : ℕ}

theorem n_two_le (h : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h

theorem r_two_le (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem r_two_lt (h : a < b) : (2:ℝ)^a < 2^b :=
  pow_lt_pow_right₀ (by norm_num) h

theorem linear_budget (p : 0 < t) (h : a ≤ 2^d*t) : a ≤ 2^((d+1)*t) := by
  apply h.trans
  have ht := Nat.lt_two_pow_self (n := t)
  calc
    _ ≤ 2^d * 2^t := Nat.mul_le_mul_left _ ht.le
    _ ≤ _ := by
      rw [← pow_add, Nat.add_mul, one_mul]
      exact n_two_le (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ p) _)

theorem inv_product (h : a+d=b) : (2:ℝ)^a * (2^b)⁻¹ = (2^d)⁻¹ := by
  rw [← h, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]

theorem inv_two_lt_half (h : 1 < a) : ((2:ℝ)^a)⁻¹ < 1/2 := by
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by simpa using r_two_lt h)

namespace Setup

theorem k_eq (h : Setup t s k L Z n) : k = 3793664*t+4 := by
  rw [h.order,h.index]
  ring

theorem k_pos (h : Setup t s k L Z n) : 0 < k := by rw [h.order]; omega

theorem k_size (h : Setup t s k L Z n) : k+200 ≤ 2^(23*t) := by
  have p := h.positive
  exact linear_budget (d := 22) p (by rw [h.k_eq]; omega)

theorem per_size (h : Setup t s k L Z n) : 29*L ≤ 2^(4620*t) := by
  apply (Nat.mul_le_mul (by decide : 29 ≤ 2^5) h.small).trans
  rw [← pow_add]
  exact n_two_le (by have := h.positive; omega)

theorem wide_order (h : Setup t s k L Z n) : k ≤ height 8192 * (t/8) + 4 := by
  rw [h.k_eq,show height 8192 = 33550336 by decide]
  have := Nat.mod_eq_zero_of_dvd h.eight
  omega

theorem middle_order (h : Setup t s k L Z n) : height 512 * (29*t) + 4 = k := by
  rw [h.k_eq,show height 512 = 130816 by decide]
  ring

theorem fine_order (h : Setup t s k L Z n) : height 29 * (9344*t) + 4 = k := by
  rw [h.k_eq,show height 29 = 406 by decide]
  ring

end Setup

end

end Symmetry
