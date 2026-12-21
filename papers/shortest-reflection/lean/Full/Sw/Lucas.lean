import Sw.Extract

/-! Splitting binomial coefficients into the parts above and below a
prime-power radix. No primality assumption on the digits. -/
namespace Shortest
open Polynomial Finset

variable {p m j b : ℕ}

theorem split_coeff (R : Type) [CommRing R] (hj : j < m) (hb : b < m) (i t : ℕ) :
    (((X^m+1)^i * (X+1)^j : R[X])).coeff (m*t+b) =
      (i.choose t:R) * (j.choose b:R) := by
  have he (a : ℕ) :
      (((X:R[X])^m)^a * 1^(i-a) * (i.choose a:R[X]) * (X+1)^j).coeff (m*t+b) =
        if t=a then (i.choose t:R)*(j.choose b:R) else 0 := by
    rw [one_pow,mul_one,← pow_mul,← map_natCast (C : R →+* R[X]),mul_comm _ (C _),mul_assoc,coeff_C_mul]
    by_cases h : t = a
    · subst a
      rw [if_pos rfl,Nat.add_comm,coeff_X_pow_mul,coeff_X_add_one_pow]
    rw [if_neg h,coeff_X_pow_mul']
    split
    · rename_i hle
      have hh : a < t := by
        by_contra hn
        have h1 := Nat.mul_le_mul_left m (show t+1 ≤ a by omega)
        rw [Nat.mul_succ] at h1
        omega
      have hx := Nat.mul_le_mul_left m (show a+1 ≤ t from hh)
      rw [Nat.mul_succ] at hx
      rw [coeff_X_add_one_pow,Nat.choose_eq_zero_of_lt (by omega : j < m*t+b-m*a),
        Nat.cast_zero,mul_zero]
    · rw [mul_zero]
  rw [add_pow,sum_mul,finset_sum_coeff]
  simp only [he,sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i hn
    rw [Nat.choose_eq_zero_of_lt (by omega : i < t),Nat.cast_zero,zero_mul]

theorem lucas (hp : Nat.Prime p) (hm : ∃ e, m = p^e)
    (hj : j < m) (hb : b < m) (i t : ℕ) :
    ((m*i+j).choose (m*t+b):ZMod p) = (i.choose t:ZMod p)*(j.choose b:ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,rfl⟩ := hm
  rw [← coeff_X_add_one_pow, pow_add, pow_mul, add_pow_char_pow, one_pow]
  exact split_coeff _ hj hb i t

end Shortest
