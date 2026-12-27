import SignReserve.Sampling

namespace SignReserve
open Finset Polynomial
noncomputable section

def gcdBits (d : ℕ) := (d+2)*(d+1)+(d+5)*d
def entryBits (d n : ℕ) := (d+gcdBits d)*n

variable {L G : ℤ[X]} {d a : ℕ}

theorem int_two (n : ℕ) : (n:ℤ) < 2^n := by exact_mod_cast n.lt_two_pow_self

theorem Signed.no_int_root (h : Signed L d) (u : 2 ≤ a) : L.eval (a:ℤ) ≠ 0 := by
  intro root
  have div := sub_dvd_eval_sub (a:ℤ) 0 L
  rw [sub_zero,root,← coeff_zero_eq_eval_zero,h.constant,zero_sub,dvd_neg] at div
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) div
  omega

theorem Signed.eval_bound (h : Signed L d) (u : 2 ≤ a) (v : a ≤ 2+d) :
    |L.eval (a:ℤ)| ≤ ((2:ℤ)^(d+2))^(d+1) := by
  let T : ℤ := 2^(d+2)
  have size : (d:ℤ)+2 ≤ T := by simpa only [Nat.cast_add,Nat.cast_ofNat] using (int_two (d+2)).le
  have apos : 1 ≤ (a:ℤ) := by omega
  rw [eval_eq_sum_range,h.degree]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (d+1), T^d := by
      apply sum_le_sum
      intro i hi
      have small : |L.coeff i| ≤ 1 := by rcases h.small i with eq|eq|eq <;> rw [eq] <;> decide
      rw [abs_mul,abs_pow,abs_of_nonneg (by omega : 0 ≤ (a:ℤ))]
      exact (mul_le_of_le_one_left (by positivity) small).trans
        ((pow_le_pow_right₀ apos (Nat.le_of_lt_succ (mem_range.mp hi))).trans
          (pow_le_pow_left₀ (by omega) (by omega : (a:ℤ) ≤ T) d))
    _ ≤ T^(d+1) := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_succ']
      exact mul_le_mul_of_nonneg_right (by omega) (by unfold T; positivity)

theorem GcdOf.height (g : GcdOf L d G) (h : Signed L d) (i : ℕ) :
    |G.coeff i| ≤ 2^gcdBits d := by
  have cap (a : ℕ) (u : 2 ≤ a) (v : a ≤ 2+d) :
      |G.eval (a:ℤ)| ≤ ((2:ℤ)^(d+2))^(d+1) :=
    (Int.le_of_dvd (abs_pos.mpr (h.no_int_root u))
      ((abs_dvd_abs ..).mpr (eval_dvd g.base))).trans (h.eval_bound u v)
  have ht := int_two (d+2)
  have bw := interpolate (g.rank h).2 (T:=(2:ℤ)^(d+2)) (by omega) (x:=2)
    (by omega) (by positivity) cap i
  have e : (8:ℤ)*2^(d+2) = 2^(d+5) := by
    rw [show d+5 = d+2+3 from rfl, pow_add (2:ℤ) (d+2) 3, mul_comm]
    norm_num
  rw [e,← pow_mul,← pow_mul,← pow_add] at bw
  exact bw

end
end SignReserve
