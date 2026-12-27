import LocalXII.BinaryBudget
import Arithmetic.MangoldtRows

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k t : ℕ}

theorem even_n (hk : 0 < k) (cond : k < T n) : Even n := by
  have pos : 0 < n.factorization 2 := by
    by_contra! h
    have e : T n = 1 := by rw [T,show n.factorization 2 = 0 by omega,pow_zero]
    omega
  rw [even_iff_two_dvd]
  exact dvd_trans (dvd_pow_self 2 pos.ne') (Nat.ordProj_dvd n 2)

theorem maps_to_divisor (n' : n = t*T n) (cond : k < T n) :
    (enclosure n k t).map modTwo ∣ ones Two n := by
  rw [enclosure,Polynomial.map_mul,Polynomial.map_mul,dyad_reduce,Polynomial.map_pow,
    Polynomial.map_sub,map_X,Polynomial.map_one,← pow_add,Polynomial.map_pow]
  have z : ((ones ℤ t).map modTwo) = ones Two t := by
    rw [ones,ones,Polynomial.map_sum]
    simp
  rw [z]
  have e : ones Two n = (X-1)^(T n-1) * (ones Two t)^T n := by
    apply mul_right_cancel₀ (show (X-1:Two[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:Two))
    rw [mul_right_comm _ ((ones Two t)^T n),← pow_succ,Nat.sub_add_cancel (T_pos n),
      ← mul_pow,mul_comm (X-1:Two[X]) (ones Two t)]
    unfold ones
    rw [geom_sum_mul,geom_sum_mul]
    conv_lhs => rw [n']
    exact (diff_two t (n.factorization 2)).symm
  have h : spend (r n k - 1) ≤ T n - 1 - k := cut_first (Nat.sub_lt (r_pos n k) (by decide))
  rw [e]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ cond.le)

theorem binary_target (D : ℕ) (hn : 0 < n) (hk : 0 < k) (cond : k < T n) :
    (layers D (b n k)).map modTwo ∣ ones Two n := by
  obtain ⟨t,_,e⟩ := odd_quotient hn
  have h : layers D (b n k) ∣ enclosure n k t :=
    cyclo_prod_dvd _ _ fun d _ => enclosed e hk d
  exact (Polynomial.map_dvd _ h).trans (maps_to_divisor e cond)

end Spec

end
end LocalXII
