import LocalXII.WindowE
import LocalXII.BinomialE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k t p j : ℕ}

theorem pp_through (hk : 0 < k) (sz : t^2 ≤ 4*k) (small : B n k < 2^t)
    (prime : Nat.Prime p) (large : 256 ≤ p) (pos : 0 < j) (bound : p^j ≤ 2*t) : p^j ∣ n := by
  by_contra miss
  have pp : IsPrimePow (p^j) := ⟨p,j,prime.prime,pos,rfl⟩
  have odd : ¬2 ∣ p^j := fun h =>
    (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp
          (Nat.prime_two.dvd_of_dvd_pow h); omega)
  have f := (Nat.totient_le _).trans bound
  have mul : t * (p^j).totient ≤ k*8 := by nlinarith [Nat.mul_le_mul_left t f]
  have low : (t:ℝ) * Real.log 2 ≤ score k (p^j) := by
    rw [score,Nat.pow_minFac pos.ne',prime.minFac_eq,
      le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr pp.pos),mul_right_comm]
    have l : (8:ℝ) * Real.log 2 ≤ Real.log p := by
      have hh := Real.log_le_log (show (0:ℝ) < 2^8 by norm_num)
        (show (2:ℝ)^8 ≤ p by exact_mod_cast large)
      simpa only [Real.log_pow,Nat.cast_ofNat] using hh
    refine le_trans (b := ((k:ℝ)*8)*Real.log 2) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left l (by positivity)
  have u := low.trans (missB hk pp odd miss)
  have l := Real.exp_le_exp.mpr u
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at l
  exact (not_le_of_gt small) l

theorem floor_pred (hk : 0 < k) :
    ∃ t, rootCost k = t+1 ∧ 0 < t ∧ t^2 ≤ 4*k ∧ 2*t ≤ (2*k)^2 := by
  have h : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have le : 2 ≤ rootCost k := by
    have d := Nat.le_ceil (2*Real.sqrt k)
    unfold rootCost
    exact_mod_cast (by linarith : (2:ℝ) ≤ (⌈2*Real.sqrt k⌉₊:ℝ))
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show rootCost k ≠ 0 by omega)
  have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Real.sqrt k)
  change (rootCost k:ℝ) < 2*Real.sqrt k + 1 at x
  rw [eq,Nat.cast_succ] at x
  have a : (t:ℝ) ≤ 2*Real.sqrt k := by linarith
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t) a 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at b
  have c : t^2 ≤ 4*k := by norm_num at b; exact_mod_cast b
  have tt : t ≤ 2*k := by
    by_contra! h
    have big := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith only [c,big,Nat.le_mul_of_pos_right k hk]
  exact ⟨t,eq,by omega,c,by nlinarith only [tt,Nat.le_mul_of_pos_right k hk]⟩

end Spec

end
end LocalXII
