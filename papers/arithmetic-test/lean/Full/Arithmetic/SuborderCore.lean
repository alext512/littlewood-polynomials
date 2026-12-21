import Arithmetic.Lists

/-! Every proper suborder above one increases the score strictly.
The allowed multiplicity may stay unchanged. -/
namespace Arithmetic.Grid
open Finset Polynomial
noncomputable section

variable {m k d e : ℕ} {a : ℝ}

theorem smaller_score (hk : 0 < k) (hd : IsPrimePow d)
    (h : e ∣ d) (he : e ≠ 1) (hne : e ≠ d) :
    IsPrimePow e ∧ score k d < score k e := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  cases j with
  | zero => simp at he
  | succ j =>
    have hji : j < i := by
      have : j ≠ i := by rintro rfl; contradiction
      omega
    have hu : 0 < p-1 := by have := hp.two_le; omega
    have hφ : (p^(j+1)).totient < (p^(i+1)).totient := by
      rw [Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hp]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt hji) hu
    refine ⟨hp.isPrimePow.pow (by omega),?_⟩
    rw [score,score,minFac_pow_succ hp,minFac_pow_succ hp]
    exact div_lt_div_of_pos_left
      (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hp.one_lt)))
      (by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos (j+1)))
      (by exact_mod_cast hφ)

theorem suborder (hm : 0 < m) (hk : 0 < k) (ha : 0 < a)
    (hd : d ∈ retained m k a) (h : e ∣ d) (he : e ≠ 1) (hne : e ≠ d) :
    e ∈ retained m k a ∧ score k d < score k e ∧ orders m k d ⊆ orders m k e ∧
      mult m k d ≤ mult m k e := by
  obtain ⟨hp,hl⟩ := (mem_retained hm ha).mp hd
  obtain ⟨hq,hr⟩ := smaller_score hk hp h he hne
  refine ⟨(mem_retained hm ha).mpr ⟨hq,hl.trans hr.le⟩,hr,?_,mult_mono_score hr.le⟩
  intro i hi
  obtain ⟨hb,hc⟩ := mem_orders.mp hi
  exact mem_orders.mpr ⟨hb,hc.trans (Real.exp_lt_exp.mpr hr)⟩

end
end Arithmetic.Grid
