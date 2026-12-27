import LocalXII.BaseVand
import LocalXII.TheoremE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {k n : ℕ} {mode : Option ℤ}

theorem enough_pairs (k : ℕ) : ∃ u, k+1 ≤ pairCount u :=
  ⟨2*k+3,by
    unfold pairCount
    rw [show 2*k+3-1=2*k+2 by omega,Nat.le_div_iff_mul_le (by decide)]
    nlinarith⟩

def leastRank (k : ℕ) := Nat.find (enough_pairs k)

theorem rank_ok (k : ℕ) : k+1 ≤ pairCount (leastRank k) :=
  Nat.find_spec (enough_pairs k)

theorem rank_pos (k : ℕ) : 0 < leastRank k := by
  by_contra! h
  have ok := rank_ok k
  simp [pairCount,show leastRank k = 0 by omega] at ok

theorem rank_le (hk : 0 < k) : (leastRank k:ℝ) ≤ 5 * Real.sqrt k := by
  have p := rank_pos k
  have small : pairCount (leastRank k - 1) < k+1 :=
    lt_of_not_ge (Nat.find_min (enough_pairs k) (Nat.sub_lt p (by decide)))
  have one : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  by_cases low : leastRank k ≤ 2
  · have l : (leastRank k:ℝ) ≤ 2 := by exact_mod_cast low
    linarith
  have b : (leastRank k - 1) * (leastRank k - 1 - 1) < 2*(k+1) := by
    unfold pairCount at small
    omega
  have z : ((leastRank k:ℝ)-1) * (leastRank k-1-1) < 2*(k+1) := by
    have e : (((leastRank k - 1) * (leastRank k - 1 - 1):ℕ):ℝ) < (((2*(k+1)):ℕ):ℝ) :=
      by exact_mod_cast b
    push_cast [Nat.cast_sub (by omega : 1 ≤ leastRank k-1),Nat.cast_sub p] at e
    exact e
  have high : (2:ℝ) ≤ leastRank k := by exact_mod_cast (show 2 ≤ leastRank k by omega)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr high)]

def vanCost (k : ℕ) := Real.sqrt k * Real.log (2*k)

theorem rank_size (hk : 0 < k) :
    2*(leastRank k:ℝ)^leastRank k ≤ Real.exp (16 * vanCost k) := by
  have p : 0 < (leastRank k:ℝ) := by exact_mod_cast rank_pos k
  have h : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have ul := rank_le hk
  have l : (1:ℝ) ≤ leastRank k := by exact_mod_cast rank_pos k
  have m : (2:ℝ) ≤ 2*k := by exact_mod_cast (show 2 ≤ 2*k by omega)
  have high : (leastRank k:ℝ) ≤ (2*k:ℝ)^3 := by
    have t : Real.sqrt k ≤ k := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]
    nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) m 2) (Nat.cast_nonneg (α:=ℝ) k)]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp,vanCost]
  have low := Real.log_le_log (by norm_num : (0:ℝ)<2) m
  have z := Real.log_le_log p high
  rw [Real.log_pow] at z
  push_cast at z
  have h₁ := mul_le_mul ul z (Real.log_nonneg l) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h (Real.log_nonneg (by linarith : 1 ≤ (2*k:ℝ)))
  linarith only [h₁,h₂,low]

theorem uniform_input (k : ℕ) :
    Relation (alternating (leastRank k)) (k+1) ∧
      (alternating (leastRank k)).natDegree ≤ leastRank k ^ leastRank k := by
  obtain ⟨h,le⟩ := vandermonde (rank_pos k)
  exact ⟨⟨h.live,h.small,(pow_dvd_pow _ (rank_ok k)).trans h.order⟩,le⟩

theorem without_advice (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) (long : (2*k:ℝ)^4716*B n k ≤ n)
    (cost : Real.exp (1600*vanCost k) ≤ n) : ∃ f, Result n k mode f := by
  obtain ⟨h,le⟩ := uniform_input k
  refine scaled hk cond h sg (inflate (a:=2100) hk long) ?_
  have enough := pow_le_pow_left₀ (by positivity) (rank_size hk) 100
  rw [← Real.exp_nat_mul,show ((100:ℕ):ℝ)*(16*vanCost k) = 1600*vanCost k by ring] at enough
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) 100).trans (by
    exact_mod_cast enough.trans cost)

end Spec

end
end LocalXII
