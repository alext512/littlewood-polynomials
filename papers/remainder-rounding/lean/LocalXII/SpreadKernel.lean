import LocalXII.ExactRows

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

theorem core_bound (le : s ≤ D) (count : ∑ t ∈ Icc 1 D, g t ≤ D) :
    (core s D g).natDegree ≤ D^3 := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ Icc 1 D, g t * D^2 := by
      refine sum_le_sum fun t ht => ?_
      rw [natDegree_pow]
      apply Nat.mul_le_mul_left
      refine (word_degree _ _).trans ?_
      rw [sq]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul le (mem_Icc.mp ht).2)
    _ ≤ _ := by
      rw [← sum_mul,show D^3=D*D^2 by ring]
      exact Nat.mul_le_mul_right _ count

def weight (s D j : ℕ) (g : ℕ → ℕ) (i t : ℕ) :=
  (-1:ℝ)^(i+j) * j.choose i * (core s D g).coeff t

def interval (a R : ℕ) (c : ℝ) : ℝ[X] := C c * X^a * bar R

theorem expand_kernel (le : s ≤ D) (count : ∑ t ∈ Icc 1 D, g t ≤ D) (j Z R : ℕ) :
    kernel s D j Z R g =
      ∑ i ∈ range (j+1), ∑ t ∈ range (D^3+1), interval (Z*i+t) R (weight s D j g i t) := by
  have b := core_bound le count
  have c := SignReserve.pack_back (Nat.lt_succ_of_le b)
  rw [kernel,sub_pow,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e : (core s D g) =
      ∑ t ∈ range (D^3+1), C ((core s D g).coeff t) * X^t := c.symm
  conv_lhs => rw [e,mul_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [interval,weight,map_mul,map_mul,map_pow,map_neg,map_one,map_natCast,
    pow_add,← pow_mul,one_pow]
  ring

theorem interval_coeff (a R : ℕ) (c : ℝ) (i : ℕ) :
    (interval a R c).coeff i = if a ≤ i ∧ i < a+R then c/R else 0 := by
  rw [interval,mul_assoc,coeff_C_mul,mul_comm (X^a),coeff_mul_X_pow']
  split
  next h =>
    split
    next ht =>
      rw [bar,word_coeff _ (by omega),← mul_div_assoc,mul_one]
    next ht =>
      rcases Nat.eq_zero_or_pos R with rfl|p
      · simp [bar,wordPoly]
      rw [bar,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (word_degree _ _)
        (by omega : R-1 < i-a)),mul_zero]
  next h => rw [if_neg (by omega),mul_zero]

end Compression

end
end LocalXII
