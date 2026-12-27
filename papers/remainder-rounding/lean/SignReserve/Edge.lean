import SignReserve.Reflection

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- An admissible degree-one input and its actual monic gcd. -/
theorem count_pair : Signed (1-X) 1 ∧ GcdOf (1-X) 1 (X-C 1) := by
  refine ⟨⟨by decide,?_,by simp,by simp,?_⟩,monic_X_sub_C _,?_,?_⟩
  · rw [show (1-X:ℤ[X]) = -(X-C 1) by simp,natDegree_neg,natDegree_X_sub_C]
  · intro i
    rw [coeff_sub,coeff_one,coeff_X]
    split_ifs <;> norm_num
  · intro i _
    rw [dvd_iff_isRoot,IsRoot,expand_eval,one_pow]
    simp
  · intro H hh
    have e : H ∣ 1-X := by simpa using hh 0 (by decide)
    simpa using (dvd_neg.mpr e)

theorem count_column (i : ℕ) (j : Fin (X-C (1:ℤ)).natDegree) :
    column (X-C (1:ℤ)) i j = 1 := by
  have lt := j.isLt.trans_eq (natDegree_X_sub_C (1:ℤ))
  rw [column,modByMonic_X_sub_C_eq_C_eval,show j.val = 0 by omega,coeff_C_zero]
  simp

theorem count_inputs {n : ℕ} (even : 2 ∣ n) (cap : 0 ≤ allowance 1 n (J 1 2 n) 4) :
    OddOn (column (X-C (1:ℤ))) n 0 ∧
    Box (column (X-C (1:ℤ))) (range n) (allowance 1 n (J 1 2 n) 4) 0 := by
  constructor
  · intro j
    simp only [Pi.zero_apply,count_column,sum_const,card_range,nsmul_eq_mul,mul_one,
      zero_sub,dvd_neg]
    exact_mod_cast even
  · exact ⟨0,fun _ _ => by simpa using cap,by simp⟩

/-- A nonvacuous numerical test, including the stronger four-prescription length. -/
theorem count_test :
    16*1^2*(J 1 2 (2^35)+4+1) ≤ 2^35 ∧
    OddOn (column (X-C (1:ℤ))) (2^35) 0 ∧
    Box (column (X-C (1:ℤ))) (range (2^35)) (allowance 1 (2^35) (J 1 2 (2^35)) 4) 0 := by
  have val : J 1 2 (2^35) = 2*4101*4097*36 := by
    rw [J,Nat.log_pow (by decide : 1 < 2)]
    rfl
  refine ⟨by rw [val]; norm_num,count_inputs (by norm_num) ?_⟩
  rw [val]
  norm_num [allowance]

/-- Even at this test, arbitrary exterior signs cannot be promised. Giving the
whole exterior sign +1 makes target zero impossible for every legal S. -/
theorem all_plus_fails {n : ℕ} (long : 16*1^2*(J 1 2 n+1) ≤ n) (S : Finset ℕ) (sub : S ⊆ range n)
    (small : S.card ≤ J 1 2 n) :
    ¬ ∃ f : ℕ → ℤ, (∀ i ∈ range n, Bit (f i)) ∧
      (∀ i ∈ range n \ S, f i = 1) ∧
      ∑ i ∈ range n, f i • column (X-C (1:ℤ)) i = 0 := by
  rintro ⟨f,bits,ext,eq⟩
  let j : Fin (X-C (1:ℤ)).natDegree := ⟨0,by rw [natDegree_X_sub_C]; decide⟩
  have total := congrFun eq j
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,count_column,mul_one,Pi.zero_apply] at total
  have low : (S.card:ℤ)*(-1) ≤ ∑ i ∈ S, f i := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have h := bits i (sub hi)
    unfold Bit at h
    omega
  rw [← sum_sdiff sub,sum_congr (s₁:=range n \ S) rfl ext,sum_const,
    card_sdiff sub,card_range,nsmul_eq_mul,mul_one] at total
  simp only [pow_two,one_mul,mul_one] at long
  omega

end
end SignReserve
