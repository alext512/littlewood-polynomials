import SignReserve.Gcd

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

def base : ℤ[X] := (1-X)*(1-X^2)
def relation : ℤ[X] := base * (1-X^4-X^8)

theorem base_id : base = X^3-X^2-X+1 := by unfold base; ring

theorem base_degree : base.natDegree = 3 := by
  unfold base
  rw [natDegree_mul (by intro h; have := congrArg (fun Q : ℤ[X] => Q.coeff 0) h; simp at this)
    (by intro h; have := congrArg (fun Q : ℤ[X] => Q.coeff 0) h; simp at this),
    natDegree_sub_eq_right_of_natDegree_lt (by simp),
    natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X,natDegree_X_pow]

theorem base_monic : base.Monic := by
  rw [Monic,leadingCoeff,base_degree,base_id]
  norm_num [coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]

def pattern (i : ℕ) : ℤ := if i%4=0 ∨ i%4=3 then 1 else -1

def mask (i : ℕ) : ℤ :=
  if i < 4 then pattern i else if i < 12 then -pattern i else 0

theorem by_index (i : ℕ) : relation.coeff i = mask i := by
  have v : relation =
      1-X-X^2+X^3-X^4+X^5+X^6-X^7-X^8+X^9+X^10-X^11 := by unfold relation base; ring
  rw [v]
  simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]
  by_cases small : i < 12
  · interval_cases i <;> norm_num [mask,pattern]
  · simp (disch := omega) only [mask,if_neg,sub_zero,add_zero]

theorem relation_signed : Signed relation 11 := by
  refine ⟨by decide,?_,by rw [by_index]; decide,by simp [relation,base],?_⟩
  · apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [by_index,mask,if_neg (by omega),if_neg (by omega)]
    · exact le_natDegree_of_ne_zero (show relation.coeff 11 ≠ 0 by rw [by_index]; decide)
  · intro i
    rw [by_index,mask]
    unfold pattern
    split_ifs <;> norm_num

end Demo

end
end LocalXII
