import Arithmetic.Round

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {n : ℕ} {B : ℝ[X]}

def roundingRadius : Option ℂ → ℝ
  | none => 1/2
  | some _ => 1

theorem radius_pos (bad : Option ℂ) : 0 < roundingRadius bad ∧ roundingRadius bad ≤ 1 := by
  cases bad <;> norm_num [roundingRadius]

theorem nearest_poly (small : B.natDegree < n) :
    ∃ U : ℤ[X], U.natDegree < n ∧ ∀ i, |(U.map toReal - B).coeff i| ≤ 1/2 := by
  let f := fun i => ⌊B.coeff i + 1/2⌋
  have hj : (wordPoly ℤ n f).natDegree < n := (word_degree n f).trans_lt (by omega)
  refine ⟨wordPoly ℤ n f,hj,fun i => ?_⟩
  rw [coeff_sub,coeff_map]
  by_cases hi : i < n
  · rw [word_coeff _ hi]
    change |(⌊B.coeff i + 1/2⌋:ℝ) - B.coeff i| ≤ 1/2
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (B.coeff i + 1/2)],
      by linarith [Int.floor_le (B.coeff i + 1/2)]⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hj.trans_le (not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (small.trans_le (not_lt.mp hi)),map_zero,sub_zero,abs_zero]
    norm_num

theorem grid_round (small : B.natDegree < n) (bad : Option ℂ) :
    ∃ U : ℤ[X], U.natDegree < n ∧
      (∀ i, |(U.map toReal - B).coeff i| ≤ roundingRadius bad) ∧
      (∀ c, bad = some c → eval (1:ℂ) (U.map toC) ≠ c) := by
  obtain ⟨V,hV,e⟩ := nearest_poly small
  cases bad with
  | none => exact ⟨V,hV,e,by simp⟩
  | some c =>
    by_cases hit : eval (1:ℂ) (V.map toC) = c
    · let y := (V.map toReal - B).coeff 0
      let k : ℤ := if y ≤ 0 then 1 else -1
      have u : (k : ℂ) ≠ 0 := by unfold k; split <;> norm_num
      have bound : |y + (k:ℝ)| ≤ 1 := by
        have h : |y| ≤ 1/2 := e 0
        obtain ⟨a,b⟩ := abs_le.mp h
        unfold k
        split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
      refine ⟨V+C k,natDegree_add_le _ _ |>.trans_lt (max_lt hV (by simp; omega)),?_,?_⟩
      · intro i
        rw [Polynomial.map_add,map_C,show V.map toReal + C (toReal k) - B =
          V.map toReal - B + C (toReal k) by ring,coeff_add,coeff_C]
        by_cases hi : i = 0
        · rw [if_pos hi,hi]
          exact bound
        rw [if_neg hi,add_zero]
        exact (e _).trans (by norm_num [roundingRadius])
      · intro z hz
        cases hz
        rw [Polynomial.map_add,map_C,eval_add,eval_C,hit]
        exact fun eq => u (add_eq_left.mp eq)
    · refine ⟨V,hV,fun i => (e i).trans (by norm_num [roundingRadius]),?_⟩
      rintro z h
      cases h
      exact hit

end
end LocalXII
