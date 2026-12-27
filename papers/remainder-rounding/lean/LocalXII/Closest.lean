import LocalXII.ScalarChoice

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

def closeTo (n : ℕ) (B : ℝ[X]) : ℤ[X] :=
  wordPoly ℤ n fun i => ⌊B.coeff i + 1/2⌋

theorem closeTo_spec (small : B.natDegree < n) :
    (closeTo n B).natDegree < n ∧ ∀ i, |((closeTo n B).map toReal - B).coeff i| ≤ 1/2 := by
  let f := fun i => ⌊B.coeff i + 1/2⌋
  have hj : (wordPoly ℤ n f).natDegree < n := (word_degree n f).trans_lt (by omega)
  unfold closeTo
  refine ⟨hj,fun i => ?_⟩
  rw [coeff_sub,coeff_map]
  by_cases hi : i < n
  · rw [word_coeff _ hi]
    change |(⌊B.coeff i + 1/2⌋:ℝ) - B.coeff i| ≤ 1/2
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (B.coeff i + 1/2)],
      by linarith [Int.floor_le (B.coeff i + 1/2)]⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hj.trans_le (not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (small.trans_le (not_lt.mp hi)),map_zero,sub_zero,abs_zero]
    norm_num
  
def adjacent (V : ℤ[X]) (B : ℝ[X]) : ℤ[X] :=
  V + C (if (V.map toReal - B).coeff 0 ≤ 0 then 1 else -1)

def pick (n : ℕ) (B : ℝ[X]) : Option ℂ → ℤ[X]
  | none => closeTo n B
  | some c =>
    let V := closeTo n B
    if eval (1:ℂ) (V.map toC) = c then adjacent V B else V

theorem pick_spec (small : B.natDegree < n) (bad : Option ℂ) :
    (pick n B bad).natDegree < n ∧
      (∀ i, |((pick n B bad).map toReal - B).coeff i| ≤ roundingRadius bad) ∧
      (∀ c, bad = some c → eval (1:ℂ) ((pick n B bad).map toC) ≠ c) := by
  let V := closeTo n B
  obtain ⟨hV,e⟩ := closeTo_spec small
  cases bad with
  | none => exact ⟨hV,e,by simp⟩
  | some c =>
    simp only [pick]
    by_cases hit : eval (1:ℂ) (V.map toC) = c
    · simp only [V] at hit
      simp only [if_pos hit]
      let y := (V.map toReal - B).coeff 0
      let k : ℤ := if y ≤ 0 then 1 else -1
      have u : (k : ℂ) ≠ 0 := by unfold k; split <;> norm_num
      have bound : |y + (k:ℝ)| ≤ 1 := by
        have h : |y| ≤ 1/2 := e 0
        obtain ⟨a,b⟩ := abs_le.mp h
        unfold k
        split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
      refine ⟨natDegree_add_le V (C k) |>.trans_lt (max_lt hV (by simp; omega)),?_,?_⟩
      · intro i
        change |((V+C k).map toReal - B).coeff i| ≤ 1
        rw [Polynomial.map_add,map_C,show V.map toReal + C (toReal k) - B =
          V.map toReal - B + C (toReal k) by ring,coeff_add,coeff_C]
        by_cases hi : i = 0
        · rw [if_pos hi,hi]
          exact bound
        rw [if_neg hi,add_zero]
        exact (e _).trans (by norm_num [roundingRadius])
      · intro z hz
        cases hz
        change eval (1:ℂ) ((V+C k).map toC) ≠ c
        rw [Polynomial.map_add,map_C,eval_add,eval_C,show eval (1:ℂ) (V.map toC) = c from hit]
        exact fun eq => u (add_eq_left.mp eq)
    · simp only [V] at hit
      simp only [if_neg hit]
      refine ⟨hV,fun i => (e i).trans (by norm_num [roundingRadius]),?_⟩
      rintro z h
      cases h
      exact hit

end Direct

end
end LocalXII
