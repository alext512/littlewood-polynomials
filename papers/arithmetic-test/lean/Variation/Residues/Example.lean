import Residues.Formula

namespace Residues
noncomputable section

def atom : Seq ℚ := Finsupp.single 0 1

def bump (_ i : ℕ) : ℚ := if i=0 then 1/2 else if i=1 then -(1/2) else 0

theorem bump_zero : Centered {3} bump := by
  intro p hp
  have e : p = 3 := Finset.mem_singleton.mp hp
  subst p
  norm_num [mean,Finset.sum_range_succ,bump]

theorem marginals :
    (∀ a < 3, classSum 3 a (chain 1 [3,5] atom) = 1/3) ∧
    (∀ b < 5, classSum 5 b (chain 1 [3,5] atom) = 1/5) := by
  have t : Positive [3,5] := by simp [Positive]
  have m : mass atom = 1 := by rw [mass,atom,score_single,one_mul]
  constructor
  · intro a ha
    rw [uniform (by decide : 0 < 3) (by decide : Nat.Coprime 1 3) t (by simp) ha,m]
    norm_num
  · intro b hb
    rw [uniform (by decide : 0 < 5) (by decide : Nat.Coprime 1 5) t (by simp) hb,m]
    norm_num

theorem two_draws (f : ℤ → ℚ) :
    score (chain 1 [3,5] atom) f = pull 1 3 (pull 1 5 f) 0 := by
  rw [chain,chain,chain,duality,duality,atom,score_single,one_mul]

theorem nonuniform : classSum 15 3 (chain 1 [3,5] atom) = 1/5 := by
  rw [as_score,two_draws]
  simp only [pull,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  decide +kernel

theorem bare_bias : classSum 5 3 (output 1 [3,5] {3} bump 1 0 atom) = 1/10 := by
  rw [as_score,score_output,Finset.sum_singleton,two_draws]
  have zero : score (chain 1 [3,5] (0 : Seq ℚ)) (table 5 (cell 3)) = 0 := by
    rw [chain,chain,chain,duality,duality]
    simp [score_eq]
  rw [zero]
  simp only [pull,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  decide +kernel

theorem with_pair : classSum 5 3 (output 1 [3,5,15] {3} bump 1 0 atom) = 0 := by
  have r : Ready 1 {3,5} [3,5,15] := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [Positive]
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro _ (rfl|rfl) <;> decide
    · simp
    · simp
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro _ (rfl|rfl) _ (rfl|rfl) ne <;> first | contradiction | decide
  rw [removed_class r (by simp) bump_zero (by simp : 5 ∈ ({3,5} : Finset ℕ)) _ _ _
    (by decide : 3 < 5)]
  simp [mass,score_eq]

end
end Residues
