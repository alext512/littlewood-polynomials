import LocalXII.NormalizeE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {L : ℤ[X]} {k : ℕ}

theorem one_more (h : Relation L k) :
    Relation (L * (1-X^(L.natDegree+1))) (k+1) ∧
      (L * (1-X^(L.natDegree+1))).natDegree+1 ≤ 2*(L.natDegree+1) := by
  let d := L.natDegree+1
  have pos : 0 < d := Nat.succ_pos _
  have nz : (1-X^d:ℤ[X]) ≠ 0 := by
    intro e
    have x := congrArg (eval (0:ℤ)) e
    simp [pos.ne'] at x
  have root : (X-1:ℤ[X]) ∣ (1-X^d) := by
    rw [← C_1,dvd_iff_isRoot,IsRoot.def]
    simp
  refine ⟨⟨mul_ne_zero h.live nz,?_,?_⟩,?_⟩
  · intro j
    rw [mul_sub,mul_one,coeff_sub,coeff_mul_X_pow']
    by_cases small : j < L.natDegree+1
    · simpa [not_le.mpr small] using h.small j
    have z := coeff_eq_zero_of_natDegree_lt (p:=L) (show L.natDegree < j by omega)
    rw [z,if_pos (le_of_not_gt small)]
    rcases h.small (j-(L.natDegree+1)) with e|e|e <;> simp [e]
  · rw [pow_succ]
    exact mul_dvd_mul h.order root
  · have u : (1-X^d:ℤ[X]).natDegree ≤ d := by
      exact natDegree_sub_le _ _ |>.trans (by simp)
    exact (Nat.succ_le_succ (le_trans natDegree_mul_le (Nat.add_le_add_left u _))).trans
      (by unfold d; omega)

end Spec

end
end LocalXII
