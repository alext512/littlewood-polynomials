import LocalXII.NetPrices

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

theorem repay (hj : 0 < j) : 1/(j:ℝ)^2 + 2/((j:ℝ)+1) ≤ 2/(j:ℝ) := by
  have B : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [← le_sub_iff_add_le,show 2/(j:ℝ) - 2/((j:ℝ)+1) = 2/((j:ℝ)*((j:ℝ)+1)) by
    field_simp; ring,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem squares (m : ℕ) : ∑ j ∈ Icc 1 m, 1/(j:ℝ)^2 ≤ 2 := by
  suffices (∑ j ∈ Icc 1 m, 1/(j:ℝ)^2) + 2/((m:ℝ)+1) ≤ 2 from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction m with
  | zero => norm_num
  | succ m ih =>
    have e : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext k
      simp only [mem_insert,mem_Icc]
      omega
    rw [e,sum_insert (by simp)]
    have t := repay (Nat.succ_pos m)
    push_cast at t ⊢
    linarith

theorem change_at (deg : p.natDegree < d) (z : ℂ) :
    eval z p - eval 0 p =
      ∑ j ∈ Icc 1 (d-1), (eval (node j) p - eval 0 p) * eval z (shape d j) := by
  let Q := p - C (eval 0 p)
  have pd : Q.natDegree < d := lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt deg (by rw [natDegree_C]; omega))
  have hm : 0 ∈ range d := mem_range.mpr (by omega)
  have eq : (range d).erase 0 = Icc 1 (d-1) := by
    ext i
    simp only [mem_Icc,mem_range,mem_erase]
    omega
  have e := congrArg (eval z) (interpolate pd)
  rw [eval_finset_sum,← add_sum_erase _ _ hm,eq] at e
  simpa only [Q,eval_sub,eval_C,eval_mul,show node 0=0 by simp [node],sub_self,zero_mul,zero_add] using e

/-- A one-sided discrete replacement for a derivative estimate. -/
theorem sampled (deg : p.natDegree < d) (lo : 0 ≤ x) (hi : x ≤ 1) (pos : 0 ≤ y)
    (test : ∀ i < d, ‖eval (node i) p‖ ≤ y) :
    ‖eval (x:ℂ) p - eval 0 p‖ ≤ 8*x*y := by
  have start : ‖eval 0 p‖ ≤ y := by simpa [node] using test 0 (by omega)
  rw [change_at deg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Icc 1 (d-1), 4*x*y * (1/(j:ℝ)^2) := by
      refine sum_le_sum fun j hj => ?_
      have t := mem_Icc.mp hj
      have r := (norm_sub_le _ _).trans (add_le_add (test j (by omega)) start)
      rw [norm_mul]
      refine (mul_le_mul r (node_bound lo hi hj) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (squares (d-1)) (by positivity : 0 ≤ 4*x*y)).trans_eq (by ring)

end Sampling

end
end LocalXII
