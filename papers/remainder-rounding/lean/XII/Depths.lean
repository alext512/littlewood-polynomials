import XII.Dominates

/-! Uniform one-sided errors for b. The half-step at Q locates the first free row. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r n k d : ℕ}

def Tight (n k : ℕ) : Prop :=
  ∀ d, IsPrimePow d → depth n k d ≤ b n k d + 1 ∧ (b n k d:ℝ) < depth n k d + 1/4

theorem Range.tight (h : Range n k)
    (ht : 8*ratioK n k*level k ≤ Real.log n) : Tight n k := by
  intro d hd
  refine ⟨h.depth_b hd,?_⟩
  have he := Real.log_lt_log (charge_pos h.npos _) (mem_indices.mp (b_mem h.pos hd h.order.le)).2
  rw [Real.log_exp,charge_log h.npos] at he
  have hb : (b n k d:ℝ) ≤ 2*ratioK n k :=
    (h.b_depth hd).trans (mul_le_mul_of_nonneg_left (h.depth_le hd) (by norm_num))
  have hl : Real.log k ≤ level k := Real.log_le_log (by exact_mod_cast h.pos)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hf := (factorial_log (b_le n k d)).trans
    (mul_le_mul hb hl (Real.log_natCast_nonneg _) (by have := h.ratio_pos; positivity))
  rw [depth,← sub_lt_iff_lt_add,lt_div_iff₀ h.log_pos]
  linarith only [ht,hf,he]

theorem Family.tight (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, Tight (sites P Q r) (demand Q r) := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.mild hA,eventually_ge_atTop (3*Q.totient),
    eventually_log_small (96*(Q.totient:ℝ)) (by norm_num : (0:ℝ)<1/2) 1]
    with r hm hr he
  have hp := h.phi_two
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left (h.ratio_upper (by omega : 0 < r))
    (by norm_num : (0:ℝ) ≤ 8)) (h.level_le hr) (level_pos hm.1.pos).le (by positivity)
  rw [pow_one] at he
  exact hm.1.tight (hx.trans (le_trans (by linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) r)]) (h.quadratic r)))

theorem Family.score_Q (h : Family P Q) (r : ℕ) :
    score (demand Q r) Q = ((r:ℝ)+1/2)*((r:ℝ)^2*Real.log Q.minFac) := by
  have hp := Nat.totient_pos.mpr h.right.pos
  rw [score_eq,h.k_eq,rate]
  field_simp
  ring

theorem Family.depth_Q (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, (r:ℝ) < depth (sites P Q r) (demand Q r) Q ∧
      depth (sites P Q r) (demand Q r) Q ≤ (r:ℝ)+1/2 := by
  filter_upwards [h.log_error.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 8] with r hu hr
  have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hh := h.quadratic r
  have hn := lt_of_lt_of_le (by positivity : 0 < (r:ℝ)^2 / 2) hh
  rw [depth,h.score_Q,lt_div_iff₀ hn,div_le_iff₀ hn]
  refine ⟨?_,mul_le_mul_of_nonneg_left (grid_lower _ _ _) (by positivity)⟩
  linarith only [hu,hh,hr',mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α:=ℝ) r)]

theorem change_rate (P Q n k : ℕ) :
    depth n k P * rate Q = depth n k Q * rate P := by
  rw [depth_eq,depth_eq,mul_right_comm]

theorem Family.balance (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop,
      let n := sites P Q r
      let k := demand Q r
      b n k Q = r ∧ |(b n k P:ℝ) - proportion P Q*r| ≤ 1 + proportion P Q ∧
        rate P*r - rate Q ≤ b n k P * rate Q := by
  filter_upwards [h.depth_Q,h.tight] with r hq hh
  let n := sites P Q r
  let k := demand Q r
  have h1 := hh Q h.right
  have h2 := hh P h.left
  have hp := rate_pos h.left
  have ht := rate_pos h.right
  have he := change_rate P Q n k
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have hl : (r:ℝ) < b n k Q + 1 := hq.1.trans_le h1.1
    have hu : (b n k Q:ℝ) < r+1 := by linarith [h1.2,hq.2]
    have hy : r < b n k Q + 1 := by exact_mod_cast hl
    have hw : b n k Q < r + 1 := by exact_mod_cast hu
    exact Nat.le_antisymm (Nat.le_of_lt_succ hw) (Nat.le_of_lt_succ hy)
  · rw [abs_le,proportion]
    constructor
    · apply le_of_mul_le_mul_right _ ht
      field_simp
      linarith only [he,mul_le_mul_of_nonneg_right h2.1 ht.le,
        mul_le_mul_of_nonneg_right hq.1.le hp.le,ht,hp]
    apply le_of_mul_le_mul_right _ ht
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_right h2.2.le ht.le,
      mul_le_mul_of_nonneg_right hq.2 hp.le,ht,hp]
  linarith only [he,mul_le_mul_of_nonneg_right h2.1 ht.le,
    mul_le_mul_of_nonneg_right hq.1.le hp.le]

end
end XII
