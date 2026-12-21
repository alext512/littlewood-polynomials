import Arithmetic.Grid

/-! Sum over an incomplete block, and over the translated right end
of the grid. The omitted portion is counted once for each shift. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k n T J L i j R : ℕ} {s t : Finset ℕ} {Q : Amplitudes} {u : ℕ → ℝ} {a : ℝ}

theorem Grid.tail (h : Grid n T J) (ha : 0 ≤ a)
    (hu : ∀ j < n, u j ≤ a) :
    ∑ j ∈ range n, u j ≤ gridSum T J (fun i j => u (i*J+j)) + J*a := by
  rw [grid_flat,← sum_range_add_sum_Ico u h.le]
  apply add_le_add le_rfl
  have he := sum_le_card_nsmul (Ico (T*J) n) u a fun j hj => hu j (mem_Ico.mp hj).2
  rw [nsmul_eq_mul,Nat.card_Ico] at he
  have := h.lt
  exact he.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n-T*J ≤ J by omega)) ha)

theorem Grid.shift_sum (h : Grid n T J) (R : ℕ) (hu : ∀ j, 0 ≤ u j) :
    gridSum T J (fun i j => u (i*J+j+R)) ≤ ∑ j ∈ range (n+R), u j := by
  rw [grid_flat T J (fun k => u (k+R))]
  have hh := sum_Ico_eq_sum_range u R (T*J+R)
  rw [Nat.add_sub_cancel] at hh
  simp_rw [add_comm R] at hh
  rw [← hh]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr
    ((mem_Ico.mp hj).2.trans_le (Nat.add_le_add_right h.le R))) fun j _ _ => hu j

theorem Grid.budget (h : Grid n T J) (ha : 0 ≤ a) :
    gridSum T J (fun _ _ => a/n) ≤ a := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  rw [grid_const,← mul_div_assoc,div_le_iff₀ hn,mul_comm a]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) ha

theorem Grid.shift_close (h : Grid n T J) (hi : i < T) (hj : j < J) (R : ℕ) :
    |Margin.node T i - Margin.node n (i*J+j+R)| ≤ (2*J+R)/(n:ℝ) := by
  refine (abs_sub_le _ (Margin.node n (i*J+j)) _).trans ?_
  rw [add_div]
  refine add_le_add (h.close hi hj) ?_
  rw [Margin.node,Margin.node,Nat.cast_add (i*J+j),← sub_div,
    show (↑(i*J+j:ℕ)+1:ℝ) - (↑(i*J+j:ℕ)+R+1) = -(R:ℝ) by ring,neg_div,abs_neg,
    abs_of_nonneg (by positivity)]

def guardMass (m n : ℕ) (s : Finset ℕ) (Q : Amplitudes) (j : ℕ) :=
  if j < n then ‖sample s Q n j‖ else (m:ℝ)^200

theorem guard_nonneg (m n : ℕ) (s : Finset ℕ) (Q : Amplitudes) (j : ℕ) :
    0 ≤ guardMass m n s Q j := by unfold guardMass; split <;> positivity

theorem SupportRow.guard (hq : SupportRow m k n s Q) (R : ℕ) :
    ∑ j ∈ range (n+R), guardMass m n s Q j = n + R*(m:ℝ)^200 := by
  rw [sum_range_add]
  have he : ∑ j ∈ range n, guardMass m n s Q j = n :=
    (sum_congr rfl fun j hj => if_pos (mem_range.mp hj)).trans hq.total
  rw [he]
  simp [guardMass]

theorem SupportRow.frozen_slot (hq : SupportRow m k n s Q) (hs : Roster m k s)
    (h : Grid n T J) (hi : i < T) (hj : j < J) (R : ℕ) :
    ‖signal s Q (Margin.node T i) (i*J+j+R)‖ ≤
      guardMass m n s Q (i*J+j+R) + ((m:ℝ)^200 * (2*J+R))/n := by
  unfold guardMass
  split_ifs with he
  · have hh := hq.toScaled.lip hs (Subset.refl _) (node_mem hi) (node_mem he) (i*J+j+R)
    have hv := hh.trans (mul_le_mul_of_nonneg_left (h.shift_close hi hj R) (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 200))
    rw [← mul_div_assoc] at hv
    have hu := (norm_sub_norm_le _ _).trans hv
    exact (sub_le_iff_le_add.mp hu).trans_eq (add_comm _ _)
  · exact (hq.toScaled.norm hs (Subset.refl _) (node_mem hi) _).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (by positivity)) (Nat.cast_nonneg _)))

theorem SupportRow.frozen_sum (hq : SupportRow m k n s Q) (hs : Roster m k s)
    (h : Grid n T J) (hR : R ≤ J*m^84) :
    gridSum T J (fun i j => ‖signal s Q (Margin.node T i) (i*J+j+R)‖) ≤
      n + (m:ℝ)^290*J := by
  have ha := grid_le (fun i hi j hj => hq.frozen_slot hs h hi hj R)
  rw [grid_add] at ha
  have hh := h.shift_sum R (guard_nonneg m n s Q)
  rw [hq.guard] at hh
  have hc := ha.trans (add_le_add hh (h.budget (by positivity : 0 ≤ (m:ℝ)^200*(2*J+R))))
  have hb : (R:ℝ) ≤ J*(m:ℝ)^84 := by exact_mod_cast hR
  have h1 := mul_le_mul_of_nonneg_right hb (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 200)
  have h2 := absorb_const (i := 1) (j := 284) (n := 290) hs.room.1
    (by norm_num : (4:ℝ) ≤ _) (by decide)
  have hm := hs.room.1
  have h3 := pow_le_pow_right₀ (show 1 ≤ (m:ℝ) by exact_mod_cast (show 1 ≤ m by omega))
    (by decide : 200 ≤ 284)
  linarith only [hc,h1,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) J),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) J)]

end
end Arithmetic
