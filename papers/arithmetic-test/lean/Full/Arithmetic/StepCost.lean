import Arithmetic.TimeStep

/-! Quadratic cost in a polynomial moment. The first-order error at
the two boundaries affects at most twice the shift length. -/
namespace Arithmetic
open Finset
noncomputable section

def atTime (T : ℕ) (g : ℝ → ℝ) (i : ℕ) := g (Margin.node T i)

variable {T i j d B : ℕ} {a : ℝ} {g : ℝ → ℝ}

theorem SmoothTest.time_near (h : SmoothTest a g) (hi : i < T) (hj : j < T)
    (hu : i ≤ j+d) (hl : j ≤ i+d) :
    |atTime T g i - atTime T g j| ≤ a * (d/T : ℝ) := by
  apply (h.lip _ (node_mem hi) _ (node_mem hj)).trans
  apply mul_le_mul_of_nonneg_left _ h.pos
  rw [Margin.node,Margin.node,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  have hu' : (i:ℝ) ≤ j + (d:ℝ) := by exact_mod_cast hu
  have hl' : (j:ℝ) ≤ i + (d:ℝ) := by exact_mod_cast hl
  constructor <;> linarith

theorem SmoothTest.time_boundary (h : SmoothTest a g) (hi : i < T) (hd : d ≤ T) :
    |timeStep T d (atTime T g) i - 2*atTime T g i| ≤ 2*(a*(d/T:ℝ)) := by
  have hf := h.time_near (ahead_lt hi hd) hi (d := d)
    (by unfold ahead; split <;> omega) (by unfold ahead; split <;> omega)
  have hb := h.time_near (behind_lt hi hd) hi (d := d)
    (by unfold behind; split <;> omega) (by unfold behind; split <;> omega)
  rw [timeStep,two_mul,two_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hf hb)

theorem SmoothTest.time_center (h : SmoothTest a g) (hl : d ≤ i) (hu : i+d < T) :
    |timeStep T d (atTime T g) i - 2*atTime T g i| ≤ a*(d/T:ℝ)^2 := by
  have ht : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hp : Margin.node T (i+d) = Margin.node T i + (d:ℝ)/T := by
    rw [Margin.node,Margin.node,Nat.cast_add,← add_div]; ring
  have hm : Margin.node T (i-d) = Margin.node T i - (d:ℝ)/T := by
    rw [Margin.node,Margin.node,Nat.cast_sub hl,← sub_div]; ring
  have hh : (d:ℝ)/T ≤ 1/2 := by
    rw [div_le_div_iff₀ ht (by norm_num),one_mul]
    exact_mod_cast (show d*2 ≤ T by omega)
  have hd : (d:ℝ)/T ≤ Margin.node T i := by
    rw [Margin.node,div_le_div_iff_of_pos_right ht]
    exact_mod_cast (show d ≤ i+1 by omega)
  have hb : Margin.node T i + (d:ℝ)/T ≤ 1 := hp ▸ (node_mem hu).2
  rw [timeStep,ahead,if_pos hu,behind,if_pos hl,atTime,atTime,atTime,hp,hm]
  convert h.delta _ _ (by positivity) hh hd hb using 2
  ring

theorem SmoothTest.step_cost (h : SmoothTest a g) (ht : 0 < T) (hd : d ≤ T) :
    ∑ i ∈ range T, |timeStep T d (atTime T g) i - 2*atTime T g i| ≤ 5*a*(d:ℝ)^2/T := by
  let f := fun i => |timeStep T d (atTime T g) i - 2*atTime T g i|
  let bad := fun i => i < d ∨ T ≤ i+d
  have hs : ((range T).filter bad).card ≤ 2*d := by
    have hh : (range T).filter bad ⊆ range d ∪ Ico (T-d) T := by
      intro i hi
      simp only [bad,mem_filter,mem_range] at hi
      simp only [mem_union,mem_range,mem_Ico]
      omega
    refine (card_le_card hh).trans ((card_union_le _ _).trans ?_)
    rw [card_range,Nat.card_Ico]
    omega
  have ha := h.pos
  have hb (s : Finset ℕ) (f : ℕ → ℝ) (b : ℝ) (n : ℕ) (hn : s.card ≤ n)
      (hb : 0 ≤ b) (hf : ∀ i ∈ s, f i ≤ b) :
      ∑ i ∈ s, f i ≤ n * b := by
    refine (sum_le_card_nsmul _ _ b hf).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb
  have hc := hb _ f (2*(a*(d/T:ℝ))) _ hs (by positivity)
    (fun _ hi => h.time_boundary (mem_range.mp (mem_filter.mp hi).1) hd)
  have hh := hb ((range T).filter fun i => ¬bad i) f (a*(d/T:ℝ)^2)
    T ((card_filter_le _ _).trans_eq (card_range _)) (by positivity) (by
      intro i hi
      have hh := (mem_filter.mp hi).2
      unfold bad at hh
      exact h.time_center (by omega) (by omega))
  change ∑ i ∈ range T, f i ≤ _
  rw [← sum_filter_not_add_sum_filter _ bad]
  refine (add_le_add hh hc).trans_eq ?_
  push_cast
  field_simp
  ring

end
end Arithmetic
