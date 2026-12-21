import Arithmetic.Direct

/-! Discrete choice of smoothing radius and the quadratic error term.
The ceiling costs less than one column and the incomplete row is allowed. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {m n h J L T B : ℕ} {a u w θ D V : ℝ}

theorem Grid.area (hg : Grid n T J) (hn : InBlock m n) :
    (block m:ℝ) ≤ 2*((J:ℝ)*T) := by
  rw [mul_comm (J:ℝ)]
  exact (by exact_mod_cast hn.1 : (block m:ℝ) ≤ n).trans hg.half

theorem Grid.radius (hg : Grid n T J) (hn : InBlock m n)
    (hl : 8*(J:ℝ) ≤ D) (hu : 4*D ≤ block m) :
    ∃ B : ℕ, 8 ≤ B ∧ B ≤ T ∧ D ≤ (J:ℝ)*B ∧ (J:ℝ)*B ≤ 2*D := by
  have hj : (0:ℝ) < J := by exact_mod_cast hg.cols
  have hd : 0 ≤ D := by linarith
  let B := ⌈D/(J:ℝ)⌉₊
  have he : D ≤ (J:ℝ)*B := (div_le_iff₀' hj).mp (Nat.le_ceil _)
  have he' : (J:ℝ)*B ≤ 2*D := by
    have hh := Nat.ceil_lt_add_one (div_nonneg hd hj.le)
    have h' := mul_lt_mul_of_pos_left hh hj
    rw [mul_add,mul_div_cancel₀ _ hj.ne',mul_one] at h'
    unfold B
    linarith
  refine ⟨B,?_,?_,he,he'⟩
  · have hh : (8:ℝ) ≤ B := le_of_mul_le_mul_left (by linarith) hj
    exact_mod_cast hh
  · have hh : (B:ℝ) ≤ T := le_of_mul_le_mul_left (by linarith [hg.area hn]) hj
    exact_mod_cast hh

theorem Grid.smooth_upper (hg : Grid n T J) (hn : InBlock m n)
    (hb : (J:ℝ)*B ≤ 2 * sizeAt m w) :
    smoothError m T J B ≤ 40 * (m:ℝ)^200 * sizeAt m (2*w-1) := by
  have hj : (0:ℝ) < J := by exact_mod_cast hg.cols
  have ht : (0:ℝ) < T := by exact_mod_cast hg.rows
  have hx : (0:ℝ) < block m := by exact_mod_cast block_pos _
  have he : sizeAt m (2*w-1) * (block m:ℝ) = sizeAt m w ^ 2 := by
    rw [sizeAt_mul_block,sub_add_cancel,two_mul,sizeAt_add,sq]
  calc
    _ = 5 * (m:ℝ)^200 * ((J:ℝ)*B)^2 / ((J:ℝ)*T) := by
      unfold smoothError
      field_simp
      ring
    _ ≤ 5 * (m:ℝ)^200 * (2 * sizeAt m w)^2 / ((block m:ℝ) / 2) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [hg.area hn])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = _ := by
      rw [div_div_eq_mul_div,div_eq_iff hx.ne',mul_assoc (40 * (m:ℝ)^200),he]
      ring

theorem Grid.smooth_cost (hg : Grid n T J) (hn : InBlock m n) (hm : 0 < m)
    (hb : (J:ℝ)*B ≤ 2 * sizeAt m w) (hh : sizeAt m θ ≤ h)
    (hc : 160 * (m:ℝ)^280 * sizeAt m (2*w-1) ≤ sizeAt m θ) :
    smoothError m T J B ≤ loss m n h * n / 4 := by
  apply (hg.smooth_upper hn hb).trans
  rw [loss_mul hm hn.pos,div_div,le_div_iff₀ (by positivity)]
  linarith only [hc.trans hh]

structure BlurBudget (m J L : ℕ) (a u w θ V : ℝ) : Prop where
  base : BaseBudget m J θ
  lower : 8*(J:ℝ) ≤ sizeAt m w
  upper : 4*sizeAt m w ≤ block m
  smooth : 160 * (m:ℝ)^280 * sizeAt m (2*w-1) ≤ sizeAt m θ
  large : 3*sizeAt m w + 12*reserve m (sizeAt m u) ≤ V
  small : 16*(L:ℝ)*reserve m V ≤ block m
  slack : 128*(L:ℝ)*reserve m (sizeAt m a) ≤ sizeAt m w

theorem BlurBudget.pair (hc : BlurBudget m J L a u w θ V) (hg : Grid n T J)
    (hn : InBlock m n) (hm : 0 < m) (hh : sizeAt m θ ≤ h) :
    ∃ B, PairBudget m n T J L B (margin m (eps m)) (loss m n h)
      (sizeAt m a) (sizeAt m u) V V := by
  obtain ⟨B,h0,h1,hl,hu⟩ := hg.radius hn hc.lower hc.upper
  have he := hc.base.cost_bound hm hn hh
  have hs := hg.smooth_cost hn hm hu hh hc.smooth
  have hw := sizeAt_pos m w
  have hj : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have hu' := sizeAt_pos m u
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm'' := one_le_pow₀ (n := 25) hm'
  have huV : sizeAt m u ≤ V := by
    have hL := hc.large
    unfold reserve at hL
    linarith only [hL,hw,hu',mul_le_mul_of_nonneg_right hm'' hu'.le]
  refine ⟨B,h0,h1,?_,?_,?_,hc.slack.trans hl⟩
  · linarith only [he,hs]
  · linarith only [hu,hc.large,hc.lower,hj]
  · have hres : reserve m (sizeAt m u) ≤ reserve m V :=
      mul_le_mul_of_nonneg_left huV (by positivity)
    linarith only [hc.small,hg.area hn,mul_le_mul_of_nonneg_left hres (Nat.cast_nonneg (α := ℝ) L)]

end
end Arithmetic
