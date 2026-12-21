import Arithmetic.ContinuousCore
import Arithmetic.BaseBudget

/-! Uniform margins along any sequence of blocks. The power 160 refers
to log X as in the actual translated moment estimate. -/
namespace Arithmetic.ContinuousTime
open Filter
open scoped Topology
noncomputable section

def floorMargin (m : ℕ) (θ : ℝ) := sizeAt m (θ-1) / (2*(m:ℝ)^160)

variable {m n h J : ℕ} {a b θ x w : ℝ} {M K : ℕ → ℕ} {f : ℕ → ℝ}

theorem size_div (m : ℕ) (a : ℝ) :
    sizeAt m (a-1) = sizeAt m a / block m := by
  apply (eq_div_iff (by exact_mod_cast (block_pos m).ne' : (block m:ℝ) ≠ 0)).mpr
  rw [sizeAt_mul_block,sub_add_cancel]

theorem floor_le (hm : 0 < m) (hn : InBlock m n) (hh : sizeAt m θ ≤ h) :
    floorMargin m θ ≤ marginGain m n h := by
  have hn' := hn.pos
  have hb := block_pos m
  have hs := scale_pos hm
  have hu : (n:ℝ) ≤ 2*block m := by exact_mod_cast hn.2.le
  rw [floorMargin,size_div,div_div,marginGain]
  refine div_le_div₀ (Nat.cast_nonneg _) hh (by positivity) ?_
  refine (mul_le_mul hu (pow_le_pow_left₀ hs.le (scale_le m) 160) (by positivity)
    (by positivity)).trans_eq ?_
  ring

theorem gain_bounds (hm : 4 ≤ m) (hn : InBlock m n) (hh : sizeAt m θ ≤ h) (hh' : h ≤ n) :
    0 < marginGain m n h ∧ marginGain m n h ≤ 1 := by
  have h0 : 0 < m := by omega
  have h1 := sizeAt_pos m (θ-1)
  exact ⟨lt_of_lt_of_le (by unfold floorMargin; positivity) (floor_le h0 hn hh),
    (gain_le_loss hm hn.pos _).trans (loss_bounds h0 hh').2⟩

theorem divided (hf : Growth M f a) :
    Growth M (fun i => f i / block (M i)) (a-1) := by
  have hh := hf.mul (growth_size M (-1))
  have hi (m : ℕ) : sizeAt m (-1) = (block m:ℝ)⁻¹ := by
    rw [show (-1:ℝ) = 0-1 by ring,size_div,sizeAt_zero,one_div]
  simpa only [hi,div_eq_mul_inv,sub_eq_add_neg] using hh

theorem growth_allowance (hf : Growth M f a) (hm : Tendsto M atTop atTop) :
    Growth M (fun i => allowance (M i) (f i)) (a-1) :=
  divided (hf.polynomial hm 21)

theorem growth_grid (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1) :
    Growth M (fun i => gridCost (M i) (stride (M i) (K i) a) (block (M i))) (x/a-1) :=
  divided ((hr.stride_growth ha ha').polynomial hr.blocks 27)

theorem below_floor (hm : Tendsto M atTop atTop) (hf : Growth M f a) (ha : a < θ-1) :
    ∀ᶠ i in atTop, f i ≤ floorMargin (M i) θ := by
  have he := ((hf.polynomial hm 160).const_mul hm (by norm_num : (0:ℝ) ≤ 2)).bound _ ha
  filter_upwards [he,hm.eventually_gt_atTop 0] with i hi hp
  rw [floorMargin,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) hi

theorem grid_mono (m J : ℕ) (hn : InBlock m n) :
    gridCost m J n ≤ gridCost m J (block m) :=
  div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast block_pos m)
    (by exact_mod_cast hn.1)

theorem rate_room (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) (hw : 2*w-1 < θ) :
    ∀ᶠ i in atTop, ∀ n h, InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) →
      headroom (M i) n (stride (M i) (K i) a) (margin (M i) (eps (M i)))
        (marginGain (M i) n h) (sizeAt (M i) (w-1)) := by
  have hm := hr.blocks
  have ht := (div_nonneg hr.nonneg ha.le).trans_lt hx
  have hj := (growth_grid hr ha ha').const_mul hm (by norm_num : (0:ℝ) ≤ 2)
  have hc := (growth_size M (w-1)).mul (growth_size M (w-1))
  have hs := hc.polynomial hm 52
  have h₁ := ((hj.add_max hs hm).polynomial hm 10).const_mul hm (by norm_num : (0:ℝ) ≤ 336)
  have h₂ := ((growth_margin hm).add_max h₁ hm).const_mul hm (by norm_num : (0:ℝ) ≤ 2)
  have hu := below_floor hm h₂ (θ := θ)
    (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
  filter_upwards [hu,hm.eventually_gt_atTop 0] with i hi hp
  intro n h hn hh
  have he := hi.trans (floor_le hp hn hh)
  have hg := grid_mono (M i) (stride (M i) (K i) a) hn
  have hh' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (scale_pos hp).le (scale_le (M i)) 52)
    (sq_nonneg (sizeAt (M i) (w-1)))
  rw [headroom,le_div_iff₀ (by norm_num),mul_comm]
  refine le_trans ?_ he
  rw [← mul_assoc (336:ℝ),sq]
  rw [sq] at hh'
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg
      (by norm_num : (0:ℝ) ≤ 2)) hh') (by positivity : 0 ≤ 336*(M i:ℝ)^10)) _) (by norm_num)

theorem direct_slot (hm : Tendsto M atTop atTop) (ha : a < θ) :
    ∀ᶠ i in atTop, 2*allowance (M i) (sizeAt (M i) a) ≤ floorMargin (M i) θ :=
  below_floor hm ((growth_allowance (growth_size M a) hm).const_mul hm (by norm_num)) (by linarith)

end
end Arithmetic.ContinuousTime
