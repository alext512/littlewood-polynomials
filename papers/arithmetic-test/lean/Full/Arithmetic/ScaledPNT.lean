import Arithmetic.PrimeCurve

/-! Scale the pinned weak prime number theorem to initial segments
ending at a fixed multiple of the block logarithm. -/
namespace Arithmetic
open Filter Finset
open scoped Topology ArithmeticFunction
noncomputable section

def endpoint (m : ℕ) (c : ℝ) := ⌊c*scale m⌋₊+1
def segment (m : ℕ) (c : ℝ) := range (endpoint m c)

variable {m d : ℕ} {c : ℝ}

theorem mem_segment (hm : 0 < m) (hc : 0 < c) :
    d ∈ segment m c ↔ (d:ℝ) ≤ c*scale m := by
  rw [segment,endpoint,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (mul_pos hc (scale_pos hm)).le]

theorem endpoint_atTop (hc : 0 < c) : Tendsto (fun m => endpoint m c) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_succ _)
    (tendsto_nat_floor_atTop.comp (scale_atTop.const_mul_atTop hc))

theorem endpoint_scale (hc : 0 < c) :
    Tendsto (fun m => (endpoint m c:ℝ)/scale m) atTop (𝓝 c) := by
  have hh := scale_atTop.inv_tendsto_atTop.const_add c
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    rw [le_div_iff₀ (scale_pos hm),endpoint,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hs := scale_pos hm
    rw [div_le_iff₀ hs,endpoint,Nat.cast_succ,Pi.inv_apply,add_mul,inv_mul_cancel₀ hs.ne']
    exact add_le_add (Nat.floor_le (mul_pos hc hs).le) le_rfl

theorem segment_limit (hc : 0 < c) :
    Tendsto (fun m => mass (segment m c)/scale m) atTop (𝓝 c) := by
  have he := (mass_limit.comp (endpoint_atTop hc)).mul (endpoint_scale hc)
  rw [one_mul] at he
  refine he.congr (fun m => ?_)
  have hp : (0:ℝ) < endpoint m c := by exact_mod_cast Nat.succ_pos _
  simp only [Function.comp_apply,segment,div_mul_div_cancel₀ hp.ne']

theorem segment_square (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ d ∈ segment m c, (d:ℝ) < (cutoff m)^2 := by
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp scale_atTop
  filter_upwards [eventually_gt_atTop 0,he.eventually_gt_atTop c] with m hm hh
  intro d hd
  have hs := scale_pos hm
  refine ((mem_segment hm hc).mp hd).trans_lt ((mul_lt_mul_of_pos_right hh hs).trans_eq ?_)
  dsimp only [Function.comp_apply,cutoff]
  rw [← Real.rpow_mul_natCast hs.le,show (2:ℝ)/3*↑(2:ℕ) = 1/3+1 by norm_num,
    Real.rpow_add hs,Real.rpow_one]

theorem segment_size (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ d ∈ segment m c, d ≤ m^5 := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop c)] with m hm hh
  intro d hd
  have he := ((mem_segment hm hc).mp hd).trans
    (mul_le_mul hh (scale_le m) (scale_pos hm).le (Nat.cast_nonneg _))
  have hd' : d ≤ m*m := by exact_mod_cast he
  rw [← sq] at hd'
  exact hd'.trans (Nat.pow_le_pow_right hm (by decide))

theorem pp_of_small_square (hm : 0 < m) (hd : IsPrimePow d)
    (hs : (d:ℝ) < (cutoff m)^2) (hl : smallEnd m ≤ d.minFac) : d.Prime := by
  have he : Large m d.minFac := by
    by_contra hn
    exact (not_lt_of_ge hl) ((not_large hm).mp hn)
  have hh : (cutoff m)^2 ≤ (d.minFac:ℝ)^2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (scale_pos hm).le _) he.le _
  have hu : d < d.minFac^2 := by exact_mod_cast hs.trans_le hh
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [minFac_pow_succ hp] at hu
  have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hu
  simpa [show i=0 by omega] using hp

end
end Arithmetic
