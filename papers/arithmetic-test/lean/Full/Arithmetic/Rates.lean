import Arithmetic.Growth

/-! Passage from logarithmic limits to usable real inequalities. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {a b x : ℝ} {M K : ℕ → ℕ} {f A : ℕ → ℝ}

theorem growth_log (hm : Tendsto M atTop atTop) (hf : ∀ᶠ i in atTop, 0 < f i)
    (hl : Tendsto (fun i => Real.log (f i) / scale (M i)) atTop (𝓝 a)) :
    Growth M f a := by
  refine ⟨hf.mono fun _ h => h.le,?_⟩
  intro b h
  filter_upwards [hf,hl.eventually_lt_const h,hm.eventually_gt_atTop 0] with i hi hu h0
  rw [← Real.log_le_log_iff hi (sizeAt_pos _ _),sizeAt,Real.log_exp]
  exact ((div_lt_iff₀ (scale_pos h0)).mp hu).le

theorem above_log (hm : Tendsto M atTop atTop) (hf : ∀ᶠ i in atTop, 0 < f i)
    (hl : Tendsto (fun i => Real.log (f i) / scale (M i)) atTop (𝓝 a)) :
    Above M f a := by
  intro b h
  filter_upwards [hf,hl.eventually_const_lt h,hm.eventually_gt_atTop 0] with i hi hu h0
  rw [← Real.log_le_log_iff (sizeAt_pos _ _) hi,sizeAt,Real.log_exp]
  exact ((lt_div_iff₀ (scale_pos h0)).mp hu).le

theorem growth_vary (M : ℕ → ℕ) (h : Tendsto A atTop (𝓝 a)) :
    Growth M (fun i => sizeAt (M i) (A i)) a :=
  ⟨Eventually.of_forall fun _ => (sizeAt_pos _ _).le,fun _ hb =>
    (h.eventually_lt_const hb).mono fun _ hi => sizeAt_mono _ hi.le⟩

theorem above_vary (M : ℕ → ℕ) (h : Tendsto A atTop (𝓝 a)) :
    Above M (fun i => sizeAt (M i) (A i)) a :=
  fun _ hb => (h.eventually_const_lt hb).mono fun _ hi => sizeAt_mono _ hi.le

theorem growth_block (M : ℕ → ℕ) : Growth M (fun i => (block (M i):ℝ)) 1 := by
  simpa only [sizeAt_one] using growth_size M 1

theorem above_block (M : ℕ → ℕ) : Above M (fun i => (block (M i):ℝ)) 1 := by
  simpa only [sizeAt_one] using above_size M 1

theorem growth_margin (hm : Tendsto M atTop atTop) :
    Growth M (fun i => margin (M i) (eps (M i))) (-1) := by
  have he := eps_zero.comp hm
  have hh := (he.const_add (-1)).add he
  simp only [Function.comp_apply,add_zero] at hh
  refine ((growth_vary M hh).const_mul hm (by norm_num : (0:ℝ) ≤ 2)).of_le
    (Eventually.of_forall fun _ => (margin_pos _ _).le) ?_
  refine Eventually.of_forall fun i => ?_
  rw [sizeAt_eq]
  exact (margin_lt _ _).le

theorem Growth.reserve (hf : Growth M f a) (hm : Tendsto M atTop atTop) :
    Growth M (fun i => Arithmetic.reserve (M i) (f i)) a := by
  simp only [Arithmetic.reserve,mul_assoc]
  exact (hf.polynomial hm 25).const_mul hm (by norm_num)

theorem Regime.stride_growth (h : Regime M K x) (ha : 0 < a) (ha' : a < 1) :
    Growth M (fun i => (stride (M i) (K i) a:ℝ)) (x/a) :=
  growth_log h.blocks (Eventually.of_forall fun _ => by exact_mod_cast stride_pos _ _ _)
    (h.stride_limit tendsto_const_nhds ha ha')

end
end Arithmetic
