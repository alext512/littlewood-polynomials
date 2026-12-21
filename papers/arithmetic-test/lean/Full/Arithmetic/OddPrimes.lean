import Arithmetic.RealCutoff

/-! Initial odd-prime sums on real intervals. All higher powers and
the even base together cost at most 2 sqrt(x) log x for x ≥ 4. -/
namespace Arithmetic.PrimeWeight
open Filter Finset
open scoped Topology
noncomputable section

def throughReal (x : ℝ) := range (⌊x⌋₊+1)
def bases (x : ℝ) := (throughReal x).filter fun p => p.Prime ∧ ¬2 ∣ p
def small (x : ℝ) := (throughReal x).filter fun d => d.minFac < ⌊Real.sqrt x⌋₊+1

variable {x : ℝ} {d : ℕ}

theorem mem_through (hx : 0 ≤ x) : d ∈ throughReal x ↔ (d:ℝ) ≤ x := by
  rw [throughReal,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hx]

theorem through_limit : Tendsto (fun x => mass (throughReal x) / x) atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => ⌊x⌋₊+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_nat_floor_atTop
  have hs := (tendsto_nat_floor_div_atTop (R := ℝ)).add (tendsto_id.const_div_atTop (1:ℝ))
  rw [add_zero] at hs
  have h := (mass_limit.comp ht).mul hs
  rw [one_mul] at h
  apply h.congr
  intro x
  have hp : (0:ℝ) < ⌊x⌋₊ + 1 := by positivity
  simp only [Function.comp_apply,Nat.cast_succ,id_eq,← add_div,div_mul_div_cancel₀ hp.ne',
    throughReal]

theorem small_cost (hx : 4 ≤ x) : mass (small x) ≤ 2 * Real.sqrt x * Real.log x := by
  have hp : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have he : (2:ℝ) ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h := mass_small_le (n := ⌊x⌋₊) (by omega)
    (s := throughReal x) (fun d hd => Nat.le_of_lt_succ (mem_range.mp hd)) (⌊Real.sqrt x⌋₊+1)
  apply h.trans
  apply mul_le_mul _ _ (Real.log_natCast_nonneg _) (by positivity)
  · rw [Nat.cast_succ]
    linarith [Nat.floor_le (Real.sqrt_nonneg x)]
  · exact Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < ⌊x⌋₊) (Nat.floor_le (by linarith))

theorem higher_small (hd : IsPrimePow d) (he : ¬d.Prime) (hx : (d:ℝ) ≤ x) :
    d ∈ small x := by
  have h0 := (Nat.cast_nonneg (α := ℝ) d).trans hx
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  have hi : 2 ≤ i+1 := by
    by_contra! h
    exact he (by simpa [show i = 0 by omega] using hp)
  rw [small,mem_filter,mem_through h0,minFac_pow_succ hp]
  refine ⟨hx,Nat.lt_succ.mpr (Nat.le_floor ?_)⟩
  apply (Real.le_sqrt (by positivity) h0).mpr
  exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hp.pos hi) hx

theorem between (hx : 4 ≤ x) :
    mass (throughReal x) - 2*Real.sqrt x*Real.log x ≤ mass (bases x) := by
  rw [mass_split _ (⌊Real.sqrt x⌋₊+1)]
  apply sub_le_iff_le_add'.mpr
  refine add_le_add (small_cost hx) ?_
  rw [← mass_filter]
  apply mass_mono
  intro p hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_,?_⟩
  · by_contra h
    exact (not_lt_of_ge hb) (mem_filter.mp
      (higher_small hq h ((mem_through (by linarith)).mp hp))).2
  · intro h
    have hl := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h
    have he : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor ((Real.le_sqrt
      (by positivity) (by linarith)).mpr (by push_cast; linarith))
    omega

theorem saving :
    Tendsto (fun x : ℝ => (2 * Real.sqrt x * Real.log x) / x) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).const_mul 2
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← Real.sqrt_eq_rpow,← mul_div_assoc,div_eq_div_iff (Real.sqrt_pos.mpr hx).ne' hx.ne']
  linear_combination -2 * Real.log x * Real.sq_sqrt hx.le

theorem bases_limit : Tendsto (fun x => mass (bases x) / x) atTop (𝓝 1) := by
  have h := through_limit.sub saving
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h through_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (between hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right (mass_mono (filter_subset _ _)) hx

end
end Arithmetic.PrimeWeight
