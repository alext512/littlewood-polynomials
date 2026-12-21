import Arithmetic.Periods

/-! The shorter list of §17 keeps every small base. Its period and the
cost of restoring omitted evaluations are bounded independently. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

def sizeAt (m : ℕ) (a : ℝ) : ℝ := Real.exp (a * scale m)

def short (m k : ℕ) (a : ℝ) :=
  (full m k).filter fun d => ¬ Large m d.minFac ∨ a ≤ ratio m k d

def stride (m k : ℕ) (a : ℝ) := period m k (short m k a)

variable {m k n d : ℕ} {a b x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ}

theorem sizeAt_pos (m : ℕ) (a : ℝ) : 0 < sizeAt m a := Real.exp_pos _

theorem sizeAt_eq (m : ℕ) (a : ℝ) : sizeAt m a = (block m:ℝ)^a := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast block_pos _),sizeAt,scale,mul_comm]

theorem cost_ratio (hm : 0 < m) (k p : ℕ) :
    sizeAt m (ratio m k p) = Real.exp (score k p) := by
  rw [sizeAt,ratio,div_mul_cancel₀ _ (scale_pos hm).ne']

theorem cost_le_sizeAt (hm : 0 < m) (h : ratio m k d ≤ a) :
    Real.exp (score k d) ≤ sizeAt m a :=
  Real.exp_le_exp.mpr ((div_le_iff₀ (scale_pos hm)).mp h)

theorem mem_short :
    d ∈ short m k a ↔ d ∈ full m k ∧ (¬Large m d.minFac ∨ a ≤ ratio m k d) := mem_filter

theorem short_sub (m k : ℕ) (a : ℝ) : short m k a ⊆ full m k := filter_subset _ _

theorem short_omits (hd : d ∈ full m k) (hn : d ∉ short m k a) :
    Large m d.minFac ∧ ratio m k d < a := by
  rw [mem_short] at hn
  exact ⟨of_not_not fun h => hn ⟨hd,.inl h⟩,lt_of_not_ge fun h => hn ⟨hd,.inr h⟩⟩

theorem short_affordable (hm : 0 < m) (k n : ℕ) (a : ℝ) :
    Affordable k n (full m k) (short m k a) (sizeAt m a) :=
  ⟨(sizeAt_pos _ _).le,fun _ hd hn _ => cost_le_sizeAt hm (short_omits hd hn).2.le⟩

theorem short_heavy (m k : ℕ) (a : ℝ) : heavy m (short m k a) = above m k a := by
  ext p
  rw [mem_heavy,mem_short,mem_above]
  tauto

theorem retained_short (hm : 2 ≤ m) (k : ℕ) (ha : eps m ≤ a) :
    retained m k a ⊆ short m k a := by
  intro d hd
  have hm' : 0 < m := by omega
  obtain ⟨hd,hs⟩ := (mem_retained hm' ((eps_pos hm).trans_le ha)).mp hd
  have he : a ≤ ratio m k d := (le_div_iff₀ (scale_pos hm')).mpr hs
  exact mem_short.mpr ⟨(mem_full hm).mpr ⟨hd,ha.trans he⟩,.inr he⟩

theorem short_roster (hm : Room m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) : Roster m k (short m k a) := by
  have := hm.1
  exact Roster.of_retained hm hk0 hk ha ha' (retained_short (by omega) _ ha)
    ((short_sub _ _ _).trans (full_sub (by omega)))

theorem short_cut (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) : Cut (full m k) (short m k a) (stride m k a) :=
  cut_period (fun _ hd => powers_primePow hd) (short_sub _ _ _)
    (fun _ hd hn => hm.lone hk (Subset.refl _) hd (short_omits hd hn).1)
    (short_roster hm.room hk0 hk ha ha')

theorem stride_pos (m k : ℕ) (a : ℝ) : 0 < stride m k a := period_pos _ _ _

theorem Regime.stride_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a))
    (ha0 : 0 < a) (ha' : a < 1) :
    Tendsto (fun i => Real.log (stride (M i) (K i) (A i))/scale (M i)) atTop (𝓝 (x/a)) := by
  apply h.period_limit
  · filter_upwards [h.large,h.orders,(eps_zero.comp h.blocks).eventually_lt ha ha0,
      ha.eventually_lt_const ha'] with i hm hk h0 h1
    exact ⟨short_roster hm.room hk.1 hk.2 h0.le h1.le,short_sub _ _ _⟩
  · simp only [short_heavy]
    exact h.above_limit ha ha0

end
end Arithmetic
