import Arithmetic.Exceptional

/-! The two unshortened periods L and Wₐ of §§4 and 15–16. The former
contains every compulsory odd power, with strict comparison. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

def compulsory (m k : ℕ) :=
  (full m k).filter fun d => ¬2 ∣ d ∧ Real.log (2*(block m:ℝ)) < score k d

def mandatory (m k : ℕ) := (compulsory m k).lcm id

def ordinary (m k : ℕ) (a : ℝ) := period m k (retained m k a)

variable {m k n d : ℕ} {a b x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ} {r : Bool}

theorem mem_compulsory (hm : 2 ≤ m) :
    d ∈ compulsory m k ↔ IsPrimePow d ∧ ¬2 ∣ d ∧ Real.log (2*(block m:ℝ)) < score k d := by
  rw [compulsory,mem_filter,mem_full hm]
  have hm' : 0 < m := by omega
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hd,hodd,hh⟩
    have hu : topRatio m < ratio m k d := (div_lt_div_iff_of_pos_right (scale_pos hm')).mpr hh
    exact ⟨⟨hd,((eps_le hm).trans (by norm_num : (1:ℝ)/16 ≤ 1)).trans
      ((topRatio_le hm').trans hu.le)⟩,hodd,hh⟩

theorem mandatory_pos (hm : 2 ≤ m) (k : ℕ) : 0 < mandatory m k :=
  lcm_pos fun _ hd => ((mem_compulsory hm).mp hd).1

theorem ordinary_pos (m k : ℕ) (a : ℝ) : 0 < ordinary m k a := period_pos _ _ _

theorem Outer.mandatory_dvd (ho : Outer m n k r) (hm : 2 ≤ m) (hn : InBlock m n) :
    mandatory m k ∣ n := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hd,hodd,hh⟩ := (mem_compulsory hm).mp hd
  exact Box.required_divisor (by omega) hn ho hd hodd hh

theorem ordinary_roster (hm : Room m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) : Roster m k (retained m k a) := by
  have := hm.1
  exact Roster.of_retained hm hk0 hk ha ha' (Subset.refl _) (retained_sub_extra (by omega) ha)

theorem mandatory_ordinary (hm : 2 ≤ m) (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    mandatory m k ∣ ordinary m k a := by
  have hm' : 0 < m := by omega
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hd,hodd,hh⟩ := (mem_compulsory hm).mp hd
  have hu : topRatio m < ratio m k d := (div_lt_div_iff_of_pos_right (scale_pos hm')).mpr hh
  have he := (ratio_retained hm' ha).mpr ⟨hd,ha'.trans ((topRatio_le hm').trans hu.le)⟩
  exact dvd_mul_of_dvd_left (oddPeriod_dvd he hodd) _

theorem compulsory_heavy (hm : Broad m) (hk : k ≤ cap m) :
    heavy m (compulsory m k) = forced m k := by
  have := hm.room.1
  have hm' : 0 < m := by omega
  ext d
  rw [mem_heavy,compulsory,mem_filter,forced,mem_over]
  constructor
  · rintro ⟨⟨hd,_,hs⟩,hl⟩
    exact ⟨hd,hl,(div_lt_div_iff_of_pos_right (scale_pos hm')).mpr hs⟩
  · rintro ⟨hd,hl,hr⟩
    exact ⟨⟨hd,(hm.lone hk (Subset.refl _) hd hl).odd,
      (div_lt_div_iff_of_pos_right (scale_pos hm')).mp hr⟩,hl⟩

theorem retained_heavy (hm : 2 ≤ m) (k : ℕ) (ha : eps m ≤ a) :
    heavy m (retained m k a) = above m k a := by
  ext d
  have he := ratio_retained (d := d) (k := k) (by omega : 0 < m) ((eps_pos hm).trans_le ha)
  rw [mem_heavy,mem_above]
  constructor
  · rintro ⟨hd,hl⟩
    exact ⟨sub_full hm ha hd,hl,(he.mp hd).2⟩
  · rintro ⟨hd,hl,hr⟩
    exact ⟨he.mpr ⟨powers_primePow hd,hr⟩,hl⟩

theorem Regime.mandatory_limit (h : Regime M K x) :
    Tendsto (fun i => Real.log (mandatory (M i) (K i))/scale (M i)) atTop (𝓝 x) := by
  apply h.lcm_limit (Eventually.of_forall fun _ => filter_subset _ _)
  apply h.forced_limit.congr'
  filter_upwards [h.large,h.orders] with i hm hk
  rw [← compulsory_heavy hm hk.2]
  rfl

theorem Regime.ordinary_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a))
    (ha0 : 0 < a) (ha' : a < 1) :
    Tendsto (fun i => Real.log (ordinary (M i) (K i) (A i))/scale (M i)) atTop
      (𝓝 (x/a)) := by
  have he := (eps_zero.comp h.blocks).eventually_lt ha ha0
  have h2 := h.blocks.eventually (eventually_ge_atTop 2)
  apply h.period_limit
  · filter_upwards [h.large,h.orders,he,h2,ha.eventually_lt_const ha'] with i hm hk he' hi hu
    exact ⟨ordinary_roster hm.room hk.1 hk.2 he'.le hu.le,sub_full hi he'.le⟩
  · apply (h.above_limit ha ha0).congr'
    filter_upwards [h2,he] with i hi he'
    rw [retained_heavy hi _ he'.le]

end
end Arithmetic
