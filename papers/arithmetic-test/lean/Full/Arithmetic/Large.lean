import Arithmetic.Intensity
import Arithmetic.Lone

/-! The cutoff for a large base is exactly M^(2/3). On the full
test list no higher power of such a prime can occur. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

def full (m k : ℕ) := retained m k (eps m)
def cutoff (m : ℕ) := (scale m)^((2:ℝ)/3)
def Large (m p : ℕ) := cutoff m < p
def smallEnd (m : ℕ) := ⌊cutoff m⌋₊+1

variable {m k d p : ℕ} {a : ℝ} {s : Finset ℕ}

theorem cutoff_atTop : Tendsto cutoff atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp scale_atTop

theorem mem_full (hm : 2 ≤ m) :
    d ∈ full m k ↔ IsPrimePow d ∧ eps m ≤ ratio m k d :=
  ratio_retained (by omega) (eps_pos hm)

theorem sub_full (hm : 2 ≤ m) (ha : eps m ≤ a) : retained m k a ⊆ full m k :=
  retained_anti (by omega) (eps_pos hm) ha

theorem full_sub (hm : 2 ≤ m) : full m k ⊆ extra m k :=
  retained_sub_extra hm le_rfl

theorem full_roster (hm : Room m) (hk0 : 0 < k) (hk : k ≤ cap m) :
    Roster m k (full m k) := by
  have hg := hm.1
  exact Roster.of_retained hm hk0 hk le_rfl ((eps_le (by omega)).trans (by norm_num))
    (Subset.refl _) (full_sub (by omega))

theorem not_large (hm : 0 < m) : ¬Large m p ↔ p < smallEnd m := by
  have h : 0 ≤ cutoff m := Real.rpow_nonneg (scale_pos hm).le _
  rw [Large,smallEnd,Nat.lt_succ_iff,not_lt, Nat.le_floor_iff h]

theorem full_degree (hm : Room m) (hk : k ≤ cap m) (hd : d ∈ full m k) :
    (d:ℝ) ≤ 240 * scale m / eps m := by
  have h := hm.1
  have hv := (mem_retained (by omega) (eps_pos (by omega : 2 ≤ m))).mp hd
  have hp := hv.1
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have h1 := (le_div_iff₀ hφ).mp hv.2
  have h2 := mul_le_mul_of_nonneg_left (log_min_extra hm hk (full_sub (by omega) hd))
    (Nat.cast_nonneg (α := ℝ) k)
  have h3 := ell_log_bound (by omega) hk
  have h4 : (d:ℝ) ≤ 2*d.totient := by exact_mod_cast twice_totient hp
  have he := eps_pos (by omega : 2 ≤ m)
  have hs := scale_pos (by omega : 0 < m)
  rw [le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ hs
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4 (mul_pos he hs).le,
    pow_le_pow_left₀ (by positivity) (scale_half m) 2]

theorem eps_inv_le (hm : 2 ≤ m) : (eps m)⁻¹ ≤ 64*(scale m)^((1:ℝ)/4) := by
  have hs := scale_pos (by omega : 0 < m)
  have he : (ell m:ℝ) ≤ 2*scale m :=
    (show (ell m:ℝ) ≤ m by exact_mod_cast Nat.log_le_self 2 m).trans (by linarith [scale_half m])
  have hh := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by norm_num) hs.le] at hh
  have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (1:ℝ)/4 ≤ 1)
  rw [Real.rpow_one] at ht
  rw [eps,one_div,inv_inv]
  linarith only [hh,height_upper hm,mul_le_mul_of_nonneg_right ht
    (Real.rpow_nonneg hs.le ((1:ℝ)/4))]

structure Broad (m : ℕ) : Prop where
  room : Room m
  cutoff_gt : 2 < cutoff m
  small : 15360 < (scale m)^((1:ℝ)/12)

theorem broad_eventually : ∀ᶠ m : ℕ in atTop, Broad m := by
  filter_upwards [room_eventually,cutoff_atTop.eventually_gt_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp scale_atTop).eventually_gt_atTop
      15360] with m hr hc hs
  exact ⟨hr,hc,hs⟩

theorem Broad.less_square (hm : Broad m) (hk : k ≤ cap m) (hd : d ∈ full m k) :
    (d:ℝ) < (cutoff m)^2 := by
  have h := hm.room.1
  have hs := scale_pos (by omega : 0 < m)
  refine (full_degree hm.room hk hd).trans_lt ?_
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (eps_inv_le (by omega : 2 ≤ m)) (by positivity :
    0 ≤ 240*scale m)).trans_lt ?_
  have he := mul_lt_mul_of_pos_right hm.small (Real.rpow_pos_of_pos hs ((1:ℝ)+1/4))
  rw [← Real.rpow_add hs,show (1:ℝ)/12+(1+1/4)=2/3*↑(2:ℕ) by norm_num,
    Real.rpow_mul_natCast hs.le,Real.rpow_add hs 1,Real.rpow_one] at he
  unfold cutoff
  linarith only [he]

theorem Broad.large_prime (hm : Broad m) (hk : k ≤ cap m) (hd : d ∈ full m k)
    (hl : Large m d.minFac) : d.Prime := by
  have hh := hm.less_square hk hd
  have he : (cutoff m)^2 ≤ (d.minFac:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith [hm.cutoff_gt]) (le_of_lt hl) _
  have hu : d < d.minFac^2 := by exact_mod_cast hh.trans_le he
  obtain ⟨p,i,hp,rfl⟩ := power_cases (powers_primePow hd)
  rw [minFac_pow_succ hp] at hu
  have hi := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hu
  simpa [show i=0 by omega] using hp

theorem Broad.lone (hm : Broad m) (hk : k ≤ cap m) (hs : s ⊆ full m k)
    (hp : p ∈ s) (hl : Large m p.minFac) : Lone p s := by
  have h := hm.large_prime hk (hs hp) hl
  rw [h.minFac_eq] at hl
  refine ⟨h,?_,hp,?_⟩
  · intro hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp hd
    unfold Large at hl
    rw [← he,Nat.cast_ofNat] at hl
    exact (lt_asymm hm.cutoff_gt hl)
  · intro d hd he
    have hh := hm.large_prime hk (hs hd) (by rwa [he])
    exact hh.minFac_eq.symm.trans he

end
end Arithmetic
