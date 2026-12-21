import Arithmetic.CapLimit
import Arithmetic.FreeDegree

/-! Uniform estimates (11) on the enlarged list, and the proper
suborder equality example at k = m. -/
namespace Arithmetic
open Filter Finset Polynomial
open scoped Topology
noncomputable section

variable {m k d : ℕ} {a : ℝ} {s : Finset ℕ}

theorem extra_degree (hm : Room m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    (d:ℝ) ≤ 960 * scale m / eps m := by
  have := hm.1
  obtain ⟨hp,he⟩ := (mem_extra (by omega : 2 ≤ m)).mp hd
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have h1 := (le_div_iff₀ hφ).mp he
  have h2 := mul_le_mul_of_nonneg_left (log_min_extra hm hk hd) (Nat.cast_nonneg (α := ℝ) k)
  have h3 := ell_log_bound (by omega) hk
  have h4 : (d:ℝ) ≤ 2*d.totient := by exact_mod_cast twice_totient hp
  have hε := eps_pos (by omega : 2 ≤ m)
  have hs := scale_pos (by omega : 0 < m)
  rw [le_div_iff₀ hε]
  apply le_of_mul_le_mul_right _ hs
  unfold width at h1
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4 (mul_pos hε hs).le,
    pow_le_pow_left₀ (by positivity) (scale_half m) 2]

theorem Regular.scale_large (hm : Regular m) : 960 < scale m := by
  linarith [hm.small,hm.log_one,width_le_scale hm.ge]

theorem extra_square (hm : Regular m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    (d:ℝ) < (scale m)^2 := by
  have he : 960 < width m := by linarith [hm.small,hm.log_one]
  refine (extra_degree hm.room hk hd).trans_lt ((div_lt_iff₀ (eps_pos hm.ge)).mpr ?_)
  unfold width at he
  linarith only [mul_lt_mul_of_pos_right he (scale_pos (show 0 < m by have := hm.ge; omega))]

theorem cap_scale (hm : 2 ≤ m) (hk : k ≤ cap m) : (k:ℝ) ≤ 8*(scale m)^2 := by
  have hk' : (k:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast hk.trans (cap_upper hm)
  linarith [pow_le_pow_left₀ (by positivity) (scale_half m) 2]

theorem mult_simple (hm : Regular m) (hk : k ≤ cap m) (hd : IsPrimePow d) :
    (mult m k d:ℝ) * scale m ≤ 4*k := by
  have he : score k d ≤ 2*k := by
    rw [score,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd.pos)]
    linarith [mul_le_mul_of_nonneg_left (log_base_le_totient hd) (Nat.cast_nonneg (α := ℝ) k)]
  linarith [mult_cost hm hk hd]

theorem strict_degree (hm : Regular m) (hk0 : 0 < k) (hk : k ≤ cap m) (hd : IsPrimePow d) :
    mult m k d < k := by
  have hl := hm.scale_large
  have hh : (mult m k d:ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ scale m)
    exact (mult_simple hm hk hd).trans_lt (by
      nlinarith [show (0:ℝ) < k by exact_mod_cast hk0])
  exact_mod_cast hh

theorem mult_linear (hm : Regular m) (hk : k ≤ cap m) (hd : IsPrimePow d) :
    (mult m k d:ℝ)+1 ≤ 33 * scale m := by
  have hl := hm.scale_large
  suffices (mult m k d:ℝ) ≤ 32 * scale m by linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < scale m)
  linarith only [mult_simple hm hk hd,cap_scale hm.ge hk]

theorem uniform_list :
    ∀ᶠ m : ℕ in atTop, ∀ k, 0 < k → k ≤ cap m → ∀ d, IsPrimePow d →
      (eps m * scale m / 4 ≤ score k d) →
      (d:ℝ) ≤ 960 * scale m / eps m ∧
      (mult m k d:ℝ) ≤ 2 * score k d / scale m ∧
      (d.totient:ℝ) * ((mult m k d:ℝ)+1) ≤ 6*k*Real.log d.minFac/(eps m*scale m) ∧
      mult m k d < k := by
  filter_upwards [regular_eventually] with m hm
  intro k hk0 hk d hp he
  have hd := (mem_extra hm.ge).mpr ⟨hp,he⟩
  have := hm.ge
  refine ⟨extra_degree hm.room hk hd,(le_div_iff₀ (scale_pos (by omega))).mpr
    (mult_cost hm hk hp),?_,strict_degree hm hk0 hk hp⟩
  apply (le_div_iff₀ (width_pos hm.ge)).mpr
  linarith only [mult_mass hm hk hd]

theorem equal_suborder (hm : 2 ≤ m) :
    4 ∈ retained m m (eps m) ∧ 2 ∈ retained m m (eps m) ∧
      mult m m 4 = 0 ∧ mult m m 2 = 0 := by
  have h : 0 < m := by omega
  have h2 : IsPrimePow 2 := by decide
  have h4 : IsPrimePow 4 := by decide
  have he : score m 2 = scale m := by
    rw [score,show Nat.minFac 2 = 2 by decide,show Nat.totient 2 = 1 by decide,scale_eq]
    norm_num
  have hf : score m 4 = scale m / 2 := by
    rw [score,show Nat.minFac 4 = 2 by decide,show Nat.totient 4 = 2 by decide,scale_eq]
    norm_num
  have hb : m ≤ 2*block m := by have : m < block m := Nat.lt_two_pow_self; omega
  have hg : scale m < Real.log (2*(block m:ℝ)) := by
    rw [log_upper_edge,scale_eq]; linarith [Real.log_two_gt_d9]
  have hs := scale_pos h
  have hu := mul_le_mul_of_nonneg_right (eps_le hm) hs.le
  rw [mem_retained h (eps_pos hm),mem_retained h (eps_pos hm)]
  refine ⟨⟨h4,by linarith⟩,⟨h2,by linarith⟩,?_,?_⟩
  · exact Nat.eq_zero_of_not_pos fun hx => by linarith [(mult_pos_iff h hb).mp hx]
  · exact Nat.eq_zero_of_not_pos fun hx => by linarith [(mult_pos_iff h hb).mp hx]

end
end Arithmetic
