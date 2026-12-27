import Arithmetic.Round

namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

/-- Enough sites for the real interpolation and the top-degree correction. -/
structure Space (m : ℕ) : Prop extends Regular m where
  ample : m^22 ≤ block m

theorem space_eventually : ∀ᶠ m : ℕ in atTop, Space m := by
  filter_upwards [regular_eventually,poly_le_block 22] with m h hs
  exact ⟨h,hs⟩

variable {m n k d : ℕ} {a : ℝ} {s : Finset ℕ}

theorem Space.sites (h : Space m) (hn : InBlock m n) : 64 ≤ n := by
  have he := h.room.1
  have h1 : m^1 ≤ m^22 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at h1
  exact he.trans (h1.trans (h.ample.trans hn.1))

theorem Space.window (h : Space m) (hn : InBlock m n) : 0 < n/4 :=
  by have := h.sites hn; omega

theorem Space.window_large (h : Space m) (hn : InBlock m n) : block m ≤ 8*(n/4) :=
  by have := h.sites hn; have := hn.1; omega

theorem Space.operator (h : Space m) (hn : InBlock m n) (hk : k ≤ cap m) :
    m^5 * ((k+1) * (m^5*m^5)) ≤ n/4 := by
  have he := h.room.1
  have hk' : k+1 ≤ m^4 :=
    Nat.succ_le_of_lt ((hk.trans (cap_size h.ge)).trans_lt
      (Nat.pow_lt_pow_right (by omega) (by decide)))
  have hb : 4 * (m^5 * ((k+1) * (m^5*m^5))) ≤ n := by
    calc _
        ≤ m^3 * (m^5 * (m^4 * (m^5*m^5))) := by
          have hg : 4 ≤ m^3 := by
            have := Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3)
            rw [pow_one] at this
            omega
          gcongr
      _ = m^22 := by ring
      _ ≤ n := h.ample.trans hn.1
  omega

theorem scalar_fits (h : Regular m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : s ⊆ extra m k) (hd : d ∈ extra m k) (hne : d ∉ retained m k a) :
    128 * (m:ℝ)^15 * scalar m k d s ≤ (block m:ℝ) * delta m a := by
  have hm := h.ge
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hlo : score k d < a * scale m := lt_of_not_ge fun he =>
    hne ((mem_retained (by omega) ((eps_pos hm).trans_le ha.1)).mpr ⟨powers_primePow hd,he⟩)
  rw [delta_exp]
  refine le_trans (mul_le_mul_of_nonneg_left (scalar_le h hk hs hd) (by positivity)) ?_
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 128),h.small,h.log_one]

theorem Space.step_cost (h : Space m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : s ⊆ extra m k) (hd : d ∈ extra m k) (hne : d ∉ retained m k a) :
    (d:ℝ) * (4 * scalar m k d s * d / ((n/4:ℕ):ℝ)) ≤ delta m a / (4 * (m:ℝ)^5) := by
  have he := h.ge
  have hb := h.window hn
  have hd' : (d:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast extra_le h.room.1 h.room.2.1 hk hd
  have hh : (block m:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by exact_mod_cast h.window_large hn
  have hδ := delta_pos m a
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc _
      ≤ (m:ℝ)^5 * (4 * scalar m k d s * (m:ℝ)^5) * (4 * (m:ℝ)^5) := by gcongr
    _ ≤ _ := by
      linarith [scalar_fits h.toRegular hk ha hs hd hne,mul_le_mul_of_nonneg_right hh hδ.le]

end
end Arithmetic
