import Arithmetic.ShortSums

/-! Log costs of the integer scalars and of the order-k adjustment.
All estimates here are uniform in k, including small k. -/
namespace Arithmetic
open Finset
noncomputable section

variable {m k d j p : ℕ} {s : Finset ℕ}

theorem log_cap (hm : Regular m) (hk : k ≤ cap m) (hk0 : 0 < k) :
    Real.log k ≤ 3 * Real.log m := by
  have he : (k:ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast hk.trans (cap_size hm.ge)
  have := Real.log_le_log (by positivity) he
  rwa [Real.log_pow,Nat.cast_ofNat] at this

theorem factorial_log (hj : j ≤ k) :
    Real.log j.factorial ≤ (j:ℝ) * Real.log k := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by have := Nat.factorial_pos j; positivity)
    (by exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj _))

theorem log_cost (m j : ℕ) :
    Real.log (cost m j) =
      (j:ℝ) * (scale m + Real.log 2) - Real.log j.factorial := by
  have h := Nat.factorial_pos j
  have := block_pos m
  rw [cost,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),add_comm,scale]

theorem mult_cost (hm : Regular m) (hk : k ≤ cap m) (_hd : IsPrimePow d) :
    (mult m k d:ℝ) * scale m ≤ 2 * score k d := by
  have hs : 0 ≤ score k d := div_nonneg
    (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (by positivity)
  by_cases h0 : mult m k d = 0
  · rw [h0,Nat.cast_zero,zero_mul]; positivity
  have h1 := Nat.pos_of_ne_zero h0
  have hb : k ≤ 2*block m := (hm.room.order_le hk).trans (by omega)
  have he := Real.log_lt_log (cost_pos _ _) (below_mult hb h1 le_rfl)
  rw [Real.log_exp,log_cost] at he
  have hk0 := h1.trans_le (mult_le m k d)
  have h2 := factorial_log (mult_le m k d)
  have h3 : Real.log k ≤ scale m / 2 + Real.log 2 := by
    linarith [log_cap hm hk hk0,hm.small,width_le_scale hm.ge,hm.log_one,Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (mult m k d))]

theorem mult_price (hm : Regular m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    ((mult m k d:ℝ)+1) * width m ≤ 6 * score k d := by
  obtain ⟨hp,he⟩ := (mem_extra hm.ge).mp hd
  have hh := mul_le_mul_of_nonneg_left (width_le_scale hm.ge)
    (Nat.cast_nonneg (α := ℝ) (mult m k d))
  linarith [mult_cost hm hk hp]

theorem mult_mass (hm : Regular m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    ((mult m k d:ℝ)+1) * width m * d.totient ≤ 6 * k * Real.log d.minFac := by
  have he := mul_le_mul_of_nonneg_right (mult_price hm hk hd)
    (Nat.cast_nonneg (α := ℝ) d.totient)
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (powers_primePow hd).pos
  rw [score,mul_assoc (6:ℝ),div_mul_cancel₀ _ hφ.ne',← mul_assoc] at he
  exact he

def price (m k d : ℕ) := ((mult m k d:ℝ)+1) * Real.log d.minFac

theorem price_nonneg (m k d : ℕ) : 0 ≤ price m k d :=
  mul_nonneg (by positivity) (Real.log_natCast_nonneg _)

theorem price_le (hm : Regular m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    width m * price m k d ≤ (12 * k * Real.log d.minFac ^ 2) * (d:ℝ)⁻¹ := by
  have hd0 := (powers_primePow hd).pos
  have hw := width_pos hm.ge
  have ht : (d:ℝ) ≤ 2 * d.totient := by exact_mod_cast twice_totient (powers_primePow hd)
  have hh := Real.log_natCast_nonneg d.minFac
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left ht (mul_nonneg hw.le (price_nonneg m k d))
  have hg := mul_le_mul_of_nonneg_right (mult_mass hm hk hd) hh
  unfold price at he ⊢
  linarith

theorem total_price (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    ∑ d ∈ s, price m k d ≤ (k:ℝ) := by
  apply le_of_mul_le_mul_left _ (width_pos hm.ge)
  calc _
      ≤ ∑ d ∈ s, 12 * k * (5 * Real.log m)^2 * (d:ℝ)⁻¹ := by
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        refine (price_le hm hk (hs hd)).trans ?_
        have h0 := Real.log_natCast_nonneg d.minFac
        have h1 := log_min_extra hm.room hk (hs hd)
        gcongr
    _ ≤ 12 * k * (5*Real.log m)^2 * (12 * Real.log m) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (harmonic_extra hm hk hs) (by positivity)
    _ ≤ _ := by
      have hh : 3600 * Real.log m ^ 3 ≤ width m := by
        have hp := Real.log_natCast_nonneg m
        linarith [hm.log (d := 3) (by decide), pow_nonneg hp 3]
      linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)]

theorem same_price (hm : Regular m) (hk : k ≤ cap m) (hp : p.Prime)
    (hs : s ⊆ extra m k) (hsp : ∀ d ∈ s, d.minFac = p) :
    ∑ d ∈ s, price m k d ≤ width m / 16 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he := single_base_inv (D := m^5) hp (fun i hi =>
    ⟨powers_primePow (hs hi),hsp i hi,extra_le hm.room.1 hm.room.2.1 hk (hs hi)⟩)
  apply le_of_mul_le_mul_left _ (width_pos hm.ge)
  calc _
      ≤ ∑ d ∈ s, 12 * k * Real.log p ^ 2 * (d:ℝ)⁻¹ := by
        rw [mul_sum]
        exact sum_le_sum fun d hd => by simpa only [hsp d hd] using price_le hm hk (hs hd)
    _ ≤ 12 * k * Real.log p ^ 2 * (2/p) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 96 * (k:ℝ) := by
        rw [← mul_div_assoc,div_le_iff₀ hp0]
        linarith [mul_le_mul_of_nonneg_left (log_sq_le hp.pos) (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ _ := by linarith [hm.order_le hk,Nat.cast_nonneg (α := ℝ) k]

end
end Arithmetic
