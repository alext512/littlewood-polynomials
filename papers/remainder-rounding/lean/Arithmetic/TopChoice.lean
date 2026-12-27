import Arithmetic.Adjust

/-! Choosing a nonzero order-k target. There are two adjacent choices
within one step, and at most one can raise the order. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a : ℝ} {s : Finset ℕ} {P H : ℤ[X]}

theorem pad_exact (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) :
    ¬ (X-1)^(k+1) ∣ 4 * pad m k s := by
  have hx : (X-1 : ℤ[X]) ≠ 0 := by simpa using (monic_X_sub_C (1:ℤ)).ne_zero
  rw [pad_eq hm hk ha hs ht,pow_succ,mul_left_comm 4,
    mul_dvd_mul_iff_left (pow_ne_zero _ hx)]
  intro h
  have e := eval_eq_zero_of_dvd_of_eval_eq_zero h (x := 1) (by simp)
  have he := scalarProduct_pos m k s
  rw [eval_mul,eval_ofNat,product_eval _ _ (fun i hi => powers_primePow (ht hi))] at e
  exact (by positivity : 0 < (4:ℤ) * scalarProduct m k s).ne' e

theorem choose_adjacent (hp : ¬ (X-1)^(k+1) ∣ 4 * P) (H : ℤ[X]) (v : ℝ) :
    ∃ z : ℤ, |4 * (z:ℝ) - v| ≤ 4 ∧ ¬ (X-1)^(k+1) ∣ H + 4*P*C z := by
  let z := ⌊v/4⌋
  have hl : (z:ℝ) ≤ v/4 := Int.floor_le _
  have hu : v/4 < (z:ℝ)+1 := Int.lt_floor_add_one _
  by_cases h : (X-1)^(k+1) ∣ H + 4*P*C z
  · refine ⟨z+1,?_,?_⟩
    · push_cast
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro he
      apply hp
      convert dvd_sub he h using 1
      rw [_root_.map_add,_root_.map_one]
      ring
  · exact ⟨z,abs_le.mpr ⟨by linarith,by linarith⟩,h⟩

theorem Space.eight (h : Space m) (hn : InBlock m n) (hk : k ≤ cap m) :
    k * 8 ≤ n / 4 := by
  have hk' := hk.trans (cap_size h.ge)
  have he : 32 ≤ m := (by decide : 32 ≤ 64).trans h.room.1
  have h1 : 32 * k ≤ m^4 := by
    rw [show m^4 = m*m^3 by ring]
    exact Nat.mul_le_mul he hk'
  have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 4 ≤ 22)).trans
    (h.ample.trans hn.1)
  omega

theorem small_final (hm : Space m) (hn : InBlock m n) (ha : Allowed m a) :
    4 * ((↑(n / 4:ℕ) : ℝ))⁻¹ ≤ delta m a / 4 := by
  have he := hm.window hn
  have hd := delta_pos m a
  have hb : (block m:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by exact_mod_cast hm.window_large hn
  have hw : width m ≤ a * scale m :=
    mul_le_mul_of_nonneg_right ha.1 (scale_pos (by have := hm.ge; omega)).le
  have h128 : 128 ≤ (block m:ℝ) * delta m a := by
    rw [delta_exp]
    exact le_trans (by linarith [hm.toRegular.small,hm.toRegular.log_one])
      (Real.add_one_le_exp _)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hb hd.le]

theorem top_amplitude (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k)
    {v : ℝ} (hv : |v| ≤ 4) :
    ‖(v:ℂ) * (scalarProduct m k s:ℂ) / (8:ℂ)^k‖ * (2:ℝ)^k ≤ 4 := by
  have hu := scalarProduct_le hm hk hs
  have hE : Real.exp k ≤ (4:ℝ)^k := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,norm_pow,
    show ‖(8:ℂ)‖ = 8 by norm_num,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc _
      ≤ (4:ℝ)*4^k * 2^k := by have := hu.trans hE; gcongr
    _ = _ := by rw [mul_assoc,← mul_pow]; norm_num

end
end Arithmetic
