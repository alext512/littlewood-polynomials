import Arithmetic.Higher

/-! Recover the sharp multiplicities. At an order above padding the
factorial inequality forces its penultimate index into the strict
factorial test. The uniform slack also puts the order on the extra list. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

variable {m k d r : ℕ} {a : ℝ} {f : ℕ → ℕ}

theorem log_base_le_totient (hp : IsPrimePow d) :
    Real.log d.minFac ≤ 2*d.totient :=
  (log_minFac_le hp.pos).trans ((Real.log_le_self (by positivity)).trans (by exact_mod_cast twice_totient hp))

theorem log_cost_pred (m : ℕ) (hr : 0 < r) :
    Real.log (cost m (r-1)) =
      ((r-1:ℕ):ℝ) * (scale m + Real.log 2) - Real.log r.factorial + Real.log r := by
  rw [log_cost]
  have hx : r.factorial = r * (r-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hr,Nat.factorial_succ]
    rw [Nat.sub_add_cancel hr]
  have := Nat.factorial_pos (r-1)
  rw [hx,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring

namespace Constraints

theorem pp_small (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) :
    width m * (f d:ℝ) ≤ 24*k := by
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  apply le_of_mul_le_mul_right _ hφ
  have hx := h.pp hd hp
  rw [heft] at hx
  linarith [mul_le_mul_of_nonneg_left (log_base_le_totient hp) (Nat.cast_nonneg (α := ℝ) k)]

theorem pp_order (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) : f d ≤ k := by
  have hw : 24 ≤ width m := by linarith [h.deep.small,h.deep.log_one]
  have ht := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (f d))
  exact_mod_cast (show (f d:ℝ) ≤ k by linarith [h.pp_small hd hp])

theorem pp_width (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) :
    (f d:ℝ) ≤ width m/16 := by
  apply le_of_mul_le_mul_left _ (width_pos h.deep.ge)
  linarith [h.pp_small hd hp,h.deep.order_le h.bound,Nat.cast_nonneg (α := ℝ) k]

theorem diagonal (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) :
    width m * (heft f d * (4+Real.log d)) ≤ 192*k*d.totient := by
  have hl := Real.log_natCast_nonneg d
  have hx := mul_le_mul_of_nonneg_right (h.pp hd hp) (show 0 ≤ 4+Real.log d by positivity)
  have he := mul_le_mul_of_nonneg_left (log_totient hp) (Nat.cast_nonneg (α := ℝ) k)
  linarith

theorem sharp (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d)
    (hu : basePad m k a d < f d) :
    ((f d-1:ℕ):ℝ) * scale m + 3*width m/8 - Real.log (f d).factorial ≤ score k d := by
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have h1 : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hw := width_pos h.deep.ge
  have hl : Real.log d.minFac ≤ width m/16 :=
    (log_minFac_le hp.pos).trans ((band_log hd).trans (by linarith [h.deep.small,h.deep.log_one]))
  have hL : Real.log d.minFac ≤ width m/16 * d.totient :=
    hl.trans (le_mul_of_one_le_right (by positivity) h1)
  have hr := h.price.raw hd hu
  rw [h.first_edge hd,h.first,Nat.cast_succ,ArithmeticFunction.vonMangoldt_apply,if_pos hp] at hr
  rw [score,le_div_iff₀ hφ]
  apply le_of_mul_le_mul_left _ hw
  have he := mul_le_mul_of_nonneg_left hr hw.le
  have hc := mul_le_mul_of_nonneg_right (h.deep.order_le h.bound) hφ.le
  have hx := mul_le_mul_of_nonneg_left hL hw.le
  have hk : 0 ≤ (k:ℝ)*d.totient := by positivity
  linarith [h.diagonal hd hp,h.pp_neighbors hd hp]

theorem cost_bound (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d)
    (hu : basePad m k a d < f d) :
    Real.log (cost m (f d-1)) + width m/4 ≤ score k d := by
  have hr := (Nat.zero_le _).trans_lt hu
  have he : Real.log (f d) ≤ width m/16 :=
    (band_log (show f d ∈ band m from mem_Icc.mpr ⟨hr,h.limit d hd⟩)).trans
      (by linarith [h.deep.small,h.deep.log_one])
  rw [log_cost_pred m hr]
  have hl : ((f d-1:ℕ):ℝ) * Real.log 2 ≤ width m/16 := by
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)) ?_
    exact le_trans (by exact_mod_cast Nat.sub_le (f d) 1) (h.pp_width hd hp)
  linarith [h.sharp hd hp hu]

end Constraints

end
end Arithmetic
