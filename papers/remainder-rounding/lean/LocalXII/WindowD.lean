import LocalXII.AllowanceD
import XII.Window

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

theorem digit_upper (hn : 0 < n) (large : 2 ≤ Real.log n) :
    (Spec.digits n:ℝ) ≤ 4 * Real.log n := by
  have p := natural_log_cost (by positivity : 0 < 2*n)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at p
  rw [Spec.digits,Nat.cast_add,Nat.cast_one]
  linarith [Real.log_two_lt_d9]

theorem fits (A : ℝ) (hn : 0 < n) (high : 2 ≤ Real.log n)
    (bound : 2*(k:ℝ) ≤ (Real.log n)^3)
    (pay : 4*(Real.log n)^(3*degree A+1) ≤ n) : paid A n k ≤ n := by
  have hl := Real.log_natCast_nonneg n
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) bound (degree A))
    (digit_upper hn high) (by positivity) (by positivity)
  have he : (2*(k:ℝ))^degree A * Spec.digits n ≤ n := by
    refine h.trans (le_trans ?_ pay)
    rw [pow_succ _ (3*degree A),pow_mul]
    exact le_of_eq (by ring)
  unfold paid
  exact_mod_cast he

theorem window {C : ℝ} (hc : 0 < C) (ha : Cheb A) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → InWindow C n k →
      Mild n k A ∧ paid A n k ≤ n ∧
        allowance A n k ≤ (2*(k:ℝ))^degree A * (4 * Real.log n) / n := by
  filter_upwards [uniform_window hc ha,eventually_gt_atTop 0,
    logN_top.eventually (eventually_ge_atTop 2),
    logN_top.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (C*(100+8*A)))),
    tendsto_natCast_atTop_atTop.eventually (log_power_small 4 (3*degree A+1))]
    with n hi hn big up hp k hk hw
  have b := window_ratio hc ha big up hw
  have l : (k:ℝ) ≤ (Real.log n)^2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) k,mul_nonneg ha.pos.le (Nat.cast_nonneg (α:=ℝ) k)]
  have l' : 2*(k:ℝ) ≤ (Real.log n)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg (Real.log n))]
  refine ⟨(hi _ hk hw).1,fits A hn big l' hp,?_⟩
  rw [allowance,paid,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (digit_upper hn big) (by positivity)) (by positivity)

end Inner

end
end LocalXII
