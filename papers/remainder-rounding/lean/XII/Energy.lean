import XII.Prices

/-! A polynomial bit bound on the explicit power-basis coordinates and energy term. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k r : ℕ} {A : ℝ}

theorem bit_lower (hr : 1 ≤ r) (hn : 0 < n) : 0 < F167.bits r n := by
  apply Nat.clog_pos (by decide)
  have := Nat.le_mul_of_pos_right (1000*n*r) (F167.cap_pos hr n)
  have := Nat.le_mul_of_pos_right (1000*n) hr
  omega

theorem energy_lower (hr : 1 ≤ r) (hn : 0 < n) : 1 ≤ F167.energy r n := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : (1:ℝ) ≤ F167.bits r n := by exact_mod_cast bit_lower hr hn
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hr') hb

theorem cap_log_bound (hr : 1 ≤ r) (hrn : r ≤ n) (hh : 1 ≤ Real.log n) :
    Real.log (F167.capC r n) ≤ 4*r*Real.log n := by
  have hn := hr.trans hrn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrn' : (r:ℝ) ≤ n := by exact_mod_cast hrn
  have hp : (0:ℝ) < r := by linarith
  have hn' : (0:ℝ) < n := by linarith
  have hl := Real.log_le_log hp hrn'
  have hu : Real.log ((n:ℝ)+r) ≤ 2*Real.log n := by
    have hu := Real.log_le_log (by positivity : 0 < (n:ℝ)+r) (by linarith : (n:ℝ)+r ≤ 2*n)
    rw [Real.log_mul (by norm_num) hn'.ne'] at hu
    linarith [Real.log_two_lt_d9]
  rw [F167.capC,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,
    Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_left (show Real.log 2 ≤ Real.log n by linarith [Real.log_two_lt_d9]) hp.le,
    mul_le_mul_of_nonneg_right hr' (Real.log_natCast_nonneg n)]

theorem bit_upper (hr : 1 ≤ r) (hrn : r ≤ n) (hh : 1 ≤ Real.log n) :
    (F167.bits r n:ℝ) ≤ 2048*r*Real.log n := by
  have hn := hr.trans hrn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht := F167.cap_pos hr n
  let x := 1000*n*r*F167.capC r n
  have hx : 0 < x := by unfold x; positivity
  have he : Real.log x ≤ 1006 * r * Real.log n := by
    unfold x
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have hu := Real.log_le_log (by exact_mod_cast hr : (0:ℝ) < r) (by exact_mod_cast hrn : (r:ℝ) ≤ n)
    linarith [cap_log_bound hr hrn hh,Real.log_le_self (by norm_num : (0:ℝ) ≤ 1000),
      mul_le_mul_of_nonneg_right hr' (Real.log_natCast_nonneg n)]
  have hL : Real.logb 2 x ≤ 2012 * r * Real.log n := by
    have hh' : 0 ≤ (r:ℝ)*Real.log n := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    rw [Real.logb,div_le_iff₀ (by linarith [Real.log_two_gt_d9])]
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) hh']
  rw [F167.bits_log hr hn]
  have hu := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hx : (1:ℝ) ≤ x))
  change (⌈Real.logb 2 (x:ℝ)⌉₊:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_right hr' (Real.log_natCast_nonneg n)]

theorem Range.rank_four (h : Range n k) : F167.rankB (raised n k) ≤ (2*k)^4 := by
  have hv := Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 4)
  rw [mul_pow]
  exact h.rank_le.trans (Nat.mul_le_mul_left _ hv)

theorem Mild.E_bound (h : Mild n k A) :
    F167.energy (F167.rankB (raised n k)) n ≤ (2*(k:ℝ))^26 * Real.log n := by
  let r := F167.rankB (raised n k)
  have hu := bit_upper h.rank_pos (h.rank_four.trans h.long) h.h_one
  have h2 : (2:ℝ) ≤ 2*k := by exact_mod_cast (show 2 ≤ 2*k by have := h.pos; omega)
  have hr : (r:ℝ) ≤ (2*(k:ℝ))^4 := by exact_mod_cast h.rank_four
  have hh : (204800:ℝ) ≤ (2*(k:ℝ))^18 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 18)
  rw [F167.energy]
  calc _
      ≤ 100*(r:ℝ)*(2048*r*Real.log n) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 204800*r^2*Real.log n := by ring
    _ ≤ (2*(k:ℝ))^18*((2*(k:ℝ))^4)^2 * Real.log n := by
      have := h.log_pos
      gcongr
    _ = _ := by ring

end
end XII
