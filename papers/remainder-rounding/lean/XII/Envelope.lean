import XII.Bills

/-! Explicit self charge and the factorial cancellation in (11). -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k s j D : ℕ} {A : ℝ}

def overhead (j : ℕ) := (j:ℝ) * Real.log (6 * max (1:ℝ) j)

def budget (n k s : ℕ) :=
  total n k s - raised n k s * Real.log n + overhead (raised n k s) +
    ((raised n k s:ℝ)+2)*Real.log s

structure Mild (n k : ℕ) (A : ℝ) : Prop extends Range n k where
  cheb : Cheb A
  small : (100 + 8*A)*ratioK n k ≤ Real.log n
  loose : 8*A + 32*(level k)^2 + 8 + level k ≤ Real.log n

theorem price_pos (hn : 0 < n) (m : ℕ → ℕ) (D : ℕ) (hs : 0 < s) :
    0 < F167.priceAt m n D s := by
  have ht := F167.cross_pos m D s
  change 0 < (s:ℝ)^(m s+1) * (6 * max (1:ℝ) (m s) / n)^(m s) * F167.cross m D s
  positivity

theorem Range.log_price (h : Range n k) (D : ℕ) (hs : 0 < s) :
    Real.log (F167.priceAt (raised n k) n D s) ≤ budget n k s := by
  have hn := h.npos
  have hx := key_pos (raised n k) D s
  have hm := h.pay (m:=raised n k) (fun _ => le_rfl) D hs
  rw [F167.priceAt,← Nat.cast_prod,← key,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
  unfold budget overhead
  linarith

theorem overhead_zero : overhead 0 = 0 := by simp [overhead]

theorem overhead_one : overhead 1 ≤ 6 := by
  simpa only [overhead,Nat.cast_one,max_self,mul_one,one_mul] using
    (Real.log_le_self (by norm_num : (0:ℝ) ≤ 6))

theorem overhead_le (hj : 0 < j) : overhead j ≤ 8*(j:ℝ) + Real.log (j-1).factorial := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hf := Nat.factorial_pos j
  have hu := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp
    (j:ℝ) (by positivity) j)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hu
  have hh : j.factorial = j*(j-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hj,Nat.factorial_succ]
    rw [Nat.sub_add_cancel hj]
  have hp := Nat.factorial_pos (j-1)
  rw [hh,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hu
  rw [overhead,max_eq_right hj',Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_self (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num : (0:ℝ) ≤ 6)) (Nat.cast_nonneg j)]

theorem Mild.h_one (h : Mild n k A) : 1 ≤ Real.log n := by
  linarith [h.loose,h.cheb.ge,sq_nonneg (level k),level_pos h.pos]

theorem Mild.ratio_small (h : Mild n k A) : 4*ratioK n k ≤ Real.log n := by
  linarith [h.small,h.ratio_pos,mul_nonneg h.cheb.pos.le h.ratio_pos.le]

theorem Mild.one_bound (h : Mild n k A) :
    total n k 1 ≤ (8*A + 32*(level k)^2)*k := by
  have he : ratioK n k ≤ (k:ℝ) := div_le_self (Nat.cast_nonneg _) h.h_one
  unfold total
  linarith [h.identity_bound h.cheb,mul_le_mul_of_nonneg_right he (sq_nonneg (level k))]

theorem Mild.gain (h : Mild n k A) :
    Real.log (XII.gain n k) ≤ (8*A + 32*(level k)^2)*k :=
  h.log_gain.trans_le h.one_bound

theorem Mild.identity (h : Mild n k A) : budget n k 1 ≤ 0 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  have hl : Real.log ((k:ℝ)+1) ≤ level k := Real.log_le_log (by positivity) (by linarith)
  rw [budget,raised_one,overhead,Nat.cast_one,Real.log_one,mul_zero,add_zero,
    Nat.cast_add,Nat.cast_one,max_eq_right (by linarith),Real.log_mul (by norm_num) (by positivity)]
  have he : Real.log 6 + Real.log ((k:ℝ)+1) ≤ 6 + level k :=
    add_le_add (Real.log_le_self (by norm_num)) hl
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith [h.one_bound,h.loose,h.cheb.ge,sq_nonneg (level k),level_pos h.pos,
    mul_le_mul_of_nonneg_right h.loose (Nat.cast_nonneg (α:=ℝ) k)]

end
end XII
