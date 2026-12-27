import Arithmetic.Legendre

/-! A telescoping quadratic expression controls the entire interval.
It uses only the three-term recurrence. -/
namespace Arithmetic.Legendre
open Polynomial
noncomputable section

def energy (n : ℕ) (x : ℝ) :=
  (eval x (raw (n+1)) - (2*x-1) * eval x (raw n))^2 +
    (1-(2*x-1)^2) * eval x (raw n)^2

theorem contraction {a u v : ℝ} (ha : 0 ≤ a) (he : (a+1)*u = a*v) :
    u^2 ≤ v^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (a+1)^2 by positivity)
  rw [← mul_pow,he,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (by linarith) 2) (sq_nonneg _)

theorem energy_step (n : ℕ) (x : ℝ) : energy (n+1) x ≤ energy n x := by
  have he : ((n:ℝ)+1+1)*(eval x (raw (n+2)) - (2*x-1)*eval x (raw (n+1))) =
      ((n:ℝ)+1)*((2*x-1)*eval x (raw (n+1)) - eval x (raw n)) := by
    linarith only [recurrence_eval n x]
  have hc := contraction (by positivity) he
  unfold energy
  linarith only [hc]

theorem energy_bound (n : ℕ) (x : ℝ) : energy n x ≤ 1-(2*x-1)^2 := by
  induction n with
  | zero => simp [energy,raw,coord]
  | succ n ih => exact (energy_step n x).trans ih

theorem raw_one (n : ℕ) : eval 1 (raw n) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [raw]
  | one => norm_num [raw,coord]
  | more n hn hs =>
    have he := recurrence_eval n 1
    rw [hn,hs] at he
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    linarith

theorem raw_zero (n : ℕ) : eval 0 (raw n) = (-1:ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [raw]
  | one => norm_num [raw,coord]
  | more n hn hs =>
    have he := recurrence_eval n 0
    rw [hn,hs,pow_succ] at he
    rw [pow_succ,pow_succ]
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    linarith only [he]

theorem raw_bound (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (raw n)| ≤ 1 := by
  rcases hx.1.eq_or_lt with h|hl
  · rw [← h,raw_zero,abs_neg_one_pow]
  rcases hx.2.eq_or_lt with h|hr
  · rw [h,raw_one,abs_one]
  have hp : 0 < 1-(2*x-1)^2 := by nlinarith
  have he := energy_bound n x
  rw [energy] at he
  have hh : eval x (raw n)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,sq_nonneg (eval x (raw (n+1)) - (2*x-1) * eval x (raw n))]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem L_bound (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (L n)| ≤ Real.sqrt (2*(n:ℝ)+1) := by
  rw [L_eval,abs_mul,abs_of_pos (normFactor_pos n)]
  exact mul_le_of_le_one_right (normFactor_pos n).le (raw_bound n hx)

end
end Arithmetic.Legendre
