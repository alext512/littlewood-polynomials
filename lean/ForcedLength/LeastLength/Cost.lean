import LeastLength.Rows

namespace LeastLength
open Finset

/-! Exact comparisons on integers. Products contain one p per selected
row. The first comparison is strict and the second allows equality. -/

variable {k n B : ℕ} {r : Row}

def basket (k n : ℕ) := (box k).filter (fun r => n ^ ph r < r.1 ^ k)
def factors (s : Finset Row) := ∏ r ∈ s, r.1
def forced (k n : ℕ) := factors (basket k n)

theorem basket_valid (h : r ∈ basket k n) : Valid r :=
  (mem_box.mp (mem_filter.mp h).1).1

theorem factors_pos {s : Finset Row} (h : ∀ i ∈ s, Valid i) : 0 < factors s :=
  prod_pos fun i hi => (h i hi).pos

theorem forced_pos (k n : ℕ) : 0 < forced k n :=
  factors_pos (fun _ hi => basket_valid hi)

theorem log_factors {s : Finset Row} (h : ∀ i ∈ s, Valid i) :
    Real.log (factors s) = ∑ r ∈ s, weight r := by
  rw [factors, Nat.cast_prod, Real.log_prod _ _ (fun i hi => (h i hi).pos_real.ne')]
  rfl

theorem first_iff (k : ℕ) (hn : 0 < n) (hr : Valid r) :
    n ^ ph r < r.1 ^ k ↔ Real.log n < price k r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.log_lt_log_iff (pow_pos hn' (ph r)) (pow_pos hr.pos_real k)
  rw [Real.log_pow, Real.log_pow, mul_comm (ph r : ℝ), ← lt_div_iff₀ hr.real_ph] at h
  change _ ↔ Real.log n < (k : ℝ) * Real.log r.1 / ph r
  rw [h]
  norm_cast

theorem flip_iff (k : ℕ) (hn : 0 < n) (hr : Valid r) :
    r.1 ^ k < n ^ ph r ↔ price k r < Real.log n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.log_lt_log_iff (pow_pos hr.pos_real k) (pow_pos hn' (ph r))
  rw [Real.log_pow, Real.log_pow, mul_comm (ph r : ℝ), ← div_lt_iff₀ hr.real_ph] at h
  change _ ↔ (k : ℝ) * Real.log r.1 / ph r < Real.log n
  rw [h]
  norm_cast

theorem second_iff (hk : 0 < k) (hn : 0 < n) (hb : 0 < B) (hr : Valid r) :
    k ^ ph r * r.1 ^ k ≤ (B*n) ^ ph r ↔
      price k r ≤ Real.log n - Real.log k + Real.log B := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb' : 0 < (B : ℝ) := by exact_mod_cast hb
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_log_iff
    (mul_pos (pow_pos hk' (ph r)) (pow_pos hr.pos_real k)) (pow_pos (mul_pos hb' hn') (ph r))
  rw [Real.log_mul (pow_pos hk' _).ne' (pow_pos hr.pos_real _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul hb'.ne' hn'.ne'] at h
  norm_cast at h
  rw [price, weight, div_le_iff₀ hr.real_ph, ← h]
  constructor <;> intro H <;> linarith

theorem basket_eq (hk : 0 < k) (hn : 0 < n) :
    basket k n = (chart hk).strict (Real.log n) := by
  apply filter_congr
  intro i hi
  exact first_iff _ hn (mem_box.mp hi).1

theorem log_forced (hk : 0 < k) (hn : 0 < n) :
    Real.log (forced k n) = (chart hk).low (Real.log n) := by
  rw [forced, log_factors (fun _ hi => basket_valid hi), basket_eq hk hn]
  rfl

end LeastLength
