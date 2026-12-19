import LeastLength.Graph
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LeastLength
open Finset

/-! Rows are indexed by the pair (p,a), with a positive. Repeating the
prime with different exponents therefore counts it once per power. -/

abbrev Row := ℕ × ℕ
def Valid (r : Row) := Nat.Prime r.1 ∧ 2 < r.1 ∧ 0 < r.2
instance : DecidablePred Valid := fun _ => by unfold Valid; infer_instance

def power (r : Row) := r.1 ^ r.2
def ph (r : Row) := Nat.totient (power r)
def cutoff (k : ℕ) := 16 * k ^ 2
def box (k : ℕ) : Finset Row :=
  ((range (cutoff k + 1)) ×ˢ (range (cutoff k + 1))).filter
    (fun r => Valid r ∧ power r ≤ cutoff k)

variable {r : Row} {k : ℕ}

namespace Valid

theorem base (h : Valid r) : 1 < r.1 := Nat.lt_trans (by decide) h.2.1
theorem pos (h : Valid r) : 0 < r.1 := Nat.lt_trans (by decide) h.base
theorem pos_real (h : Valid r) : 0 < (r.1 : ℝ) := by exact_mod_cast h.pos
theorem le_power (h : Valid r) : r.1 ≤ power r := Nat.le_self_pow h.2.2.ne' _
theorem ph_pos (h : Valid r) : 0 < ph r :=
  Nat.totient_pos.mpr (h.pos.trans_le h.le_power)
theorem real_ph (h : Valid r) : 0 < (ph r : ℝ) := by exact_mod_cast h.ph_pos

theorem ph_eq (h : Valid r) : ph r = r.1 ^ (r.2 - 1) * (r.1 - 1) :=
  Nat.totient_prime_pow h.1 h.2.2

theorem le_ph (h : Valid r) : r.1 - 1 ≤ ph r := by
  rw [h.ph_eq]
  exact Nat.le_mul_of_pos_left _ (pow_pos h.pos _)

theorem ph_bound (h : Valid r) : 2 * power r ≤ 3 * ph r := by
  have eq : power r = r.1 ^ (r.2 - 1) * r.1 := by
    rw [← pow_succ, Nat.sub_add_cancel h.2.2]
    rfl
  have hb : 2 * r.1 ≤ 3 * (r.1 - 1) := by have := h.2.1; omega
  rw [eq, h.ph_eq, mul_left_comm 2, mul_left_comm 3]
  exact Nat.mul_le_mul_left _ hb

theorem pow_ph (h : Valid r) : r.1 ≤ 2 ^ ph r := by
  have a : ph r < 2 ^ ph r := Nat.lt_pow_self (by decide)
  have := h.le_ph
  omega

end Valid

theorem mem_box : r ∈ box k ↔ Valid r ∧ power r ≤ cutoff k := by
  rw [box, mem_filter, and_iff_right_iff_imp]
  rintro ⟨h,b⟩
  apply mem_product.mpr
  exact ⟨mem_range.mpr (Nat.lt_succ.mpr (h.le_power.trans b)),
    mem_range.mpr (Nat.lt_succ.mpr ((Nat.lt_pow_self h.base).le.trans b))⟩

theorem anchor (hk : 0 < k) : ((3,1) : Row) ∈ box k := by
  have hh : 0 < k^2 := pow_pos hk _
  refine mem_box.mpr ⟨by decide,?_⟩
  change 3 ≤ 16 * k ^ 2
  omega

noncomputable section

def weight (r : Row) := Real.log (r.1 : ℝ)
def price (k : ℕ) (r : Row) := (k : ℝ) * weight r / ph r
def threshold (r : Row) := (ph r : ℝ) / weight r

theorem Valid.weight_pos (h : Valid r) : 0 < weight r :=
  Real.log_pos (by exact_mod_cast h.base)

theorem Valid.price_pos (h : Valid r) (hk : 0 < k) : 0 < price k r :=
  div_pos (mul_pos (by exact_mod_cast hk) h.weight_pos) h.real_ph

def chart {k : ℕ} (hk : 0 < k) : Graph Row where
  rows := box k
  jump := price k
  weight := weight
  active := ⟨_,anchor hk⟩
  jump_pos _ hi := (mem_box.mp hi).1.price_pos hk
  weight_pos _ hi := (mem_box.mp hi).1.weight_pos

theorem strict_cross (k : ℕ) (h : Valid r) {x : ℝ} (hx : 0 < x) :
    x < price k r ↔ threshold r < k / x := by
  rw [threshold, price, lt_div_iff₀ h.real_ph, div_lt_div_iff₀ h.weight_pos hx,
      mul_comm x]

theorem closed_cross (k : ℕ) (h : Valid r) {x : ℝ} (hx : 0 < x) :
    x ≤ price k r ↔ threshold r ≤ k / x := by
  rw [threshold, price, le_div_iff₀ h.real_ph, div_le_div_iff₀ h.weight_pos hx,
      mul_comm x]

end

end LeastLength
