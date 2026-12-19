import LeastLength.Levels

namespace LeastLength
open Finset

/-! The infimum and exponential in (4), for the unrestricted sums. -/

noncomputable section

def feasible (k : ℕ) : Set ℝ := {x | 0 < x ∧ minus (k/x) ≤ x}
def mu (k : ℕ) := sInf (feasible k)
def lower (k : ℕ) := Real.exp (mu k)

variable {k n : ℕ} {x v : ℝ}

theorem finite_at (hk : 0 < k) (hx : Real.log 2 / 2 ≤ x) :
    (chart hk).low x = minus (k/x) ∧ (chart hk).high x = plus (k/x) := by
  rw [Graph.low, Graph.high, strict_full hk hx, closed_full hk hx]
  exact ⟨rfl,rfl⟩

theorem crossing_least (hk : 0 < k) (hx : 0 < x)
    (seg : minus (k/x) ≤ x ∧ x ≤ plus (k/x)) : IsLeast (feasible k) x := by
  refine ⟨⟨hx,seg.1⟩,?_⟩
  intro b hb
  by_contra! h
  have t := div_lt_div_of_pos_left (show 0 < (k : ℝ) by exact_mod_cast hk) hb.1 h
  exact (not_lt_of_ge (seg.2.trans ((before t).trans hb.2))) h

theorem identify (hk : 0 < k) : mu k = (chart hk).mu := by
  obtain ⟨l,u⟩ := finite_at hk (floor_bound hk).le
  apply IsLeast.csInf_eq
  apply crossing_least hk (chart hk).positive
  rw [← l, ← u]
  exact ⟨(chart hk).attained,(chart hk).ceiling⟩

theorem mu_pos (hk : 0 < k) : 0 < mu k := by
  rw [identify hk]
  exact (chart hk).positive

theorem completed (hk : 0 < k) :
    minus (k/mu k) ≤ mu k ∧ mu k ≤ plus (k/mu k) := by
  rw [identify hk]
  obtain ⟨l,u⟩ := finite_at hk (floor_bound hk).le
  rw [← l, ← u]
  exact ⟨(chart hk).attained,(chart hk).ceiling⟩

theorem characterize (hk : 0 < k) (hx : 0 < x) (eq : (k : ℝ) = v*x) :
    mu k = x ↔ minus v ≤ x ∧ x ≤ plus v := by
  have ev : (k : ℝ) / x = v := (div_eq_iff hx.ne').mpr eq
  rw [← ev]
  constructor
  · intro hm
    rw [← hm]
    exact completed hk
  · exact fun h => (crossing_least hk hx h).csInf_eq

theorem criterion (hk : 0 < k) (hx : 0 < x) :
    mu k ≤ x ↔ minus (k/x) ≤ x := by
  constructor
  · intro h
    have d := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) (mu_pos hk) h
    exact (ordered d).trans ((completed hk).1.trans h)
  · exact fun h => (crossing_least hk (mu_pos hk) (completed hk)).2
      (show x ∈ feasible k from ⟨hx,h⟩)

theorem log_floor (hn : 1 < n) : Real.log 2 / 2 ≤ Real.log n := by
  have a : (2 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have b := Real.log_le_log (by norm_num : (0 : ℝ) < 2) a
  linarith [log_two_pos]

theorem all_basket (hk : 0 < k) (hn : 1 < n) :
    basket k n = below (k / Real.log n) :=
  (basket_eq hk (zero_lt_one.trans hn)).trans (strict_full hk (log_floor hn))

theorem all_test (hk : 0 < k) (hn : 1 < n) {r : Row} :
    r ∈ basket k n ↔ Valid r ∧ n ^ ph r < r.1 ^ k := by
  rw [all_basket hk hn, mem_below]
  apply and_congr_right
  intro hv
  rw [first_iff k (zero_lt_one.trans hn) hv, strict_cross _ hv (log_two_pos.trans_le (log_floor hn))]

theorem full_cost (hk : 0 < k) (hn : 1 < n) :
    Real.log (forced k n) = minus (k / Real.log n) :=
  (log_forced hk (zero_lt_one.trans hn)).trans (finite_at hk (log_floor hn)).1

theorem lower_test (hk : 0 < k) (hn : 1 < n) :
    lower k ≤ n ↔ forced k n ≤ n := by
  have a : 0 < (n : ℝ) := by exact_mod_cast zero_lt_one.trans hn
  have b : 0 < (forced k n : ℝ) := by exact_mod_cast forced_pos k n
  rw [lower, ← Real.log_le_log_iff (Real.exp_pos _) a, Real.log_exp,
    criterion hk (log_two_pos.trans_le (log_floor hn)), ← full_cost hk hn,
    Real.log_le_log_iff b a]
  norm_cast

end

end LeastLength
