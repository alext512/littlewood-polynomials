import Symmetry.Period
import Symmetry.Local

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The length of the initial interval and the size of its entries
bound the degree on each residue class by integrality. -/

variable {a b k n r : ℕ} {u : Seq ℝ} {M : ℝ}

def Integral (u : Seq ℝ) : Prop := ∃ z, u = liftZ z

theorem Integral.op (h : Integral u) (P : ℤ[X]) : Integral (act P u) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨act P z,act_cast P z⟩

theorem Integral.entry (h : Integral u) (j : ℕ) : ∃ z : ℤ, u j = (z:ℝ) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z j,rfl⟩

theorem step_drop (h : act (delta b ^ (k+1)) u = 0)
    (pb : 0 < b) (ha : 0 < a) (int : Integral u)
    (fit : b+a*b*k ≤ n) (pos : 0 ≤ M) (small : ∀ j < n, |u j| ≤ M)
    (gap : 2^k * M < (a:ℝ)^k) :
    act (delta b ^ k) u = 0 := by
  have t := top_repeats h
  funext j
  rw [t.remainder]
  have est : |act (delta (a*b) ^ k) u (j%b)| ≤ 2^k * M := by
    refine ((Budget.diff (a*b)).pow k).at_index pos ?_
    intro z hz
    have := hz.trans (dp_le _ _)
    have := Nat.mod_lt j pb
    exact small _ (by omega)
  rw [long_difference t,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)^k)] at est
  refine int_vanish ((int.op _).entry _) ?_
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact est.trans_lt gap)
    (by positivity : 0 ≤ (a:ℝ)^k)

theorem power_gap (a2 : 2 ≤ a) (gap : 2^r * M < (a:ℝ)^r) (rk : r ≤ k) :
    2^k * M < (a:ℝ)^k := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le rk
  rw [pow_add,pow_add,mul_right_comm]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right gap (by positivity : (0:ℝ) < 2^e))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast a2) e)
      (by positivity))

theorem degree_cut (h : act (delta b ^ k) u = 0)
    (pb : 0 < b) (a2 : 2 ≤ a) (int : Integral u)
    (fit : b+a*b*k ≤ n) (pos : 0 ≤ M) (small : ∀ j < n, |u j| ≤ M)
    (gap : 2^r * M < (a:ℝ)^r) :
    act (delta b ^ r) u = 0 := by
  induction k with
  | zero => exact act_kill (pow_dvd_pow _ (Nat.zero_le r)) h
  | succ k ih =>
    rcases le_total (k+1) r with kr | rk
    · exact act_kill (pow_dvd_pow _ kr) h
    · by_cases s : r ≤ k
      · rw [Nat.mul_succ] at fit
        have f : b+a*b*k ≤ n := by omega
        exact ih (step_drop h pb (by omega : 0 < a) int f pos small (power_gap a2 gap s)) f
      · rwa [show r = k+1 by omega]

end

end Symmetry
