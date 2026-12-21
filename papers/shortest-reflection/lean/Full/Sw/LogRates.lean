import Sw.LogLengths

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

/-- Index zero gives the prime itself. -/
def price (k : ℝ) (i : ℕ) (p : ℝ) : ℝ := k*log p / (p^i*(p-1))

theorem log_three : 1 < log 3 := by
  have g := (integer (j:=1) (d:=3) (by decide) (by decide)).natural
    (l:=1) (u:=2) (by decide +kernel) (by decide +kernel)
  simpa using g.1

theorem down (k : ℝ) (i : ℕ) (hk : 0 < k) (p : 3 ≤ x) (q : x < y) :
    price k i y < price k i x := by
  have hx : 1 < x := by linarith
  have hy : 1 < y := hx.trans q
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have lx := log_three.trans_le (Real.log_le_log (by norm_num) p)
  have f := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
  rw [Real.log_div py.ne' px.ne'] at f
  have g : (log y-log x+1)*x ≤ y := (le_div_iff₀ px).mp (by linarith)
  have h : (log y-log x)*(x-1) < (y-x)*log x := by
    have l := Real.log_lt_log px q
    nlinarith only [l,g,mul_lt_mul_of_pos_left lx (sub_pos.mpr q)]
  have m : log y*(x-1) < log x*(y-1) := by linarith only [h]
  have z := (mul_lt_mul_of_pos_left m (pow_pos px i)).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ px.le q.le i)
      (mul_pos (Real.log_pos hx) (sub_pos.mpr hy)).le)
  unfold price
  rw [div_lt_div_iff₀ (mul_pos (pow_pos py i) (sub_pos.mpr hy))
    (mul_pos (pow_pos px i) (sub_pos.mpr hx))]
  linarith only [mul_lt_mul_of_pos_left z hk]

theorem later (k : ℝ) (hk : 0 < k) (p : 1 < x) (h : j < e) :
    price k e x < price k j x := by
  have px := zero_lt_one.trans p
  apply div_lt_div_of_pos_left (mul_pos hk (Real.log_pos p))
    (mul_pos (pow_pos px _) (sub_pos.mpr p))
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ p h) (sub_pos.mpr p)

theorem shift (i : ℕ) (p : 1 < x) (k : y < z) : price y i x < price z i x :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right k (Real.log_pos p))
    (mul_pos (pow_pos (zero_lt_one.trans p) i) (sub_pos.mpr p))

theorem compare (k : ℕ) (hp : 3 ≤ p) (h : p ≤ q) (e' : j ≤ e) :
    price k e q ≤ price k j p := by
  rcases k.eq_zero_or_pos with rfl|l
  · simp [price]
  have a : (3:ℝ) ≤ p := by exact_mod_cast hp
  have b : (p:ℝ) ≤ q := by exact_mod_cast h
  have f : price k e q ≤ price k j q := by
    rcases e'.eq_or_lt with rfl|m
    · exact le_rfl
    exact (later _ (by positivity) (by linarith) m).le
  apply f.trans
  rcases b.eq_or_lt with m|m
  · rw [m]
  exact (down _ _ (by positivity) a m).le

end LogTest

end
end Shortest.Frequency
