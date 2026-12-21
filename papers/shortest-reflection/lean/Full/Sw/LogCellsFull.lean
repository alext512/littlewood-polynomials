import Sw.LogMantissa

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

theorem power_box (p : 0 < d) (e j : ℕ) (l : 2^j ≤ d) (u : d ≤ 2*2^j) :
    Bound ((d*2^e:ℕ):ℝ) (low d j + e*baseTwo) (high d j + e*(baseTwo+32)) := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact Bound.mul (by positivity) (by positivity) (integer l u) (two.pow e)

theorem block (d a e j : ℕ) (h : d*2^e ≤ n) (w : n ≤ a*2^e)
    (dl : 2^j ≤ d) (du : d ≤ 2*2^j) (al : 2^j ≤ a) (au : a ≤ 2*2^j) :
    Bound n (low d j + e*baseTwo) (high a j + e*(baseTwo+32)) := by
  have pm := lt_of_lt_of_le (by positivity) dl
  have pa := lt_of_lt_of_le (by positivity) al
  have np := lt_of_lt_of_le (by positivity) h
  have l := Real.log_le_log (by positivity) (show ((d*2^e:ℕ):ℝ) ≤ n by exact_mod_cast h)
  have u := Real.log_le_log (by positivity) (show (n:ℝ) ≤ ((a*2^e:ℕ):ℝ) by exact_mod_cast w)
  exact ⟨(power_box pm e j dl du).1.trans (mul_le_mul_of_nonneg_left l scale_pos.le),
    (mul_le_mul_of_nonneg_left u scale_pos.le).trans (power_box pa e j al au).2⟩

theorem Bound.natural (v : Bound x a b) (h : l*scale < a) (u' : b < u*scale) :
    (l:ℝ) < log x ∧ log x < u := by
  constructor
  · apply lt_of_mul_lt_mul_left _ scale_pos.le
    exact (by rw [mul_comm]; exact_mod_cast h : (scale:ℝ)*l < a).trans_le v.1
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  exact v.2.trans_lt (by rw [mul_comm (scale:ℝ)]; exact_mod_cast u')

end LogTest

end
end Shortest.Frequency
