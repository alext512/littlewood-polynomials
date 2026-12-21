import Sw.BillDirect
import Mathlib.Tactic.IntervalCases

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

def allowance (i : ℕ) : ℕ := if i=5 then 299 else 1000000000

theorem small_table (h : i < 6) :
    allowance i * expense 3 i 168781723 (3^(7-i)) < small^(3^(7-i)) := by
  have t : 167*3^38601 ≤ 100*small := by
    rw [show 38601=8+38593 by decide,pow_add]
    exact small_size.1.le
  obtain ⟨a,b,c,d,e,f⟩ := six_cells
  interval_cases i
  · exact limit_row a (by decide) (by decide) t
  · exact limit_row b (by decide) (by decide) t
  · exact limit_row c (by decide) (by decide) t
  · exact limit_row d (by decide) (by decide) t
  · exact limit_row e (by decide) (by decide) t
  · exact limit_row f (by decide) (by decide) t

theorem high_table (a : budget31 (r+1) k) (h : i < 3)
    (len : 10000*frame31.Q*(2^k*scale31) ≤ 9986*n) :
    100000000 * expense 31 i r (31^(3-i)) < n^(31^(3-i)) := by
  have y : 2^k*31^1151151 ≤ 1*n := by
    have e : frame31.Q*(2^k*scale31) = 2^k*31^1151151 := by
      change 31^4*(2^k*31^1151147)=_
      rw [show 1151151=4+1151147 by decide,pow_add,mul_left_comm]
    rw [mul_assoc,e] at len
    omega
  rcases a with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · obtain ⟨b,c,d⟩ := low_cells
    interval_cases i
    · exact lower_row b (by decide) (by decide) y (by omega)
    · exact lower_row c (by decide) (by decide) y (by omega)
    · exact lower_row d (by decide) (by decide) y (by omega)
  obtain ⟨b,c,d⟩ := high_cells
  interval_cases i
  · exact lower_row b (by decide) (by decide) y (by omega)
  · exact lower_row c (by decide) (by decide) y (by omega)
  · exact lower_row d (by decide) (by decide) y (by omega)

end Price

end
end Shortest.Frequency
