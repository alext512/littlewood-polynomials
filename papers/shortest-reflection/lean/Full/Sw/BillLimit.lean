import Sw.BillCells

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


def expense (p i r t : ℕ) :=
  4*p^(i+1)*4^(t-1)*(t-1).factorial*p^ceiling p i r t

theorem limit_row (h : cell p i r t u e x y l)
    (hp : 0 < p) (_hy : 0 < y)
    (len : x*p^u ≤ y*n) : l*expense p i r t < n^t := by
  obtain ⟨eq,h⟩ := h
  have a : l*(4*p^(i+1)*4^(t-1)*(t-1).factorial)*y^t < x^t*p^e :=
    lt_of_le_of_lt (by gcongr; exact upper_spec t) h
  apply Nat.lt_of_mul_lt_mul_left (a:=y^t*p^e)
  calc
    _ = (l*(4*p^(i+1)*4^(t-1)*(t-1).factorial)*y^t)*(p^ceiling p i r t*p^e) := by
      unfold expense; ring
    _ < (x^t*p^e)*(p^ceiling p i r t*p^e) :=
      Nat.mul_lt_mul_of_pos_right a (by positivity)
    _ = (x*p^u)^t*p^e := by rw [←pow_add _ (ceiling ..),eq,Nat.mul_comm t u,mul_pow,pow_mul]; ring
    _ ≤ (y*n)^t*p^e := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem ceiling_mono (p i t : ℕ) (g : k ≤ r) :
    ceiling p i k t ≤ ceiling p i r t := by
  unfold ceiling up
  exact Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right g _) _)) _) _

theorem lower_row (h : cell p i r t u e x y l)
    (hp : 0 < p) (hy : 0 < y) (len : x*p^u ≤ y*n) (g : k ≤ r) :
    l*expense p i k t < n^t := by
  apply lt_of_le_of_lt _ (limit_row h hp hy len)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (ceiling_mono p i t g)))

end Price

end
end Shortest.Frequency
