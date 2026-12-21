import Sw.Tariff

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
set_option exponentiation.threshold 6000000

theorem large_repr (f : ℕ → ℕ) : largeAt f = 2^40 * ∏ i ∈ range 11, f (frame31.cut i) := by
  simp only [largeAt,prod_range_succ,prod_range_zero,one_mul,frame31,cut31]
  ac_rfl

theorem small_repr (f : ℕ → ℕ) : smallAt f = 2^28 * ∏ i ∈ range 7, f (frame3.cut i) := by
  simp only [smallAt,prod_range_succ,prod_range_zero,one_mul,frame3,cut3]
  ac_rfl

end
end Shortest.Frequency
