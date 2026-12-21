import Sw.PoleSample

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem paper_21 (r : Neighbor.Grid (2^62) k 1 n 30400 a μ)
    (hd : d ∈ orders (2^62)) (prim : IsPrimitiveRoot z d) (live : base k 1 d < μ d) :
    ‖leading d (μ d-1) ((orders (2^62)).erase d) μ a z‖ ≤
      Real.exp (-21000)*(6*((max 1 (μ d-1):ℕ):ℝ)/n)^(μ d-1) :=
  (upper r hd prim live).trans (mul_le_mul_of_nonneg_right sup_margin.le (by positivity))

theorem discount : ((2:ℝ)^2851000)⁻¹ < Real.exp (-1976000) := by
  rw [←Real.exp_log (by positivity : 0 < ((2:ℝ)^2851000)⁻¹),Real.exp_lt_exp,
      Real.log_inv,Real.log_pow,neg_lt_neg_iff]
  push_cast
  linarith only [LogTest.precise_two.1]

theorem paper_75 (r : Neighbor.Grid (2^88) k q n 2851000 a μ)
    (hd : d ∈ orders (2^88)) (prim : IsPrimitiveRoot z d) (live : base k q d < μ d) :
    ‖leading d (μ d-1) ((orders (2^88)).erase d) μ a z‖ ≤
      Real.exp (-1976000)*(6*((max 1 (μ d-1):ℕ):ℝ)/n)^(μ d-1) :=
  (upper r hd prim live).trans (mul_le_mul_of_nonneg_right discount.le (by positivity))

end Poles

end
end Shortest.Frequency
