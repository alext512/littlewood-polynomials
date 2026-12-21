import Sw.Filters

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d n i : ℕ} {u v : Seq ℂ} {z : ℂ} {H : ℝ} {F : ℤ[X]}

theorem tones (hd : 0 < d) (hz : IsPrimitiveRoot z d) (v : Seq ℂ) (i : ℕ) :
    ∑ a ∈ range d, tone (z^a) d v i = d*v i := by
  simp only [tone,← inv_pow z]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range d, (if j%d=0 then (d:ℂ) else 0)*v (i+j) := by
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,Edge.full hz.inv]
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
      · simp
      · intro j hj ne
        rw [Nat.mod_eq_of_lt (mem_range.mp hj),if_neg ne,zero_mul]

theorem recover (hd : 0 < d) (h : act (phi d) v = 0)
    (pos : 0 ≤ H) (bound : ∀ z, IsPrimitiveRoot z d → ‖tone z d v i‖ ≤ d*H) :
    ‖v i‖ ≤ d*H := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  generalize Complex.exp _ = z at hz
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  calc
    _ = ‖(d:ℂ)*v i‖ := by simp
    _ ≤ ∑ a ∈ range d, ‖tone (z^a) d v i‖ := by
      rw [← tones hd hz]; exact norm_sum_le _ _
    _ ≤ ∑ _a ∈ range d, (d:ℝ)*H := by
      apply sum_le_sum
      intro a _
      by_cases good : IsPrimitiveRoot (z^a) d
      · exact bound _ good
      have g : (z^a)^d = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
      rw [tone_off hd h g (pow_ne_zero _ (hz.ne_zero hd.ne')) good (period h),
        Pi.zero_apply,norm_zero]
      positivity
    _ = _ := by simp

theorem isolation {s : Finset ℕ} {μ : ℕ → ℕ}
    (hd : 0 < d) (hs : ∀ e ∈ s, 0 < e ∧ e ≠ d)
    (kill : act (∏ e ∈ s, phi e^μ e) u = 0) (target : act (phi d) v = 0)
    (pos : 0 ≤ H) (b : Bound n (u+v) H)
    (len : i+d+(∑ e ∈ s, μ e*(d*e)) ≤ n) : ‖v i‖ ≤ d*H :=
  recover hd target pos fun _ hz => filter_product hd hs hz _ _ _ _ _ kill (period target) b len

end
end Shortest.Frequency
