import LocalXII.NetBasis

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

theorem price_at (lo : 0 ≤ x) (hi : x ≤ 1) (hk : 1 ≤ k) (j : ℕ) :
    ‖((x:ℂ)-node k) / (node j-node k)‖ ≤ ratio j k * slope j k := by
  have B : x ≤ (k:ℝ)^2 := hi.trans (one_le_pow₀ (by exact_mod_cast hk))
  have num : ‖(x:ℂ)-node k‖ ≤ (k:ℝ)^2 := by
    have e : (x:ℂ)-node k = ↑(x - (k:ℝ)^2) := by unfold node; push_cast; rfl
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr B)]
    exact sub_le_self _ lo
  have de : ‖node j - node k‖ = |(k:ℝ) - j| * ((k:ℝ) + j) := by
    have e : node j-node k = (↑((j:ℝ)^2-(k:ℝ)^2):ℂ) := by unfold node; push_cast; rfl
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity)]
    ring
  rw [norm_div,de,ratio,slope,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right num (by positivity)

theorem cut_nodes (mem : j ∈ Icc 1 (d-1)) :
    ((range d).erase j).erase 0 = (Icc 1 (d-1)).erase j := by
  have := mem_Icc.mp mem
  ext i
  simp only [mem_erase,mem_Icc,mem_range]
  omega

theorem node_bound (lo : 0 ≤ x) (hi : x ≤ 1) (mem : j ∈ Icc 1 (d-1)) :
    ‖eval (x:ℂ) (shape d j)‖ ≤ x / (j:ℝ)^2 * 2 := by
  have h := mem_Icc.mp mem
  have z : 0 ∈ (range d).erase j := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have e : ‖((x:ℂ)-node 0)/(node j-node 0)‖ = x / (j:ℝ)^2 := by
    simp [node,norm_div,norm_pow,Real.norm_eq_abs,abs_of_nonneg lo]
  rw [shape_eval,norm_prod,← mul_prod_erase _ _ z,e,cut_nodes mem]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (prod_le_prod (fun k _ => norm_nonneg _) (fun k hk =>
    price_at lo hi (mem_Icc.mp (mem_erase.mp hk).2).1 j)).trans (slope_price mem)

end Sampling

end
end LocalXII
