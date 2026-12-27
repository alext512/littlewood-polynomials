import LocalXII.NetSignal

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
variable {S : Finset ℂ} {P : ℂ → ℂ[X]} {z : ℂ} {H F : ℝ}
theorem Turn.samples (h : Turn S d m) (deg : ∀ z ∈ S, (P z).natDegree < d)
    (hd : 0 < d) (hm : 0 < m) (room : 32*(d+1)^6*m < n) (hi : i < n)
    (cap : ∀ j, j*m<n → ‖signal S P (j*m)‖ ≤ F) (nn : 0 ≤ F) (sz : S.card ≤ r) :
    ‖signal S P i‖ ≤ 2 * r * F := by
  have est : ∀ z ∈ S, ‖eval (i:ℂ) (P z)‖ ≤ 2*F := by
    intro w hw
    let T := S ×ˢ range n
    let f := fun t : ℂ × ℕ => ‖eval (t.2:ℂ) (P t.1)‖
    have hi' : (w,i) ∈ T := mem_product.mpr ⟨hw,mem_range.mpr hi⟩
    obtain ⟨⟨z,j⟩,hz,max⟩ := T.exists_max_image f ⟨(w,i),hi'⟩
    obtain ⟨hz,hj⟩ := mem_product.mp hz
    refine (max _ hi').trans ?_
    have e : f (z,j) ≤ F + f (z,j)/2 :=
      h.variation deg hd hm room (mem_range.mp hj) hz cap (norm_nonneg _)
        fun w hw t ht => max (w,t) (mem_product.mpr ⟨hw,mem_range.mpr ht⟩)
    linarith only [e]
  refine (h.budget est i).trans ?_
  calc
    _ ≤ r * (2 * F) := by gcongr
    _ = _ := by ring

end Sampling

end
end LocalXII
