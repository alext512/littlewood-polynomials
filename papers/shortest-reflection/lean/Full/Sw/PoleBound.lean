import Sw.PoleTransfer

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem sampled (hd : 0 < d) (prim : IsPrimitiveRoot z d)
    (hs : ∀ i ∈ s, 0 < i ∧ i ≠ d)
    (kill : act (phi d) (top d b (fieldP s μ) a) = 0)
    (hit : top d b (fieldP s μ) a ≠ 0)
    (whole : Integral (top d b (fieldP s μ) a))
    (bound : Bound n a H) (len : radius d s μ + b*(h*d) ≤ n) :
    ((h:ℝ)*d)^b * ‖beta d b (fieldP s μ) (top d b (fieldP s μ) a) z‖ ≤ 2^b * H := by
  obtain ⟨pay,pc⟩ := others hd hs μ
  let D := cost d s μ
  have pos : 0 < D := pc
  obtain ⟨v,hv,_,_,eq⟩ := expose hd pc pay kill hit whole
  have c := clear_entry hd prim hv kill (outside hd prim hs μ)
    (D:=D) (by simpa only [one_mul,one_pow,Nat.cast_one,map_one,act_one] using eq 1)
  have f := eq h
  have close := (bound.diff len).scale D
  have fit : 0 + d + (∑ e ∈ s, μ e*(d*e)) ≤ radius d s μ := by unfold radius; omega
  have p := period (op_phi (C ((h^b:ℕ):ℤ)) hv)
  have test := filter_product (μ:=μ) hd hs prim _ _ _ _ _ f p
    (by rw [sub_add_cancel]; exact close) fit
  change ‖entry d (act (C ((h^b:ℕ):ℤ)) v) z‖ ≤ ↑d*((D:ℝ)*(2^b*H)) at test
  rw [scalar hd prim (period hv),c] at test
  simp only [norm_mul,Complex.norm_natCast,norm_pow,Nat.cast_pow] at test
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d*D by positivity)
  rw [mul_pow]
  convert test using 1 <;> ring

end Poles

end
end Shortest.Frequency
