import Arithmetic.Eigen

/-! Compare deletion of a linear factor to an averaged high-stride
difference by factoring both operators *before* applying them. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m b d D n : ℕ} {u : ℕ → ℂ} {g : ℕ → ℤ} {p f : ℕ → ℕ} {z : ℂ} {E : ℝ}

theorem slope_eval (z : ℂ) (b : ℕ) : eval z (slope z b) = b * z^(b-1) := by
  have he := congrArg (fun P => eval z (derivative P)) (slope_mul z b)
  simp only [derivative_mul,derivative_X_sub_C,derivative_X,map_sub,derivative_X_pow,derivative_C,
    eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_zero,eval_pow,sub_self,zero_mul,
    add_zero,one_mul,sub_zero] at he
  exact he

theorem slope_norm (hz : ‖z‖ = 1) (b : ℕ) : ‖eval z (slope z b)‖ = b := by
  rw [slope_eval,norm_mul,Complex.norm_natCast,norm_pow,hz,one_pow,mul_one]

def testDiff (D d b : ℕ) (f : ℕ → ℕ) (z : ℂ) :=
  packet z d D D * (X^b - C (z^b))^(f d-1)

theorem testDiff_factor (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d)
    (hf : ∀ i ∈ Icc 1 D, f i ≤ D) (b : ℕ) :
    ∃ V, testDiff D d b f z = V * deleted D d f z ∧
      eval z (side D d f z) * eval z V = (eval z (slope z b))^(f d-1) := by
  obtain ⟨U,hu⟩ := side_dvd hd hz hf
  refine ⟨U * slope z b ^ (f d-1),?_,?_⟩
  · rw [testDiff,hu,← slope_mul,mul_pow,deleted]
    ring
  · rw [eval_mul,eval_pow,← mul_assoc,← eval_mul,← hu,packet_at (mem_Icc.mp hd).1 hz,one_mul]

theorem testDiff_cost (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d) (f : ℕ → ℕ) (b : ℕ) :
    Controlled (testDiff D d b f z) (D^4 + (f d-1)*b) (2^(f d-1)) := by
  obtain ⟨hd0,hdD⟩ := mem_Icc.mp hd
  have hw := (packet_control hd0 hdD hz D).mul ((controlled_diff
    (z := z^b) (by rw [norm_pow,primitive_norm hd0 hz,one_pow]) b).pow (f d-1))
  rwa [one_mul,show D * (D*(D*D)) = D^4 by ring] at hw

theorem Chain.testDiff_eq (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d)
    (hz : IsPrimitiveRoot z d) (b : ℕ) :
    (b:ℝ)^(f d-1) * ‖drive (deleted D d f z) (intSeq g) 0‖ =
      ‖eval z (side D d f z)‖ * ‖drive (testDiff D d b f z) (intSeq g) 0‖ := by
  obtain ⟨V,hV,he⟩ := testDiff_factor hd hz h.le b
  rw [hV,drive_mul,Arithmetic.eigen (h.eigen hd hu hz),norm_mul,← mul_assoc,
    ← norm_mul,he,norm_pow,slope_norm (primitive_norm (mem_Icc.mp hd).1 hz)]

theorem Chain.diff_bound (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d)
    (hz : IsPrimitiveRoot z d) (hb : D^4 + (f d-1)*b < n)
    (hr : Recurs n ((layers D p).map toC) (u-intSeq g))
    (hs : ∀ i < n, ‖u i‖ ≤ E) :
    (b:ℝ)^(f d-1) * ‖drive (deleted D d f z) (intSeq g) 0‖ ≤
      ‖eval z (side D d f z)‖ * (2^(f d-1) * E) := by
  rw [h.testDiff_eq hd hu hz]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hc := testDiff_cost hd hz f b
  obtain ⟨V,hV,_⟩ := testDiff_factor hd hz h.le b
  have hq := hr.vanishes _ (hc.degree.trans_lt hb)
    ((deleted_contains hd hz h.ge hu).trans (show deleted D d f z ∣ testDiff D d b f z by
      rw [hV]; exact dvd_mul_left _ _))
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at hq
  rw [← hq]
  exact hc.action _ _ _ (fun j hj => hs _ (by omega))

end
end Arithmetic
