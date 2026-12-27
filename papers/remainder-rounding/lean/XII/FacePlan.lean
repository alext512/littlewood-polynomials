import XII.Background

/-! The actual data satisfy every quantitative synthesis and correction condition. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q n k l r d t e Z D i j : ℕ} {S : Finset Node} {m : ℕ → ℕ}
  {z w : ℂ} {τ ε V : ℝ} {G H : ℤ[X]}

theorem Face.size (f : Face Q n k r m G H) (p : Prices Q n k r l (1/4))
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G) :
    ‖desired n t (rows (4*k) m) H‖ ≤ amplitude n := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro u
  by_cases hu : desired n t _ H u = 0
  · rw [hu,norm_zero]
    exact (Real.exp_pos _).le
  have hh := (desired_active f p h g u hu).2
  rwa [show (1:ℝ)/2-1/4=1/4 by norm_num,decay_amplitude] at hh

theorem Face.baseline (f : Face Q n k r m G H)
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (u : Box (rows (4*k) m)) :
    ‖values n _ H u - (read n (scaled P Z n k t τ) u + desired n t _ H u)‖ ≤
      error n (4*k) := by
  obtain ⟨d,hd,hz,hj⟩ := rows_mem.mp u.property
  by_cases hu : IsPrimitiveRoot u.val.1 t
  · have hh := hz.unique hu
    subst d
    rw [desired,if_pos hu,add_zero,values,read,f.value h g hu hj]
    change ‖_ - colSum _ _ _ _‖ ≤ _
    rw [sub_self,norm_zero]
    exact error_nonneg _ _
  rw [desired,if_neg hu,show ∀ x y : ℂ, x - (y+x) = -y by intros; ring,norm_neg]
  exact background_error h hd hz ((f.bounded h.toRange).degree _ u.property)
    (fun he => hu (he ▸ hz))

theorem Face.masked (f : Face Q n k r m G H) (p : Prices Q n k r l (1/4))
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (u v : Box (rows (4*k) m)) (hv : desired n t _ H v ≠ 0) :
    ‖(weighted n (rows (4*k) m) (weightJ P) - 1) u v‖ ≤ error n (4*k) := by
  obtain ⟨d,hd,hz,hi⟩ := rows_mem.mp u.property
  obtain ⟨⟨e,⟨he,hw,_⟩,ha⟩,_⟩ := desired_active f p h g v hv
  have hx := mask_error ha h.toBalanced hd he hz hw (hi.trans_le (f.sub d))
    ((f.bounded h.toRange).degree _ v.property)
  have heq : (u.val.1,u.val.2) = (v.val.1,v.val.2) ↔ u = v :=
    ⟨fun h => Subtype.ext h,fun h => by rw [h]⟩
  simp only [heq] at hx
  rw [Matrix.sub_apply,Matrix.one_apply]
  exact hx

theorem Face.plan (f : Face Q n k r m G H) (p : Prices Q n k r l (1/4))
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G) :
    Plan n (4*k) (rows (4*k) m) (values n _ H) (desired n t _ H)
      (weightJ P) (scaled P Z n k t τ) (amplitude n) τ :=
  ⟨f.bounded h.toRange,f.size p h g,fun i _ => boxes h i,
    f.baseline h g,f.masked p h g⟩

theorem Face.lift (f : Face Q n k r m G H) (p : Prices Q n k r l (1/4))
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (hs : Room n (4*k) (amplitude n) τ) :
    ∃ W : ℝ[X], W.natDegree < n ∧ (∀ i < n, |W.coeff i| ≤ 1-τ) ∧
      (layers (4*k) m).map toReal ∣ W - H.map toReal :=
  (f.plan p h g).lift f.grade hs

end
end XII.Frame
