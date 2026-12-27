import Arithmetic.Delete

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {D s t n j : ℕ} {g b : ℕ → ℕ} {z w : ℂ}

/-- The short product in (8) after modulation at z. Zero powers can be retained. -/
def boxes (s D : ℕ) (g : ℕ → ℕ) (z : ℂ) :=
  ∏ t ∈ Icc 1 D, window z (s*t) ^ g t

theorem boxes_value (pos : 0 < s) (hz : IsPrimitiveRoot z s) (D : ℕ) (g : ℕ → ℕ) :
    eval z (boxes s D g z) = 1 := by
  rw [boxes,eval_prod]
  exact prod_eq_one fun t ht => by
    rw [eval_pow,window_at (hz.ne_zero pos.ne') (Nat.mul_pos pos (mem_Icc.mp ht).1),one_pow]

theorem boxes_divide (hs : s ∈ Icc 1 D) (hz : IsPrimitiveRoot z s)
    (le : ∀ i ∈ Icc 1 D, b i ≤ g i) : side D s b z ∣ boxes s D g z := by
  have pos := (mem_Icc.mp hs).1
  rw [boxes,← mul_prod_erase _ _ hs,side]
  refine mul_dvd_mul ((pow_dvd_pow_of_dvd (exceptRoot_dvd pos hz) _).trans
    (pow_dvd_pow _ (le s hs))) ?_
  apply prod_dvd_prod_of_dvd
  intro t ht
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  have hw := window_cyclo pos hz (mem_Icc.mp ht).1 (Ne.symm hne)
  exact (pow_dvd_pow_of_dvd hw _).trans (pow_dvd_pow _ (le t ht))

theorem boxes_zero (hs : 0 < s) (hz : IsPrimitiveRoot z s) (ht : t ∈ Icc 1 D)
    (hw : IsPrimitiveRoot w t) (hne : w ≠ z) (g : ℕ → ℕ) :
    (X-C w)^g t ∣ boxes s D g z := by
  have hd : (X-C w) ∣ window z (s*t) :=
    dvd_iff_isRoot.mpr (window_orthogonal hs hz hw hne)
  exact (pow_dvd_pow_of_dvd hd _).trans
    (dvd_prod_of_mem (fun i => window z (s*i)^g i) ht)

theorem product_control (S : Finset ℕ) (F : ℕ → ℂ[X]) (a : ℕ → ℕ)
    (h : ∀ i ∈ S, Controlled (F i) (a i) 1) :
    Controlled (∏ i ∈ S, F i) (∑ i ∈ S, a i) 1 := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact .one
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    simpa only [one_mul] using (h i (mem_insert_self _ _)).mul
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem boxes_control (hs : s ∈ Icc 1 D) (hz : IsPrimitiveRoot z s)
    (count : ∑ i ∈ Icc 1 D, g i ≤ D) : Controlled (boxes s D g z) (D^3) 1 := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hs
  have ok (t) (ht : t ∈ Icc 1 D) :
      Controlled (window z (s*t) ^ g t) (g t * D^2) 1 := by
    have wt := window_control (primitive_norm pos hz) (Nat.mul_pos pos (mem_Icc.mp ht).1)
    have h := wt.mono (by rw [sq]; exact Nat.mul_le_mul le (mem_Icc.mp ht).2 : s*t ≤ D^2) le_rfl
    simpa only [one_pow] using h.pow (g t)
  have h := product_control _ _ _ ok
  rw [← sum_mul] at h
  exact h.mono (by rw [show D^3 = D*D^2 by ring]; exact Nat.mul_le_mul_right _ count) le_rfl

/-- Dualize the action on a finite row to obtain the sum of absolute
coefficients of the real projection, with no length factor. -/
theorem projection_mass {P : ℂ[X]} {a : ℝ} (ctrl : Controlled P j a)
    (small : j < n) :
    ∑ i ∈ range n, |(project P).coeff i| ≤ a := by
  let f (i : ℕ) : ℂ := if (P.coeff i).re < 0 then -1 else 1
  have unit (i : ℕ) : ‖f i‖ ≤ 1 := by unfold f; split <;> simp
  have h := ctrl.action f 0 1 (fun i _ => unit _)
  rw [mul_one,drive_range _ _ _ (ctrl.degree.trans_lt small)] at h
  apply le_trans _ ((Complex.re_le_norm _).trans h)
  rw [Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [project_coeff,zero_add]
  unfold f
  split
  next neg => rw [mul_neg_one,Complex.neg_re,abs_of_neg neg]
  next nn => rw [mul_one,abs_of_nonneg (not_lt.mp nn)]

end
end LocalXII
