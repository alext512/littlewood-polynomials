import Arithmetic.Interpolate

/-! Rounding relative to the current real means by monic reduction over
the reals. The factor four allows subsequent symmetrization over ℤ. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {P Q : ℤ[X]} {A B : ℝ[X]} {c d n : ℕ} {z : ℂ}

theorem ScalarIn.real_coprime (h : ScalarIn P Q c) (hc : 0 < c) :
    IsCoprime (P.map toReal) (Q.map toReal) := by
  obtain ⟨U,V,h⟩ := h
  have he := congrArg (Polynomial.map toReal) h
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_natCast] at he
  refine ⟨C (c:ℝ)⁻¹ * U.map toReal,C (c:ℝ)⁻¹ * V.map toReal,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,he,← C_eq_natCast,← map_mul,
    inv_mul_cancel₀ (by positivity),map_one]

theorem real_coeff_bound {r : ℝ} (h : ∀ i, |A.coeff i| ≤ r) : CoeffBound (A.map rC) r := by
  intro i
  rw [coeff_map]
  simpa [rC] using h i

theorem floor_poly (h : A.natDegree < n) :
    ∃ J : ℤ[X], J.natDegree < n ∧
      ∀ i, |(J.map toReal - A).coeff i| ≤ 1 := by
  let f := fun i => ⌊A.coeff i⌋
  have hj : (wordPoly ℤ n f).natDegree < n := (word_degree n f).trans_lt (by omega)
  refine ⟨wordPoly ℤ n f,hj,?_⟩
  intro i
  rw [coeff_sub,coeff_map]
  by_cases hi : i < n
  · rw [word_coeff _ hi]
    change |(⌊A.coeff i⌋:ℝ) - A.coeff i| ≤ 1
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (A.coeff i)],
      by linarith [Int.floor_le (A.coeff i)]⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hj.trans_le (not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (h.trans_le (not_lt.mp hi)),map_zero,sub_zero,abs_zero]
    norm_num

theorem primitive_eval (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    eval z (cyclotomic d ℂ) = 0 := by
  letI : NeZero (d:ℂ) := ⟨by exact_mod_cast hd.ne'⟩
  exact isRoot_cyclotomic_iff.mpr hz

theorem eval_rem {R : Type} [CommRing R] (f : R →+* ℂ) (A : R[X])
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    eval z ((A %ₘ cyclotomic d R).map f) = eval z (A.map f) := by
  rw [modByMonic_eq_sub_mul_div _ (cyclotomic.monic d R),Polynomial.map_sub,
    Polynomial.map_mul,map_cyclotomic,eval_sub,eval_mul,primitive_eval hd hz,zero_mul,sub_zero]

theorem ScalarIn.value (h : ScalarIn (cyclotomic d ℤ) P c) :
    ∃ U : ℤ[X], ∀ z, IsPrimitiveRoot z d → 0 < d →
      eval z (P.map toC) * eval z (U.map toC) = (c:ℂ) := by
  obtain ⟨U,hU⟩ := scalar_iff.mp h
  refine ⟨U,fun z hz hd => ?_⟩
  have hdv := Polynomial.map_dvd toC hU
  rw [map_cyclotomic,Polynomial.map_sub,Polynomial.map_natCast,Polynomial.map_mul] at hdv
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero hdv (primitive_eval hd hz)
  rw [eval_sub,eval_mul,eval_natCast,sub_eq_zero] at he
  exact he.symm

theorem rem_degree {R : Type} [CommRing R] [Nontrivial R] (hd : 0 < d) (A : R[X]) :
    (A %ₘ cyclotomic d R).natDegree < d.totient := by
  have hm := cyclotomic.monic d R
  rw [← natDegree_cyclotomic d R]
  exact natDegree_modByMonic_lt _ hm (hm.natDegree_pos.mp (by
    rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hd))

theorem round_step (hd : 0 < d) (h : ScalarIn (cyclotomic d ℤ) P c) (hc : 0 < c)
    (A : ℝ[X]) :
    ∃ R : ℤ[X], R.natDegree < d.totient ∧
      ∀ z, IsPrimitiveRoot z d →
        ‖eval z (((4 * P * R).map toReal - A).map rC)‖ ≤ 4 * (c:ℝ) * d := by
  let B := (C (4 * (c:ℝ))⁻¹ * A) %ₘ cyclotomic d ℝ
  have hB : B.natDegree < d.totient := rem_degree hd _
  obtain ⟨J,hJ,hE⟩ := floor_poly hB
  obtain ⟨U,hU⟩ := h.value
  let R := (U * J) %ₘ cyclotomic d ℤ
  refine ⟨R,rem_degree hd _,fun z hz => ?_⟩
  have he := (real_coeff_bound hE).eval
    ((natDegree_map_le.trans (natDegree_sub_le _ _)).trans_lt
    (max_lt (natDegree_map_le.trans_lt hJ) hB)) (primitive_norm hd hz)
  have he' : ‖eval z ((J.map toReal - B).map rC)‖ ≤ d := by
    refine he.trans ?_
    rw [mul_one]
    exact_mod_cast Nat.totient_le d
  have eq : eval z (((4 * P * R).map toReal - A).map rC) =
      (4 * (c:ℂ)) * eval z ((J.map toReal - B).map rC) := by
    rw [Polynomial.map_sub,Polynomial.map_sub,rC_toReal,rC_toReal,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_ofNat,eval_sub,eval_mul,
      eval_mul,eval_ofNat,eval_sub]
    unfold R B
    rw [eval_rem toC _ hd hz,eval_rem rC _ hd hz,Polynomial.map_mul,Polynomial.map_mul,
      map_C,eval_mul,eval_mul,eval_C,_root_.map_inv₀,_root_.map_mul,map_ofNat,map_natCast]
    have hu := hU z hz hd
    rw [mul_assoc 4 _ (eval z (U.map toC)*_),← mul_assoc (eval z (P.map toC)),hu]
    have : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
    ring
  rw [eq,norm_mul,norm_mul,Complex.norm_natCast,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

end
end Arithmetic
