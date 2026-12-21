import Arithmetic.Operators

/-! Flat modulated windows and repeated projections at small orders. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def window (z : ℂ) (n : ℕ) : ℂ[X] := wordPoly ℂ n (fun i => (z⁻¹)^i / n)

def packet (z : ℂ) (d D H : ℕ) :=
  ∏ e ∈ Icc 1 D, (window z (d*e)) ^ H

variable {z w : ℂ} {n d e D H i : ℕ}

theorem window_norm (hz : ‖z‖ = 1) (i n : ℕ) :
    ‖(z⁻¹)^i / (n:ℂ)‖ = (n:ℝ)⁻¹ := by
  rw [norm_div,norm_pow,norm_inv,hz,inv_one,one_pow,Complex.norm_natCast,one_div]

theorem window_coeff (hz : ‖z‖ = 1) (hn : 0 < n) :
    CoeffBound (window z n) (n:ℝ)⁻¹ := by
  intro j
  by_cases hj : j < n
  · rw [window,word_coeff _ hj,window_norm hz]
  rw [window,coeff_eq_zero_of_natDegree_lt ((word_degree n _).trans_lt (by omega)),norm_zero]
  positivity

theorem window_control (hz : ‖z‖ = 1) (hn : 0 < n) : Controlled (window z n) n 1 := by
  have he : ∀ i ∈ range n, Controlled (C ((z⁻¹)^i / n) * X^i) n (n:ℝ)⁻¹ := by
    intro i hi
    have hc := (Controlled.constant ((z⁻¹)^i / n)).mul (Controlled.shift i)
    rw [zero_add,mul_one,window_norm hz] at hc
    exact hc.mono (mem_range.mp hi).le le_rfl
  have h := Controlled.sum _ _ (by positivity) he
  rw [card_range,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)] at h
  exact h

theorem window_value (z w : ℂ) (n : ℕ) :
    eval w (window z n) = (∑ i ∈ range n, (z⁻¹*w)^i) / n := by
  rw [window,wordPoly,eval_finset_sum,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow,div_mul_eq_mul_div]

theorem window_at (hz : z ≠ 0) (hn : 0 < n) : eval z (window z n) = 1 := by
  rw [window_value,inv_mul_cancel₀ hz]
  simp [hn.ne']

theorem window_off (hz : z^n = 1) (hz0 : z ≠ 0) (hw : w^n = 1) (hne : w ≠ z) :
    eval w (window z n) = 0 := by
  have he : z⁻¹*w ≠ 1 := by
    intro he
    have hh := congrArg (z*·) he
    dsimp only at hh
    rw [← mul_assoc,mul_inv_cancel₀ hz0,one_mul,mul_one] at hh
    exact hne hh
  rw [window_value,geom_sum_eq he,mul_pow,inv_pow,hz,hw,inv_one,mul_one,
    sub_self,zero_div,zero_div]

theorem window_orthogonal (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hw : IsPrimitiveRoot w e) (hne : w ≠ z) : eval w (window z (d*e)) = 0 := by
  exact window_off ((hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_right _ _)) (hz.ne_zero hd.ne')
    ((hw.pow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)) hne

theorem packet_control (hd : 0 < d) (hdD : d ≤ D) (hz : IsPrimitiveRoot z d) (H : ℕ) :
    Controlled (packet z d D H) (D * (H * (D*D))) 1 := by
  have he : ∀ e ∈ Icc 1 D, Controlled (window z (d*e) ^ H) (H * (D*D)) 1 := by
    intro e he
    obtain ⟨hl,hu⟩ := mem_Icc.mp he
    have hw := (window_control (primitive_norm hd hz) (Nat.mul_pos hd hl)).pow H
    rw [one_pow] at hw
    exact hw.mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul hdD hu)) le_rfl
  simpa only [packet,Nat.card_Icc,Nat.add_sub_cancel] using Controlled.prod _ _ he

theorem packet_at (hd : 0 < d) (hz : IsPrimitiveRoot z d) (D H : ℕ) :
    eval z (packet z d D H) = 1 := by
  rw [packet,eval_prod]
  apply prod_eq_one
  intro e he
  rw [eval_pow,window_at (hz.ne_zero hd.ne') (Nat.mul_pos hd (mem_Icc.mp he).1),one_pow]

theorem packet_off (hd : 0 < d) (hz : IsPrimitiveRoot z d) (he : e ∈ Icc 1 D)
    (hw : IsPrimitiveRoot w e) (hne : w ≠ z) (H : ℕ) :
    (X-C w)^H ∣ packet z d D H := by
  have hv := dvd_iff_isRoot.mpr (show (window z (d*e)).IsRoot w from
    window_orthogonal hd hz hw hne)
  exact (pow_dvd_pow_of_dvd hv _).trans (dvd_prod_of_mem _ he)

theorem cyclo_dvd_values {Q : ℂ[X]} (hd : 0 < d)
    (h : ∀ w : ℂ, IsPrimitiveRoot w d → eval w Q = 0) : cyclotomic d ℂ ∣ Q := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne')]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij))
  · intro i hi
    exact dvd_iff_isRoot.mpr (h _ ((mem_primitiveRoots hd).mp hi))

theorem window_cyclo (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (he : 0 < e) (hne : d ≠ e) : cyclotomic e ℂ ∣ window z (d*e) := by
  apply cyclo_dvd_values he
  intro w hw
  exact window_orthogonal hd hz hw (by rintro rfl; exact hne (hz.unique hw))

end
end Arithmetic
