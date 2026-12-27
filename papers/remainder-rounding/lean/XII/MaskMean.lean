import XII.Shifted

/-! Period means and discrete quadrature of the actual weighted cross terms. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q n k l r d t e Z D i j : ℕ} {m : ℕ → ℕ} {u : ℕ → ℂ}
  {z w : ℂ} {τ ε V : ℝ}

def periodMean (b : ℕ) (u : ℕ → ℂ) : ℂ := (∑ i ∈ range b, u i) / b

theorem period_sum (ht : 0 < t) (u : ℕ → ℂ) :
    ∑ i ∈ range t, u i = (t:ℂ)*periodMean t u :=
  (mul_div_cancel₀ _ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)).symm

theorem mean_bound (ht : 0 < t) (hu : ∀ i, ‖u i‖ ≤ V) : ‖periodMean t u‖ ≤ V := by
  rw [periodMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun x _ => hu x)).trans_eq
    (by rw [card_range,nsmul_eq_mul,mul_comm]))

theorem weight_bound (hp : IsPrimePow P) (i : ℕ) : ‖weightJ P i‖ ≤ P := by
  unfold weightJ
  split
  · rw [Complex.norm_natCast]
    exact_mod_cast radix_le hp
  rw [norm_zero]
  positivity

theorem mask_periodic (P : ℕ) (hz : z^d = 1) (hw : w^e = 1) :
    Function.Periodic (fun x => weightJ P x * (z*conj w)^x) (P*(d*e)) :=
  (cyclic (weight_period _) (dvd_mul_right _ _)).mul
    (cyclic (cycles_pow (paired_power hz hw)) (dvd_mul_left _ _))

theorem mask_bound (hp : IsPrimePow P) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x : ℕ) :
    ‖weightJ P x * (z*conj w)^x‖ ≤ P := by
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_conj,hz,hw,one_mul,one_pow,mul_one]
  exact weight_bound hp _

theorem mask_mean (ha : Active P Q r l e j) (h : Balanced P Q r n k l)
    (hd : 0 < d) (he : 0 < e) (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e)
    (hi : i < copies n k d) :
    (if i=j then periodMean (P*(d*e)) (fun x => weightJ P x * (z*conj w)^x) else 0) =
      if (z,i)=(w,j) then (1:ℂ) else 0 := by
  by_cases hh : i=j
  · subst i
    rw [if_pos rfl]
    by_cases hzw : z=w
    · subst z
      have hh := Nat.mul_pos h.left.pos (Nat.mul_pos hd he)
      rw [if_pos rfl,periodMean]
      simp only [(phase_one (primitive_norm he hw)).mpr (rfl : w=w),one_pow,mul_one,
        weight_mean h.left (dvd_mul_right _ _),div_self (by exact_mod_cast hh.ne' :
          (↑(P*(d*e):ℕ):ℂ) ≠ 0)]
    rw [if_neg (fun heq => hzw (congrArg Prod.fst heq)),periodMean,
      cycle_phase (weight_period _) (paired_power hz.pow_eq_one hw.pow_eq_one)
        (dvd_mul_right _ _) (dvd_mul_left _ _) (ha.avoids h hz hw hi hzw),zero_div]
  rw [if_neg hh,if_neg (fun heq => hh (congrArg Prod.snd heq))]

theorem mask_error (ha : Active P Q r l e j) (h : Balanced P Q r n k l)
    (hd : d ∈ Icc 1 (4*k)) (he : e ∈ Icc 1 (4*k))
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e)
    (hi : i < copies n k d) (hj : j ≤ 4*k) :
    ‖cross n i j z w (weightJ P) - (if (z,i)=(w,j) then 1 else 0)‖ ≤ error n (4*k) := by
  obtain ⟨hd0,hd1⟩ := mem_Icc.mp hd
  obtain ⟨he0,he1⟩ := mem_Icc.mp he
  have hp := (mem_Icc.mp h.p_index).2
  have hh := Nat.mul_pos h.left.pos (Nat.mul_pos hd0 he0)
  have hk := h.pos
  have hi' : i ≤ 4*k :=
    hi.le.trans ((copies_le_raised _ _ _).trans ((h.max d).trans (by omega)))
  have hb := mask_bound h.left (primitive_norm hd0 hz) (primitive_norm he0 hw)
  have hm := quadrature h.npos hh (mask_periodic P hz.pow_eq_one hw.pow_eq_one)
    hb (mean_bound hh hb) (period_sum hh _) hi' hj
  rw [mask_mean ha h hd0 he0 hz hw hi] at hm
  rw [cross_eq]
  exact hm.trans (error_mono ((Nat.mul_le_mul hp (Nat.mul_le_mul hd1 he1)).trans_eq
    (by ring)) (by exact_mod_cast hp) n)

end
end XII.Frame
