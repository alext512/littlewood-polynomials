import Arithmetic.Rows

/-! The maximum is attained at padding. Away from order one, a second
estimate makes the cost of all nontrivial neighbors smaller than k/10. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

structure Constraints (m k : ℕ) (a : ℝ) (f : ℕ → ℕ) : Prop where
  deep : Deep m
  positive : 0 < k
  bound : k ≤ cap m
  level : Allowed m a
  pad : ∀ i ∈ band m, basePad m k a i ≤ f i
  limit : ∀ i ∈ band m, f i ≤ depth m
  price : PriceBound m (basePad m k a) f

variable {m k d : ℕ} {a : ℝ} {f : ℕ → ℕ}

theorem heft_one (f : ℕ → ℕ) : heft f 1 = f 1 := by simp [heft]

theorem Deep.first (hm : Deep m) : 1 ∈ band m := mem_Icc.mpr ⟨le_rfl,hm.pos⟩

theorem rowCap_nonneg (m : ℕ) : 0 ≤ rowCap m := by unfold rowCap; positivity

theorem minFac_half (hd : IsPrimePow d) : 1/2 ≤ Real.log d.minFac := by
  have he : (2:ℝ) ≤ d.minFac := by exact_mod_cast (Nat.minFac_prime hd.ne_one).two_le
  exact le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) he)

namespace Constraints

theorem padded (h : Constraints m k a f) (hn : d ≠ 1) (hp : f d ≤ basePad m k a d) :
    width m * heft f d ≤ 6 * k * Real.log d.minFac := by
  rw [basePad,padding,if_neg hn] at hp
  by_cases hd : d ∈ retained m k a
  · rw [if_pos hd] at hp
    have hu := mult_mass h.deep.toRegular h.bound (retained_sub_extra h.deep.ge h.level.1 hd)
    rw [heft,← mul_assoc,mul_comm (width m)]
    refine le_trans ?_ hu
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (width_pos h.deep.ge).le) (by positivity)
  · rw [if_neg hd] at hp
    simp only [heft,Nat.eq_zero_of_le_zero hp,Nat.cast_zero,zero_mul,mul_zero]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)

theorem padded_small (h : Constraints m k a f) (hd : d ∈ band m)
    (hn : d ≠ 1) (hp : f d ≤ basePad m k a d) :
    width m * heft f d ≤ 6 * k * rowCap m :=
  (h.padded hn hp).trans (mul_le_mul_of_nonneg_left
    ((log_minFac_le (mem_Icc.mp hd).1).trans ((band_log hd).trans h.deep.row_log)) (by positivity))

theorem main_bound (h : Constraints m k a f) (hd : d ∈ band m) : heft f d ≤ 2*k := by
  obtain ⟨e,he,hmax⟩ := exists_max_image (band m) (heft f) ⟨1,h.deep.first⟩
  refine (hmax _ hd).trans ?_
  have hw := width_pos h.deep.ge
  by_cases hp : f e ≤ basePad m k a e
  · by_cases h1 : e = 1
    · subst e
      simp [basePad,padding] at hp
      rw [heft_one]
      exact_mod_cast (show f 1 ≤ 2*k by have := h.positive; omega)
    apply le_of_mul_le_mul_left _ hw
    have hs := mul_le_mul_of_nonneg_right h.deep.row_small (Nat.cast_nonneg (α := ℝ) k)
    nlinarith [h.padded_small he h1 hp]
  · have hs := h.price.absorb h.deep.toRegular he (lt_of_not_ge hp) (h.limit e he)
    have hu := row_upper h.deep.toRegular he (Subset.refl _) (heft_nonneg f e) hmax
    by_contra hne
    have hx : 0 < heft f e := lt_of_le_of_lt (by positivity : 0 ≤ 2*(k:ℝ)) (lt_of_not_ge hne)
    have ht : 4 * rowCap m < width m := by linarith [h.deep.row_small]
    nlinarith [mul_lt_mul_of_pos_right ht hx]

theorem away (h : Constraints m k a f) (hd : d ∈ band m) (hn : d ≠ 1) :
    width m * heft f d ≤ 8*k*rowCap m := by
  by_cases hp : f d ≤ basePad m k a d
  · nlinarith [h.padded_small hd hn hp,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (rowCap_nonneg m)]
  have hs := h.price.absorb h.deep.toRegular hd (lt_of_not_ge hp) (h.limit d hd)
  have hu := row_upper h.deep.toRegular hd (Subset.refl _) (by positivity : 0 ≤ 2*(k:ℝ))
    (fun _ hi => h.main_bound hi)
  linarith

theorem residual (h : Constraints m k a f) (hd : d ∈ band m) :
    row ((band m).erase 1) d f ≤ (k:ℝ)/10 := by
  have hw := width_pos h.deep.ge
  have hr := rowCap_nonneg m
  have hu : ∀ i ∈ (band m).erase 1, heft f i ≤ 8*k*rowCap m / width m := by
    intro i hi
    rw [le_div_iff₀' hw]
    exact h.away (mem_of_mem_erase hi) (mem_erase.mp hi).1
  refine (row_upper h.deep.toRegular hd (erase_subset _ _) (by positivity) hu).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hw]
  nlinarith [mul_le_mul_of_nonneg_right h.deep.row_square (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg hw.le (Nat.cast_nonneg (α := ℝ) k)]

theorem first_edge (h : Constraints m k a f) (hd : d ∈ band m) :
    row (band m) d f = Λ d * (f 1:ℝ) + row ((band m).erase 1) d f := by
  rw [row,← add_sum_erase _ _ h.deep.first,edge_one (mem_Icc.mp hd).1,heft_one,row]

theorem first (h : Constraints m k a f) : f 1 = k+1 := by
  have hd := h.deep.first
  have he : basePad m k a 1 = k+1 := by simp [basePad,padding]
  apply le_antisymm _ (he ▸ h.pad 1 hd)
  by_contra hn
  have hs := h.price.absorb h.deep.toRegular hd (show basePad m k a 1 < f 1 by rw [he]; omega)
    (h.limit 1 hd)
  rw [h.first_edge hd,ArithmeticFunction.vonMangoldt_apply_one,zero_mul,zero_add,heft_one] at hs
  have ht := hs.trans (h.residual hd)
  have hk : (k:ℝ) < f 1 := by exact_mod_cast (show k < f 1 by omega)
  nlinarith [h.deep.small,h.deep.log_one,
    mul_le_mul_of_nonneg_right h.deep.small (Nat.cast_nonneg (α := ℝ) (f 1))]

theorem pp (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) :
    width m * heft f d ≤ 12 * k * Real.log d.minFac := by
  have hlog := minFac_half hp
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.positive
  by_cases hu : f d ≤ basePad m k a d
  · nlinarith [h.padded hp.ne_one hu]
  have hs := h.price.absorb h.deep.toRegular hd (lt_of_not_ge hu) (h.limit d hd)
  rw [h.first_edge hd,h.first,Nat.cast_succ,ArithmeticFunction.vonMangoldt_apply,if_pos hp] at hs
  nlinarith [h.residual hd]

end Constraints

end
end Arithmetic
