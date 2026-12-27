import Arithmetic.Maxima

/-! No mixed order can occur. Smaller prime-power neighbors can occur
only if d is a product of two prime powers. The lower-row divisor sum
then controls them all at once. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

variable {m k d e : ℕ} {a : ℝ} {f : ℕ → ℕ} {s : Finset ℕ}

theorem pp_product (he : IsPrimePow e) (h : downCost d e ≠ 0) : d ≤ 4*d.totient := by
  obtain ⟨hdiv,hh⟩ := down_iff.mp h
  have ht := Nat.totient_super_multiplicative e (d/e)
  rw [Nat.mul_div_cancel' hdiv] at ht
  calc d
      = e*(d/e) := (Nat.mul_div_cancel' hdiv).symm
    _ ≤ 2*e.totient*(2*(d/e).totient) := Nat.mul_le_mul (twice_totient he) (twice_totient hh)
    _ = 4*(e.totient*(d/e).totient) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 ht

theorem mixed_edge (hn : d ≠ 1) (hm : ¬IsPrimePow d) (he : IsPrimePow e) :
    edge d e = downCost d e := by
  have h : ¬d ∣ e := fun h => hm (he.dvd h hn)
  simp [edge,upCost,downCost,h]

theorem heft_ge (hd : 0 < f d) : (d.totient:ℝ) ≤ heft f d :=
  le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)

namespace Constraints

theorem down_pp (h : Constraints m k a f) (hd : d ∈ band m) (hs : s ⊆ band m)
    (hp : ∀ i ∈ s, IsPrimePow i) :
    width m * (∑ e ∈ s, downCost d e * heft f e) ≤ 192 * k * d.totient := by
  have hd0 := (mem_Icc.mp hd).1
  by_cases ht : d ≤ 4*d.totient
  · have hl := Real.log_natCast_nonneg d
    calc _
        ≤ (∑ e ∈ s, downCost d e) * (12*k*Real.log d) := by
          rw [mul_sum,sum_mul]
          apply sum_le_sum
          intro e he
          rw [mul_left_comm]
          by_cases h0 : downCost d e = 0
          · rw [h0,zero_mul,zero_mul]
          have hdv := (down_iff.mp h0).1
          have hv := (log_minFac_le (hp e he).pos).trans (Real.log_le_log
            (by exact_mod_cast (hp e he).pos) (by exact_mod_cast Nat.le_of_dvd hd0 hdv : (e:ℝ) ≤ d))
          exact mul_le_mul_of_nonneg_left ((h.pp (hs he) (hp e he)).trans
            (mul_le_mul_of_nonneg_left hv (by positivity))) (down_nonneg _ _)
      _ ≤ Real.log d * (12*k*Real.log d) :=
        mul_le_mul_of_nonneg_right (down_sum hd0 _) (by positivity)
      _ ≤ _ := by
        have he : (d:ℝ) ≤ 4*d.totient := by exact_mod_cast ht
        have hh : Real.log d ^ 2 ≤ 16*d.totient := by linarith [log_sq_le hd0]
        linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  · have he : ∀ i ∈ s, downCost d i * heft f i = 0 := by
      intro i hi
      have h0 : downCost d i = 0 := by
        by_contra hn
        exact ht (pp_product (hp i hi) hn)
      rw [h0,zero_mul]
    rw [sum_eq_zero he,mul_zero]
    positivity

theorem mixed_row (h : Constraints m k a f) (hd : d ∈ band m) (hn : d ≠ 1)
    (hm : ¬IsPrimePow d) (hmax : ∀ i ∈ (band m).erase 1, ¬IsPrimePow i → heft f i ≤ heft f d) :
    width m * row (band m) d f ≤ 192 * k * d.totient + width m * (rowCap m * heft f d) := by
  let t := (band m).erase 1
  have hsub : t ⊆ band m := erase_subset _ _
  rw [h.first_edge hd,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm,zero_mul,zero_add]
  rw [row,← sum_filter_add_sum_filter_not t IsPrimePow,mul_add]
  apply add_le_add
  · have hpp : ∀ i ∈ t.filter IsPrimePow, IsPrimePow i := fun i hi => (mem_filter.mp hi).2
    have he := h.down_pp hd ((filter_subset _ _).trans hsub) hpp
    exact le_trans (le_of_eq (congrArg (width m * ·) (sum_congr rfl fun i hi => by
      rw [mixed_edge hn hm (hpp i hi)]))) he
  · exact mul_le_mul_of_nonneg_left
      (row_upper h.deep.toRegular hd ((filter_subset _ _).trans hsub) (heft_nonneg _ _)
        (fun i hi => hmax i (mem_filter.mp hi).1 (mem_filter.mp hi).2)) (width_pos h.deep.ge).le

theorem no_mixed (h : Constraints m k a f) (hd : d ∈ band m) (hn : d ≠ 1)
    (hm : ¬IsPrimePow d) : f d = 0 := by
  let s := ((band m).erase 1).filter (fun i => ¬IsPrimePow i)
  have he : d ∈ s := mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hd⟩,hm⟩
  obtain ⟨e,he',hmax⟩ := exists_max_image s (heft f) ⟨_,he⟩
  have he1 := (mem_erase.mp (mem_filter.mp he').1).1
  have hd' := mem_of_mem_erase (mem_filter.mp he').1
  have hm' := (mem_filter.mp he').2
  have hr := h.mixed_row hd' he1 hm' (fun i hi hi' => hmax i (mem_filter.mpr ⟨hi,hi'⟩))
  by_contra hne
  have hp : 0 < heft f e := by
    have hx : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
    exact (hx.trans_le (heft_ge (Nat.pos_of_ne_zero hne))).trans_le (hmax _ he)
  have he0 : 0 < f e := Nat.pos_of_ne_zero (fun hh => by simp [heft,hh] at hp)
  have hp0 : basePad m k a e = 0 := by
    simp [basePad,padding,he1,show e ∉ retained m k a from fun hi => hm' (powers_primePow hi)]
  have hw := width_pos h.deep.ge
  have ha := h.price.absorb h.deep.toRegular hd' (by rwa [hp0]) (h.limit e hd')
  have hk := h.deep.order_le h.bound
  have hc : 100 * rowCap m ≤ width m := by linarith [h.deep.row_small]
  have hu := mul_le_mul_of_nonneg_left (heft_ge he0) (Nat.cast_nonneg (α := ℝ) k)
  have ht := mul_le_mul_of_nonneg_right hk hp.le
  have hv := mul_le_mul_of_nonneg_right hc (mul_pos hw hp).le
  have hi := mul_le_mul_of_nonneg_left ha hw.le
  have hx := mul_pos (pow_pos hw 2) hp
  linarith

end Constraints

end
end Arithmetic
