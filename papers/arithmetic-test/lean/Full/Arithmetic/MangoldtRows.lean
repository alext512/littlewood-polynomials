import Arithmetic.Weights
import Arithmetic.Price

/-! Exact log-factorial identity for the upward part of a resultant row. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

variable {d D : ℕ}

theorem count_multiples (hd : 0 < d) (D : ℕ) :
    ((Icc 1 D).filter (d ∣ ·)).card = D/d := by
  have he : (Icc 1 D).filter (d ∣ ·) = (Icc 1 (D/d)).image (fun i => d*i) := by
    ext i
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hi,h⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact ⟨i/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl h) hd,
        Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' h⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hl,by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Icc,Nat.add_sub_cancel]

theorem sum_log_factorial (n : ℕ) :
    ∑ i ∈ Icc 1 n, Real.log i = Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]

theorem mangoldt_factorial (D : ℕ) :
    ∑ d ∈ Icc 1 D, Λ d * ((D/d:ℕ):ℝ) = Real.log D.factorial := by
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ i ∈ Icc 1 D, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter,sum_const,nsmul_eq_mul,count_multiples (mem_Icc.mp hd).1,mul_comm]
    _ = ∑ i ∈ Icc 1 D, Real.log i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have he : (Icc 1 D).filter (· ∣ i) = i.divisors := by
        ext d
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        rw [mem_filter,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩⟩
      rw [← sum_filter,he,ArithmeticFunction.vonMangoldt_sum]
    _ = _ := sum_log_factorial _

theorem mangoldt_over (hD : 0 < D) :
    ∑ d ∈ Icc 1 D, Λ d * (d:ℝ)⁻¹ ≤ 2 * Real.log D := by
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hD : (0:ℝ) < D)
  calc
    _ ≤ 2 * (∑ d ∈ Icc 1 D, Λ d * ((D/d:ℕ):ℝ)) := by
      rw [sum_mul,mul_sum]
      apply sum_le_sum
      intro d hd
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      have hh := Nat.lt_div_mul_add (a := D) hl
      have hk : 1 ≤ D/d := Nat.div_pos hu hl
      have hc : D ≤ 2 * (D/d) * d := by nlinarith
      rw [mul_assoc,inv_mul_eq_div,mul_left_comm (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
      exact (div_le_iff₀ (by exact_mod_cast hl)).mpr (by exact_mod_cast hc)
    _ ≤ _ := by
      rw [mangoldt_factorial]
      linarith [factorial_log (le_refl D)]

theorem up_four (hd : 0 < d) {s : Finset ℕ} (hD : 0 < D) (hs : s ⊆ Icc 1 D) :
    ∑ e ∈ s, upCost d e ≤ 4 * Real.log D := by
  let t := s.filter (fun e => d ∣ e)
  have he : ∑ e ∈ t, upCost d e = ∑ e ∈ s, upCost d e := by
    apply sum_subset (filter_subset _ _)
    intro e he hn
    simp [upCost,downCost,show ¬d ∣ e from fun h => hn (mem_filter.mpr ⟨he,h⟩)]
  have hu : t.image (·/d) ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hde⟩ := mem_filter.mp he
    obtain ⟨h0,h1⟩ := mem_Icc.mp (hs he)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hde) hd,(Nat.div_le_self _ _).trans h1⟩
  rw [← he]
  calc
    _ ≤ 2 * ∑ i ∈ t.image (·/d), Λ i * (i:ℝ)⁻¹ := by
      rw [mul_sum,sum_image]
      · apply sum_le_sum
        intro e h
        obtain ⟨he,hde⟩ := mem_filter.mp h
        rw [← mul_assoc]
        exact up_le hd (mem_Icc.mp (hs he)).1 hde
      · intro i hi j hj
        exact (Nat.div_left_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2).mp
    _ ≤ 2 * ∑ i ∈ Icc 1 D, Λ i * (i:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))) (by norm_num)
    _ ≤ _ := by linarith [mangoldt_over hD]

theorem edge_five (hd : d ∈ Icc 1 D) {s : Finset ℕ} (hs : s ⊆ Icc 1 D) :
    ∑ e ∈ s, edge d e ≤ 5 * Real.log D := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  simp only [edge,sum_add_distrib]
  linarith [down_sum hl s,up_four hl (hl.trans hu) hs,
    Real.log_le_log (by exact_mod_cast hl : (0:ℝ) < d) (by exact_mod_cast hu : (d:ℝ) ≤ D)]

end
end Arithmetic
