import F167.Target

/-! Reciprocity applies to all positive orders, including mixed orders. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

theorem rev_one : revHom (cyclotomic 1 ℤ) = -cyclotomic 1 ℤ := by
  simpa only [revHom,cyclotomic_one,pow_one,MonoidHom.coe_mk,OneHom.coe_mk]
    using reverse_difference 1

/-- Cancel the proper divisor factors of X^s − 1. -/
theorem rev_other (s : ℕ) (hs : 1 < s) : revHom (cyclotomic s ℤ) = cyclotomic s ℤ := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hs0 : 0 < s := by omega
    let T := s.divisors.erase s
    have h1 : 1 ∈ T := mem_erase.mpr ⟨by omega,Nat.one_mem_divisors.mpr hs0.ne'⟩
    let Q := ∏ i ∈ T, cyclotomic i ℤ
    have hQ : revHom Q = -Q := by
      unfold Q
      rw [← mul_prod_erase _ _ h1,map_mul,rev_one,neg_mul,neg_inj,map_prod]
      congr 1
      refine prod_congr rfl fun i hi => ih i ?_ ?_
      · obtain ⟨hne,hd⟩ := mem_erase.mp (mem_of_mem_erase hi)
        exact lt_of_le_of_ne (Nat.le_of_dvd hs0 (Nat.mem_divisors.mp hd).1) hne
      · have hd := (Nat.mem_divisors.mp (mem_of_mem_erase (mem_of_mem_erase hi))).1
        have := Nat.pos_of_dvd_of_pos hd hs0
        have := (mem_erase.mp hi).1
        omega
    have hn : Q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (cyclotomic.monic i ℤ).ne_zero
    have he : cyclotomic s ℤ * Q = X^s-1 :=
      (mul_prod_erase _ (fun i => cyclotomic i ℤ)
        (Nat.mem_divisors_self _ hs0.ne')).trans (prod_cyclotomic_eq_X_pow_sub_one hs0 ℤ)
    have ht := congrArg revHom he
    rw [map_mul,hQ,show revHom (X^s-1) = -(X^s-1) from reverse_difference s,
      mul_neg,neg_inj] at ht
    exact mul_right_cancel₀ hn (ht.trans he.symm)

theorem layers_reverse {D : ℕ} (hD : 1 ≤ D) (m : ℕ → ℕ) :
    (layers D m).reverse = C ((-1:ℤ)^m 1) * layers D m := by
  have h1 : 1 ∈ Icc 1 D := mem_Icc.mpr ⟨le_rfl,hD⟩
  change revHom (layers D m) = _
  rw [layers,← mul_prod_erase _ _ h1,map_mul,_root_.map_pow,rev_one,neg_eq_neg_one_mul,
    mul_pow,_root_.map_pow,map_neg,map_one,mul_assoc,map_prod]
  congr 2
  apply prod_congr rfl
  intro i hi
  have hh := (mem_Icc.mp (mem_of_mem_erase hi)).1
  have := (mem_erase.mp hi).1
  rw [_root_.map_pow,rev_other i (by omega)]

end
end F167
