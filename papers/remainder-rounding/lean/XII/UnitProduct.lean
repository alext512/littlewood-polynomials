import XII.LowerUnit

/-! The joint multiplier is a genuine unit with uniform control at all conjugates. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

def coRows (D : ℕ) (m : ℕ → ℕ) (s : ℕ) :=
  ∏ t ∈ (Icc 1 D).erase s, cyclotomic t ℤ ^ m t

variable {Q s t D p a j : ℕ} {H G V U : ℤ[X]} {z : ℂ} {m : ℕ → ℕ}

theorem split_row (hs : s ∈ Icc 1 D) (m : ℕ → ℕ) :
    layers D m = cyclotomic s ℤ ^ m s * coRows D m s :=
  (mul_prod_erase _ _ hs).symm

theorem other_rows (ht : t ∈ Icc 1 D) (hne : t ≠ s) (m : ℕ → ℕ) :
    cyclotomic t ℤ ^ m t ∣ coRows D m s :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨hne,ht⟩)

theorem co_scalar (hs : s ∈ Icc 1 D) (m : ℕ → ℕ) :
    ScalarIn (cyclotomic s ℤ) (coRows D m s) (key m D s) :=
  row_scalar m hs

theorem coRows_ne (hs : s ∈ Icc 1 D) (hz : IsPrimitiveRoot z s) (m : ℕ → ℕ) :
    aeval z (coRows D m s) ≠ 0 := by
  obtain ⟨A,hA⟩ := scalar_iff.mp (co_scalar hs m)
  rw [cyclo_dvd_iff (mem_Icc.mp hs).1 hz,_root_.map_sub,map_natCast,_root_.map_mul,
    sub_eq_zero] at hA
  exact left_ne_zero_of_mul (hA.symm.trans_ne (by exact_mod_cast (key_pos m D s).ne'))

theorem unit_product (hq : IsPrimePow Q) (hd : Q ∈ Icc 1 D) (m : ℕ → ℕ) :
    ∃ V, UnitAt Q V ∧ ∀ z : ℂ, IsPrimitiveRoot z Q →
      ‖aeval z (coRows D m Q * V)‖ ≤ (key m D Q:ℝ)*(2^Q)^Q := by
  let S := (Icc 1 D).erase Q
  have hh (t : ℕ) (ht : t ∈ S) :
      ∃ V, UnitAt Q V ∧ ∀ w : ℂ, IsPrimitiveRoot w Q →
      ‖aeval w (cyclotomic t ℤ ^ m t * V)‖ ≤ (F167.factor m Q t:ℝ)*shortUnit Q t :=
    row_unit hq (mem_Icc.mp (mem_of_mem_erase ht)).1 (mem_erase.mp ht).1.symm m
  choose! V hV hu using hh
  refine ⟨∏ t ∈ S, V t,UnitAt.prod S V hV,?_⟩
  intro z hz
  change ‖aeval z ((∏ t ∈ S, cyclotomic t ℤ ^ m t) * (∏ t ∈ S, V t))‖ ≤ _
  rw [← prod_mul_distrib,_root_.map_prod,norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun t ht => hu t ht z hz)).trans ?_
  rw [prod_mul_distrib,key,← mul_prod_erase _ _ hd,F167.diagonal_factor _ hq.pos,
    one_mul,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (S.filter (fun t => t ≤ Q)) ⊆ Icc 1 Q := by
    intro t ht
    obtain ⟨ht,hl⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_of_mem_erase ht)).1,hl⟩
  have hcard := card_le_card he
  rw [Nat.card_Icc,add_tsub_cancel_right] at hcard
  unfold shortUnit
  rw [← prod_filter,prod_const]
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hcard

end
end XII
