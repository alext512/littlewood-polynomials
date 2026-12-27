import XII.Degrees

/-! Exact integer modulus, its quotient at one and all its complex roots. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d : ℕ}

def tailPoly (n k : ℕ) := ∏ d ∈ others k, cyclotomic d ℤ ^ copies n k d

def gain (n k : ℕ) : ℕ :=
  ∏ d ∈ others k, if IsPrimePow d then d.minFac ^ copies n k d else 1

theorem gain_pos (n k : ℕ) : 0 < gain n k := by
  apply Finset.prod_pos
  intro d _
  split
  · exact pow_pos (Nat.minFac_pos _) _
  exact Nat.one_pos

theorem eval_one_other (hd : 1 < d) :
    eval (1:ℤ) (cyclotomic d ℤ) = if IsPrimePow d then (d.minFac:ℤ) else 1 := by
  split_ifs with hp
  · obtain ⟨p,i,hp',rfl⟩ := power_cases hp
    letI : Fact p.Prime := ⟨hp'⟩
    rw [eval_one_cyclotomic_prime_pow,minFac_pow_succ hp']
  apply eval_one_cyclotomic_not_prime_pow
  intro p h j he
  subst d
  exact hp (h.isPrimePow.pow (by intro hz; simp [hz] at hd))

theorem eval_tail (n k : ℕ) : eval 1 (tailPoly n k) = gain n k := by
  rw [tailPoly,eval_prod,gain,Nat.cast_prod]
  apply prod_congr rfl
  intro d hd
  rw [eval_pow,eval_one_other (mem_others.mp hd).1]
  split <;> simp

theorem Range.one_mem (h : Range n k) : 1 ∈ Icc 1 (4*k) :=
  mem_Icc.mpr ⟨le_rfl,by have := h.pos; omega⟩

theorem Range.form (h : Range n k) :
    modulus n k = (X-1)^k * tailPoly n k := by
  rw [modulus,h.cover.finite_product,layers,← mul_prod_erase _ _ h.one_mem,
    copies_one,cyclotomic_one]
  rfl

theorem Range.enlarged_eq (h : Range n k) :
    enlarged n k = (X-1) * modulus n k := by
  rw [enlarged,h.support.finite_product,layers,← mul_prod_erase _ _ h.one_mem,
    raised_one,cyclotomic_one,h.form,pow_succ',mul_assoc,tailPoly]
  congr 2
  exact prod_congr rfl fun d hd => by rw [raised_of_ne (mem_erase.mp hd).1]

theorem Range.monic (h : Range n k) : (modulus n k).Monic := by
  rw [modulus,h.cover.finite_product]
  exact layers_monic _ _

theorem Range.monic_enlarged (h : Range n k) : (enlarged n k).Monic := by
  rw [enlarged,h.support.finite_product]
  exact layers_monic _ _

theorem Range.reciprocal (h : Range n k) :
    (modulus n k).reverse = C ((-1:ℤ)^k) * modulus n k := by
  rw [modulus,h.cover.finite_product,F167.layers_reverse (mem_Icc.mp h.one_mem).2,copies_one]

theorem Range.root (h : Range n k) {z : ℂ} (hz : ((modulus n k).map toC).IsRoot z) :
    ∃ d ∈ Icc 1 (4*k), 0 < copies n k d ∧ IsPrimitiveRoot z d := by
  rw [modulus,h.cover.finite_product,layers,Polynomial.map_prod,IsRoot.def,eval_prod] at hz
  obtain ⟨d,hd,he⟩ := prod_eq_zero_iff.mp hz
  have hp := (mem_Icc.mp hd).1
  letI : NeZero (d:ℂ) := ⟨by exact_mod_cast (Nat.ne_of_gt hp)⟩
  rw [Polynomial.map_pow,map_cyclotomic,eval_pow] at he
  refine ⟨d,hd,Nat.pos_of_ne_zero (fun e => by simp [e] at he),isRoot_cyclotomic_iff.mp ?_⟩
  exact Classical.byContradiction fun hn => pow_ne_zero _ hn he

theorem Range.modulus_dvd (h : Range n k) : modulus n k ∣ enlarged n k :=
  by rw [h.enlarged_eq]; exact dvd_mul_left _ _

theorem Range.degree (h : Range n k) :
    (modulus n k).natDegree ≤ 16*k^2 :=
  (natDegree_le_of_dvd h.modulus_dvd h.monic_enlarged.ne_zero).trans h.rank_le

theorem Range.at_one (h : Range n k) : (X-1)^k ∣ modulus n k :=
  ⟨_,h.form⟩

theorem Range.row_dvd (h : Range n k) (hd : 0 < d) :
    cyclotomic d ℤ ^ copies n k d ∣ modulus n k := by
  by_cases hu : 4*k < d
  · simp [h.cover d hu]
  rw [modulus,h.cover.finite_product,layers]
  exact dvd_prod_of_mem (fun i => cyclotomic i ℤ ^ copies n k i)
    (mem_Icc.mpr ⟨hd,le_of_not_gt hu⟩)

end
end XII
