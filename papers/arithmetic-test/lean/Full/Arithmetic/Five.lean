import Arithmetic.Seven

/-! The three long classes modulo five have zero sum. The two
shorter ones give a simple root for the quotient, which contradicts
the required multiplicity. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

variable {i : ℕ} {u z : Obstruction.Word}

theorem five_strict (hu : Obstruction.Signs 48 u) (ho : Obstruction.Order 48 u 7)
    (hi : i < 5) : |Obstruction.signed 5 48 u i| < Obstruction.size 5 48 i := by
  by_contra! h
  have he := le_antisymm (Obstruction.signed_bound hu 5 i) h
  let a := Obstruction.signed 5 48 u i
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha] at he
    obtain ⟨j,hj,h'⟩ := both_signs hu ho hi (σ := -1) (Or.inr rfl)
    have hh := saturated hu (σ := 1) (Or.inl rfl) (he.trans (mul_one _).symm) j hj
    omega
  · rw [abs_of_nonpos ha] at he
    obtain ⟨j,hj,h'⟩ := both_signs hu ho hi (σ := 1) (Or.inl rfl)
    have hh := saturated hu (p := 5) (i := i) (σ := -1) (Or.inr rfl) (by linarith) j hj
    omega

theorem five_long (hu : Obstruction.Signs 48 u) (ho : Obstruction.Order 48 u 7)
    (hr : Obstruction.Reads 5 48 1 u z) (ha : Obstruction.Allowed 5 48 1 3 z)
    (hi : i < 3) : z i = 0 := by
  have hp := ha.parity i (by omega)
  have he := five_strict hu ho (show i < 5 by omega)
  rw [hr i (by omega),abs_mul] at he
  rw [size_five (by omega),if_pos hi] at hp he
  norm_num at hp he
  have := le_abs_self (z i)
  have := neg_le_abs (z i)
  omega

theorem five_short (ha : Obstruction.Allowed 5 48 1 3 z) (hl : 3 ≤ i) (hi : i < 5) :
    z i = 1 ∨ z i = -1 := by
  have hp := ha.parity i hi
  have hb := ha.bound i hi
  rw [size_five hi,if_neg (not_lt.mpr hl)] at hp hb
  norm_num at hp hb
  have := le_abs_self (z i)
  have := neg_le_abs (z i)
  omega

theorem five_shape (hu : Obstruction.Signs 48 u) (ho : Obstruction.Order 48 u 7)
    (hr : Obstruction.Reads 5 48 1 u z) (ha : Obstruction.Allowed 5 48 1 3 z) :
    (z 3 = 1 ∨ z 3 = -1) ∧ z 4 = -z 3 ∧
      Obstruction.polynomial 5 z = C (z 3)*(X^3-X^4) ∧ Obstruction.column 5 z 1 = -z 3 := by
  have h0 := five_long hu ho hr ha (i := 0) (by decide)
  have h1 := five_long hu ho hr ha (i := 1) (by decide)
  have h2 := five_long hu ho hr ha (i := 2) (by decide)
  have hb := ha.balance
  norm_num [Finset.sum_range_succ,h0,h1,h2] at hb
  have h4 : z 4 = -z 3 := by linarith
  refine ⟨five_short ha (by decide) (by decide),h4,?_,?_⟩
  · norm_num [Obstruction.polynomial,Finset.sum_range_succ,h0,h1,h2,h4]
    ring
  · norm_num [Obstruction.column,Finset.sum_range_succ,h0,h1,h2,h4]
    ring

theorem simple_root (σ : ℤ) (hs : σ = 1 ∨ σ = -1) :
    let Q := (C σ * (X^3-X^4)).map (Int.castRingHom (ZMod 5))
    X-1 ∣ Q ∧ ¬(X-1)^2 ∣ Q := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let R : (ZMod 5)[X] := -C (σ:ZMod 5) * X^3
  have he : (C σ * (X^3-X^4)).map (Int.castRingHom (ZMod 5)) = (X-1) * R := by
    simp only [Polynomial.map_mul,map_C,Polynomial.map_sub,Polynomial.map_pow,map_X,
      Int.coe_castRingHom,R]
    ring
  dsimp only
  rw [he,pow_two]
  refine ⟨dvd_mul_right _ _,?_⟩
  have hn : (X-1:(ZMod 5)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ZMod 5)
  rw [mul_dvd_mul_iff_left hn,← C_1,dvd_iff_isRoot,IsRoot.def]
  simp only [R,eval_mul,eval_neg,eval_C,eval_pow,eval_X,one_pow,mul_one]
  rcases hs with rfl|rfl <;> decide

theorem no_seven (hu : Obstruction.Signs 48 u) : ¬ Obstruction.Order 48 u 7 := by
  intro ho
  obtain ⟨z,hr,ha⟩ := Obstruction.necessary (p := 5) (s := 1) (r := 3)
    (by decide) (by decide) (by decide) (by decide) hu ho
  obtain ⟨hs,_,_,he⟩ := five_shape hu ho hr ha
  have h := ha.vanish 1 (by decide)
  rw [he] at h
  omega

theorem no_seven_root (hu : Obstruction.Signs 48 u) : ¬ Obstruction.Order 48 u 7 := by
  intro ho
  obtain ⟨z,hr,ha⟩ := Obstruction.necessary (p := 5) (s := 1) (r := 3)
    (by decide) (by decide) (by decide) (by decide) hu ho
  obtain ⟨hs,_,hq,_⟩ := five_shape hu ho hr ha
  obtain ⟨w,hw,hd⟩ := grouped_order (p := 5) (by decide) (by decide) (by decide) hu ho
  have he : Obstruction.polynomial 5 w = Obstruction.polynomial 5 z := by
    refine sum_congr rfl fun j hj => ?_
    have hh := (hw j (mem_range.mp hj)).symm.trans (hr j (mem_range.mp hj))
    norm_num at hh
    rw [show w j = z j by omega]
  rw [he,hq] at hd
  exact (simple_root _ hs).2 ((pow_dvd_pow _ (by decide : 2 ≤ min (7-5+1) 5)).trans hd)

theorem no_seven_free : ¬ AtLeast 48 7 false := by
  rintro ⟨f,ho,_⟩
  exact no_seven (signs_signs f) ho

theorem maximum_fortyEight (r : Bool) :
    Exact 48 6 r ∧ ∀ k, AtLeast 48 k r → k ≤ 6 := by
  refine ⟨⟨fortyEight,order_fortyEight.1,fun _ => order_fortyEight.2⟩,?_⟩
  intro k hk
  by_contra! h
  exact no_seven_free (hk.free_weaken h)

theorem coarse_contrast (r : Bool) :
    Box 5 48 7 r (7/8) 0 ∧ ¬ AtLeast 48 7 r :=
  ⟨coarse_pass r,fun h => no_seven_free (h.free_weaken le_rfl)⟩

end
end Arithmetic.Examples
