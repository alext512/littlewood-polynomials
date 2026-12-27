import XII.MixedLow

/-! Mixed and higher-base orders have no upper contributions from new prime bases. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open scoped ArithmeticFunction

variable {n k s t D P Q a x : ℕ}

theorem Pair.divisor (hp : Pair P Q) (hd : s ∣ P*Q) (he : s ≠ 1) (hs : ¬IsPrimePow s) :
    ∃ A B, Pair A B ∧ s = A*B := by
  obtain ⟨A,B,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  have ha' : A ≠ 1 := by
    intro ht
    rw [ht,one_mul] at he hs
    exact hs (hp.right.dvd hb he)
  have hb' : B ≠ 1 := by
    intro ht
    rw [ht,mul_one] at he hs
    exact hs (hp.left.dvd ha he)
  exact ⟨A,B,hp.divisors ha hb ha' hb',rfl⟩

theorem large_extension (_hs : 0 < s) (he : s ≠ 1) (hp : ¬IsPrimePow s)
    (_hx : 0 < x) (hu : 0 < raised n k (s*x)) :
    ∃ A B, Pair A B ∧ s*x = A*B ∧ raised n k (s*x) = 1 := by
  rcases list_cases hu with ht|⟨ht,_⟩|⟨P,Q,hh,ht,hm⟩
  · exact (he (Nat.eq_one_of_dvd_one (ht ▸ dvd_mul_right s x))).elim
  · exact (hp (ht.dvd (dvd_mul_right _ _) he)).elim
  refine ⟨P,Q,hh,ht,?_⟩
  rw [ht,raised_of_ne hh.ne,hh.copies_eq,if_pos hm]

theorem up_many (n k : ℕ) (hs : 0 < s) (he : s ≠ 1) (hp : ¬IsPrimePow s)
    (hu : ¬∃ P Q, Pair P Q ∧ s = P*Q) (D : ℕ) :
    upSum (raised n k) D s = 0 := by
  apply sum_eq_zero
  intro x hx
  rcases Nat.eq_zero_or_pos (raised n k (s*x)) with e|e
  · rw [e,Nat.cast_zero,mul_zero]
  obtain ⟨A,B,hh,ht,_⟩ := large_extension hs he hp (mem_Icc.mp hx).1 e
  exact False.elim (hu (hh.divisor ((dvd_mul_right _ _).trans (dvd_of_eq ht)) he hp))

theorem Pair.extension_base (hp : Pair P Q) (hx : IsPrimePow x)
    (hu : 0 < raised n k (P*Q*x)) :
    raised n k (P*Q*x) = 1 ∧ (x.minFac = P.minFac ∨ x.minFac = Q.minFac) := by
  obtain ⟨A,B,hh,ht,hv⟩ := large_extension (Nat.mul_pos hp.left.pos hp.right.pos)
    hp.ne hp.not_pp hx.pos hu
  refine ⟨hv,?_⟩
  have hd : P*Q ∣ A*B := (dvd_mul_right _ _).trans (dvd_of_eq ht)
  have hd' : x ∣ A*B := (dvd_mul_left _ _).trans (dvd_of_eq ht)
  rcases hh.dvd_pair hp hd with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hh.parts hx hd' with h|h
  · exact Or.inl ((pp_base hx hh.left h).trans (pp_base hp.left hh.left ha).symm)
  · exact Or.inr ((pp_base hx hh.right h).trans (pp_base hp.right hh.right hb).symm)
  · exact Or.inr ((pp_base hx hh.left h).trans (pp_base hp.right hh.left hb).symm)
  · exact Or.inl ((pp_base hx hh.right h).trans (pp_base hp.left hh.right ha).symm)

theorem Pair.up_bound (hp : Pair P Q) (n k : ℕ) (hd : 0 < D) :
    upSum (raised n k) D (P*Q) ≤ 2*Real.log D := by
  let S := Icc 1 D
  let g (p x : ℕ) : ℝ := if x.minFac = p then Λ x else 0
  have hg (p x : ℕ) : 0 ≤ g p x := by
    unfold g
    split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    exact le_rfl
  have hsum (p : ℕ) : ∑ x ∈ S, g p x ≤ Real.log D := by
    simpa only [mass,sum_filter,g] using mass_base_le_log hd
      (s:=S) (fun _ hx => (mem_Icc.mp hx).2) p
  have hle (x : ℕ) (_ : x ∈ S) :
      Λ x * (raised n k (P*Q*x):ℝ) ≤ g P.minFac x + g Q.minFac x := by
    by_cases hx : IsPrimePow x
    · rcases Nat.eq_zero_or_pos (raised n k (P*Q*x)) with e|e
      · rw [e,Nat.cast_zero,mul_zero]
        exact add_nonneg (hg _ _) (hg _ _)
      obtain ⟨he,hx'⟩ := hp.extension_base hx e
      rw [he,Nat.cast_one,mul_one]
      rcases hx' with h|h
      · exact le_add_of_le_of_nonneg (le_of_eq (if_pos h).symm) (hg _ _)
      exact le_add_of_nonneg_of_le (hg _ _) (le_of_eq (if_pos h).symm)
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hx,zero_mul]
    exact add_nonneg (hg _ _) (hg _ _)
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add (hsum _) (hsum _)

end
end XII
