import SignReserve.Extreme

namespace SignReserve
open Finset
noncomputable section

/-- All nearest-sign choices are allowed at zero. -/
theorem nearest_iff {x : ℝ} {a : ℤ} (h : |x| ≤ 1) (sg : Bit a) :
    |x-(a:ℝ)| ≤ 1 ↔ (x < 0 → a = -1) ∧ (0 < x → a = 1) := by
  obtain ⟨neg,pos⟩ := abs_le.mp h
  rcases sg with rfl|rfl <;> norm_num [abs_le] <;> intro _ <;> linarith

variable {r n : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r} {f : ℕ → ℝ}
    {a v : ZV r} {p e : ℕ → ℤ}

theorem tied_light (sub : S ⊆ range n) (cap : ∀ i ∈ S, |f i| ≤ 1)
    (rep : ∑ i ∈ S, f i • realCol V i = toR a) (few : (interior S f).card ≤ r)
    (sg : ∀ i ∈ S, Bit (e i)) (close : ∀ i ∈ S, |f i-(e i:ℝ)| ≤ 1)
    (even : a - ∑ i ∈ S, e i • V i = (2:ℤ) • v) : Light V n v := by
  refine half_light sub (fun i => f i - (e i:ℝ)) ?_ ?_
  · have cost (i) (hi : i ∈ S) : |f i - (e i:ℝ)| ≤ if |f i| < 1 then 1 else 0 := by
      split
      · exact close i hi
      next no =>
        have abs := (cap i hi).antisymm (le_of_not_gt no)
        have d := close i hi
        have split : f i = 1 ∨ f i = -1 := by
          rcases le_total 0 (f i) with pos|neg
          · exact Or.inl ((abs_of_nonneg pos).symm.trans abs)
          · exact Or.inr (by rw [abs_of_nonpos neg] at abs; linarith)
        rcases split with h|h <;> rcases sg i hi with a|a <;> rw [h,a] at d ⊢ <;> norm_num at d ⊢
    apply (sum_le_sum cost).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast few
  · rw [← even,toR_sub,toR_sum]
    simp only [sub_smul,sum_sub_distrib,rep,toR_smul]
    rfl

/-- Keep any selected nearest signs on a vertex. The residual certificate
also specifies the actual half-discrepancy on the original interval. -/
theorem Universal.vertex (u : Universal V n S)
    (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn V n a)
    (cap : ∀ i ∈ range n \ (S ∪ B), |f i| ≤ 1)
    (rep : ∑ i ∈ range n \ (S ∪ B), f i • realCol V i = toR (a - ∑ i ∈ B, p i • V i))
    (vertex : Extreme V (range n \ (S ∪ B)) f)
    (sg : ∀ i ∈ range n \ (S ∪ B), Bit (e i))
    (close : ∀ i ∈ range n \ (S ∪ B), |f i-(e i:ℝ)| ≤ 1) :
    ∃ v, (a - ∑ i ∈ B, p i • V i) - ∑ i ∈ range n \ (S ∪ B), e i • V i = (2:ℤ) • v ∧
      Light V n v ∧ Keeps V n B S p e a := by
  obtain ⟨v,eq⟩ := u.integral ss bs dis bits sg odd
  have sm := tied_light sdiff_subset cap rep (vertex.sparse cap) sg close eq
  exact ⟨v,eq,sm,u.correct ss bs dis bits sg eq sm⟩

end
end SignReserve
