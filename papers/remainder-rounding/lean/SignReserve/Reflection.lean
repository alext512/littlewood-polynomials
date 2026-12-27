import SignReserve.Main

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Two unequal signs on one reflected pair and two equal signs on a disjoint pair. -/
theorem neither {L G : ℤ[X]} {d n q : ℕ} (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d)
    (long : 16*d^2*(J d q n + 4 + 1) ≤ n)
    {a : ZV G.natDegree} (odd : OddOn (column G) n a)
    (full : Box (column G) (range n) (1-8*(d:ℝ)^2*(J d q n+8)/n) (toR a)) :
    ∃ f : ℕ → ℤ, (∀ i < n, Bit (f i)) ∧ ∑ i ∈ range n, f i • column G i = a ∧
      (¬∀ i < n, f i = f (n-1-i)) ∧ (¬∀ i < n, f i = -f (n-1-i)) := by
  have large : 4 ≤ n := by
    have := (Nat.le_mul_of_pos_left _ (by have := h.pos; positivity : 0 < 16*d^2)).trans long
    omega
  let B : Finset ℕ := {0,1,n-2,n-1}
  have sub : B ⊆ range n := by
    intro i hi
    simp only [B,mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have size : B.card = 4 := by
    unfold B
    rw [card_insert_of_not_mem (by simp; omega),card_insert_of_not_mem (by simp; omega),
      card_insert_of_not_mem (by simp; omega),card_singleton]
  let p (i : ℕ) : ℤ := if i = 1 then -1 else 1
  have bits (i) (_ : i ∈ B) : Bit (p i) := by
    unfold p
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨_,w⟩ := erasures h g pr lo hi sub (by rw [size]; exact long)
  obtain ⟨f,sg,eq,sum⟩ := w.full bits odd (by rw [size,allowance]; norm_num; exact full)
  have f0 : f 0 = 1 := (eq 0 (by simp [B])).trans (by simp [p])
  have f1 : f 1 = -1 := (eq 1 (by simp [B])).trans (by simp [p])
  have f2 : f (n-2) = 1 := (eq (n-2) (by simp [B])).trans (if_neg (by omega))
  have f3 : f (n-1) = 1 := (eq (n-1) (by simp [B])).trans (if_neg (by omega))
  refine ⟨f,fun i hi => sg i (mem_range.mpr hi),sum,fun same => ?_,fun opposite => ?_⟩
  · have := same 1 (by omega)
    rw [show n-1-1 = n-2 by omega] at this
    omega
  · have := opposite 0 (by omega)
    rw [Nat.sub_zero] at this
    omega

end
end SignReserve
