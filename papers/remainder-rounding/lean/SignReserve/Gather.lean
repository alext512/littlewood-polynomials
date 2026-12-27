import SignReserve.Grid

namespace SignReserve
open Finset
noncomputable section

/-- Collect repeated occurrences of a site before rounding. -/
def gather {ι R : Type} [Fintype ι] [AddCommMonoid R] (p : ι → ℕ) (c : ι → R) (k : ℕ) :=
  ∑ i, if p i = k then c i else 0

theorem gather_sum {ι R E : Type} [Fintype ι] [Ring R] [AddCommGroup E] [Module R E]
    {w : ℕ} (p : ι → ℕ) (c : ι → R) (V : ℕ → E) (hw : ∀ i, p i < w) :
    ∑ k ∈ range w, gather p c k • V k = ∑ i, c i • V (p i) := by
  simp only [gather,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_smul,hw i]

theorem gather_bound {ι : Type} [Fintype ι] {d : ℕ}
    (p : ι → ℕ) (c : ι → ℝ) (size : Fintype.card ι ≤ (d+1)^2) (small : ∀ i, |c i| ≤ 2*(d:ℝ))
    (k : ℕ) : |gather p c k| ≤ (slack d : ℝ) := by
  unfold gather
  have count : (Fintype.card ι : ℝ) ≤ ((d:ℝ)+1)^2 := by exact_mod_cast size
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, 2*(d:ℝ) := by
      apply sum_le_sum
      intro i _
      split
      · exact small _
      · rw [abs_zero]; positivity
    _ ≤ (slack d : ℝ) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 2*(d:ℝ))).trans
      unfold slack
      push_cast
      nlinarith [show 0 ≤ (d:ℝ)^3 by positivity]

variable {L G : Polynomial ℤ} {d q w : ℕ}

/-- An integral sum of terms in one short window with a second, small real sum
on the same indexed sites. The index map may collide. -/
theorem move_window (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (big : d < q) (large : W d ≤ w) (u a : ℕ)
    {ι : Type} [Fintype ι] (size : Fintype.card ι ≤ (d+1)^2)
    (p : ι → ℕ) (pos : ∀ i, p i < w)
    (x : ZV G.natDegree) (z : ι → ℤ) (e : ι → ℝ)
    (ez : ∑ i, z i • column G (grid q u a (p i)) = x)
    (ee : ∑ i, e i • realCol (column G) (grid q u a (p i)) = toR x)
    (small : ∀ i, |e i| ≤ 2*(d:ℝ)) :
    ∃ c : Fin w → ℤ, (∀ i, |c i| ≤ (bound d w : ℤ)) ∧
        ∑ i : Fin w, c i • column G (grid q u a i) = x := by
  obtain ⟨c,b,eq⟩ := grid_round large g h hq big u a x
    ⟨gather p z, (gather_sum p z (fun k => column G (grid q u a k)) pos).trans ez⟩
    ⟨gather p e, fun i _ => gather_bound p e size small i,
      (gather_sum p e (fun k => realCol (column G) (grid q u a k)) pos).trans ee⟩
  rw [← Fin.sum_univ_eq_sum_range] at eq
  exact ⟨fun i => c i, fun i => b i i.isLt, eq⟩

end
end SignReserve
