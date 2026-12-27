import SignReserve.LPInner

namespace SignReserve
open Finset Polynomial

/-- At candidate degree t, ask whether the fitting shifts span a monic
polynomial of degree t. Variables on the right are the negated lower coefficients. -/
abbrev Candidate (d t : ℕ) := Stencil d (W d) ⊕ Fin t

def unitAt (w t : ℕ) (j : Fin w) : ℤ := if t = j.val then 1 else 0

def design (f : ℕ → ℤ) (d t : ℕ) : Candidate d t → ZV (W d)
  | .inl i => stencil f d (W d) i
  | .inr i => unitAt (W d) i.val

def hasDegree (Q : Query) (f : ℕ → ℤ) (d t : ℕ) :=
  Q _ _ ∅ (design f d t) (unitAt (W d) t)

def checkKeys (d t : ℕ) : List (Candidate d t) :=
  (((none :: (List.finRange (d+1)).map some) ×ˢ List.finRange (W d)).map Sum.inl) ++
    ((List.finRange t).map Sum.inr)

theorem check_all (d t : ℕ) (i : Candidate d t) : i ∈ checkKeys d t := by
  rcases i with ⟨i,j⟩|j
  · cases i <;> simp [checkKeys]
  · simp [checkKeys]

theorem check_size (d t : ℕ) : (checkKeys d t).length = loss d (W d) + t := by
  simp [checkKeys,List.length_product,loss]
  ring

def recoverLow (Q : Query) (D : DetZ) (f : ℕ → ℤ) (d t : ℕ) (i : Fin t) : ℤ :=
  -⌊solve Q D ∅ (design f d t) (unitAt (W d) t) (checkKeys d t) (.inr i)⌋

noncomputable section

variable {L G : ℤ[X]} {d t : ℕ}

theorem unitAt_cast (w t : ℕ) (j : Fin w) :
    (unitAt w t j : ℝ) = if t = j.val then 1 else 0 := by
  simp [unitAt]

theorem design_read (f : ℕ → ℤ) (d t : ℕ) (z : Candidate d t → ℝ) (j : Fin (W d)) :
    productRow (design f d t) z j =
      (∑ i, z (.inl i) * (stencil f d (W d) i j : ℝ)) +
        if hj : j.val < t then z (.inr ⟨j.val,hj⟩) else 0 := by
  rw [productRow,Fintype.sum_sum_type]
  simp only [design,unitAt_cast,mul_ite,mul_one,mul_zero]
  congr 1
  by_cases hj : j.val < t
  · rw [dif_pos hj]
    rw [sum_eq_single (⟨j.val,hj⟩ : Fin t)]
    · simp
    · exact fun i _ ne => if_neg (fun e => ne (Fin.ext e))
    · simp
  · rw [dif_neg hj]
    exact sum_eq_zero fun i _ => if_neg (by omega)

theorem rank_fits (h : Signed L d) (g : GcdOf L d G) : G.natDegree < W d :=
  lt_of_le_of_lt (g.rank h).2 (by unfold W; nlinarith)

theorem monic_possible (h : Signed L d) (g : GcdOf L d G) :
    ∃ z, Mixed ∅ (design L.coeff d G.natDegree) (unitAt (W d) G.natDegree) z := by
  have fit : (lifts ℝ G).natDegree < W d := by rw [lift_degree]; exact rank_fits h g
  obtain ⟨u,eu⟩ := stencil_span le_rfl h g fit dvd_rfl
  let z : Candidate d G.natDegree → ℝ :=
    Sum.elim u (fun i => -(G.coeff i.val : ℝ))
  refine ⟨z,by simp [Within],fun j => ?_⟩
  rw [design_read,unitAt_cast]
  simp only [z,Sum.elim_inl,Sum.elim_inr,eu,lift_coeff]
  by_cases lt : j.val < G.natDegree
  · rw [dif_pos lt,if_neg (by omega),add_neg_cancel]
  rw [dif_neg lt,add_zero]
  by_cases e : G.natDegree = j.val
  · rw [if_pos e,← e,g.monic.coeff_natDegree,Int.cast_one]
  · rw [if_neg e,coeff_eq_zero_of_natDegree_lt (by omega),Int.cast_zero]

end
end SignReserve
