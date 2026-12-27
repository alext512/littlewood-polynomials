import SignReserve.Detect
import SignReserve.Ask

namespace SignReserve
open Finset Polynomial

/-- At most d+1 degree questions. The sentinel also defines a total answer
on inputs outside the theorem. -/
def discover (Q : Query) (f : ℕ → ℤ) (d : ℕ) :=
  (insert d ((range (d+1)).filter (fun t => hasDegree Q f d t))).min'
    ⟨d,mem_insert_self ..⟩

/-- Pad an actual list of d+1 supplied coefficients by zero. -/
def inputRow {d : ℕ} (a : Fin (d+1) → ℤ) (i : ℕ) :=
  if hi : i < d+1 then a ⟨i,hi⟩ else 0

def data (L : ℤ[X]) (d : ℕ) (i : Fin (d+1)) := L.coeff i.val

variable {L G : ℤ[X]} {d t q : ℕ} {Q : Query} {D : DetZ}

theorem inputRow_eq (h : Signed L d) : inputRow (data L d) = L.coeff := by
  ext i
  rw [inputRow]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by rw [h.degree]; omega)).symm

theorem discover_exact (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (cq : ExactQuery Q) : discover Q L.coeff d = G.natDegree := by
  have cap := (g.rank h).2
  apply Nat.le_antisymm
  · refine min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩))
    exact (cq _ _ _ _ _).mpr (monic_possible h g)
  · apply le_min'
    intro t ht
    rcases mem_insert.mp ht with rfl|e
    · exact cap
    exact design_lower h g pr lo ((cq _ _ _ _ _).mp (mem_filter.mp e).2)

theorem low_exact (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (cq : ExactQuery Q) (cd : ExactDet D) :
    recoverLow Q D L.coeff d G.natDegree = fun i => G.coeff i.val := by
  funext i
  have spec := solve_spec cq cd (check_all d _) (monic_possible h g)
  have e := design_low h g pr lo spec.1 i
  rw [recoverLow,← Rat.floor_cast (α:=ℝ),e,← Int.cast_neg,Int.floor_intCast,neg_neg]

def designWidth (d : ℕ) := loss d (W d) + d

theorem design_budget (Q : Query) (h : Signed L d) (ht : t ≤ d) :
    Budget Q ∅ (design L.coeff d t) (unitAt (W d) t) (checkKeys d t)
      (designWidth d) (W d) 0 := by
  have le : loss d (W d)+t ≤ designWidth d := Nat.add_le_add_left ht _
  have unit (i : ℕ) (j : Fin (W d)) : |unitAt (W d) i j| ≤ 2^0 := by
    unfold unitAt
    split <;> simp
  refine ask_budget _ _ _ ?_ ?_ ((check_size d t).trans_le le) ?_ (unit t)
  · rw [Fintype.card_sum,stencil_card,Fintype.card_fin]; exact le
  · exact (Fintype.card_fin _).le
  · rintro (i|i) j
    · rw [design,pow_zero]
      exact_mod_cast shift_small h i j
    · exact unit i j

end SignReserve
