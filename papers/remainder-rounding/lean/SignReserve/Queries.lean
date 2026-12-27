import SignReserve.LPInner
import SignReserve.LPOuter
import SignReserve.RecoveryBits
import SignReserve.Certified

namespace SignReserve
open Finset Polynomial
noncomputable section

def outsideQuestions {r : ℕ} (Q : Query) (V : ℕ → ZV r) (S : Finset ℕ) (x : ZV r) :=
  queryList Q univ (fun i : ↥S => restrictTo V S i) x (outerKeys S)

def insideQuestions {d w : ℕ} (Q : Query) (A : Stencil d w → ZV w) (x : ZV w) (b : ℕ) :=
  queryList Q (boundedRows _ w) (augmented A b) x (innerKeys d w)

variable {L G : ℤ[X]} {d n q j u : ℕ} {S : Finset ℕ}
    {D : DetFn G.natDegree} {P : InnerFn d q n} {x : ZV G.natDegree}

theorem outside_budget (g : GcdOf L d G) (h : Signed L d) (Q : Query)
    (sub : S ⊆ range n) (cap : ∀ i, |x i| ≤ 2^rhsBits d n) :
    Budget Q univ (fun i : ↥S => restrictTo (column G) S i) x
      (outerKeys S) n d (rhsBits d n) := by
  have num := (card_le_card sub).trans_eq (card_range n)
  refine ask_budget _ _ _ (by rw [Fintype.card_coe]; exact num)
    (by rw [Fintype.card_fin]; exact (g.rank h).2) ((outer_size S).trans_le num) ?_ cap
  intro i j
  rw [restrictTo,if_pos i.property]
  exact col_cap g h (mem_range.mp (sub i.property)) j

theorem QuerySize.inside_budget (Q : Query) (ok : QuerySize L G d n q D P u j x) :
    let w := width d q n
    Budget Q (boundedRows _ w) (augmented (stencil L.coeff d w) (bound d w))
      (baseline D (column G) q u j w x) (innerKeys d w) (n+n) n (lpBits d n) := by
  intro w
  obtain ⟨_,cap,unit,boundle,wle,count,_⟩ := ok
  have dim := Nat.add_le_add count wle
  refine ask_budget _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_sum,Fintype.card_fin]
    exact dim
  · rw [Fintype.card_fin]
    exact wle
  · rw [inner_size,← stencil_card]
    exact dim
  · rintro (i|i) l
    · exact (unit i l).trans (one_le_pow₀ (by decide))
    · simp only [augmented]
      split
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        exact (Int.ofNat_le.mpr boundle).trans (nat_lp d n)
      · rw [abs_zero]
        positivity
  · exact fun i => (cap i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _))

/-- If each array is tabulated once, the entire algorithm makes at most this
many feasibility queries. Each inner array is indexed by a scale and a track. -/
theorem query_count {r : ℕ} (s : Scale d r q n) (Q : Query)
    (V : ℕ → ZV r) (S : Finset ℕ) (xx : ZV r)
    (R : Stencil d (width d q n) → ZV (width d q n))
    (z : Fin (depth d q n+1) → Option (Fin r) → ZV (width d q n)) (b : ℕ)
    (out : Budget Q univ (fun i : ↥S => restrictTo V S i) xx (outerKeys S) n d (rhsBits d n))
    (ins : ∀ u i, Budget Q (boundedRows _ _) (augmented R b)
      (z u i) (innerKeys d (width d q n)) (n+n) n (lpBits d n)) :
    (outsideQuestions Q V S xx).length +
      (∑ u, ∑ i, (insideQuestions Q R (z u i) b).length) ≤
      2*n+(n+1)*((d+1)*(2*(n+n))) := by
  refine Nat.add_le_add out.2.2.1 ?_
  apply le_trans (sum_le_sum (g:=fun _ => ∑ _ : Option (Fin r), 2*(n+n))
    fun u _ => sum_le_sum fun i _ => (ins u i).2.2.1)
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul (Nat.succ_le_succ (s.deep.trans (Nat.log_le_self _ _)))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ s.size))

end
end SignReserve
