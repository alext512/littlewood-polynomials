import SignReserve.Greedy

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {ι : Type} [DecidableEq ι] {L G : ℤ[X]} {d n : ℕ} {B : Finset ℕ}

/-- A layout computes every assignment, even if different labels have the same anchor. -/
structure Valid {r : ℕ} (V : ℕ → ZV r) (d n : ℕ) (B : Finset ℕ) (j : ι → ℕ)
    (l : List ι) (T : Layout ι) : Prop where
  sites : T.mask ⊆ range n
  apart : Disjoint T.mask B
  count : T.mask.card ≤ d*l.length
  emit : ∀ c : ι → ℤ, (∀ i ∈ l, Bit (c i)) →
    (∀ x ∈ T.mask, Bit (T.sign c x)) ∧
    ∑ x ∈ T.mask, T.sign c x • V x = ∑ i ∈ l.toFinset, c i • V (j i)

theorem install_spec (h : Signed L d) (g : GcdOf L d G) (j : ι → ℕ) (hj : ∀ i, j i < n)
    (l : List ι) (nd : l.Nodup) (room : 16*d^2*(d*l.length+B.card+1) ≤ n) :
    Valid (column G) d n B j l (install L.coeff d n B j l) := by
  induction l with
  | nil => exact ⟨empty_subset _,disjoint_empty_left _,by simp [install],
      fun _ _ => by simp [install]⟩
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    rw [List.length_cons] at room
    have le := Nat.mul_le_mul_left d (Nat.le_succ l.length)
    let T := install L.coeff d n B j l
    have prev : Valid (column G) d n B j l T :=
      ih nd ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right le _) _)).trans room)
    have size : (T.mask ∪ B).card ≤ d*(l.length+1)+B.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (prev.count.trans le) _)
    have need := (Nat.mul_le_mul_left _ (Nat.add_le_add_right size 1)).trans room
    obtain ⟨small,dis⟩ := pick_spec h need (j i)
    obtain ⟨u,v⟩ := disjoint_union_right.mp dis
    let t := pick L.coeff d n (j i) (T.mask ∪ B)
    let A := cover L.coeff d n (j i) t
    refine ⟨union_subset (sites_in L small (hj i)) prev.sites,disjoint_union_left.mpr
      ⟨v,prev.apart⟩,?_,fun c hc => ?_⟩
    · change (A ∪ T.mask).card ≤ d * (i :: l).length
      refine (card_union_le A T.mask).trans ?_
      rw [List.length_cons,Nat.mul_succ,add_comm]
      exact Nat.add_le_add prev.count (sites_card _ _ _ _ _)
    · have bit := hc i List.mem_cons_self
      obtain ⟨bits,eq⟩ := prev.emit c (fun k hk => hc k (List.mem_cons_of_mem _ hk))
      let F x := if x ∈ A then c i * paint L.coeff d n (j i) t x else T.sign c x
      have atA (x) (hx : x ∈ A) : F x = c i * paint L.coeff d n (j i) t x := if_pos hx
      have atT (x) (hx : x ∈ T.mask) : F x = T.sign c x :=
        if_neg fun ha => disjoint_left.mp u ha hx
      change (∀ x ∈ A ∪ T.mask, Bit (F x)) ∧
        ∑ x ∈ A ∪ T.mask, F x • column G x = ∑ k ∈ (i :: l).toFinset, c k • column G (j k)
      constructor
      · intro x hx
        rcases mem_union.mp hx with ha|ht
        · rw [atA x ha]
          exact bit.mul (paint_bit h ha)
        · rw [atT x ht]
          exact bits x ht
      · rw [sum_union u,List.toFinset_cons,sum_insert (by simpa using ni)]
        apply congrArg₂ (· + ·)
        · calc
            _ = ∑ x ∈ A, c i • paint L.coeff d n (j i) t x • column G x := by
              exact sum_congr rfl fun x hx => by rw [atA x hx,mul_smul]
            _ = _ := by rw [← Finset.smul_sum]; exact congrArg (c i • ·) (paint_eq h g small (j i))
        · exact (sum_congr rfl fun x hx => by rw [atT x hx]).trans eq

end
end SignReserve
