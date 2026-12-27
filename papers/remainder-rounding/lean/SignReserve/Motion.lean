import SignReserve.Tracks
import SignReserve.Gather

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d r q n j u : ℕ}

theorem current_spot (s : Scale d r q n) (hu : u < depth d q n) (hj : j < n) :
    ∃ p : Fin r → ℕ, (∀ i, p i < width d q n) ∧
      ∀ i, grid q u (lower d r q n u j) (p i) = path r q n j u i := by
  obtain ⟨le,small,_,_⟩ := s.transfer hu hj
  let a := lower d r q n u j
  let x := start r q n u j
  refine ⟨fun i => x+i.val-a,fun i => ?_,fun i => ?_⟩
  · have := i.isLt
    change x+i.val-a < width d q n
    unfold x a
    omega
  · change (a+(x+i.val-a))*q^u = (x+i.val)*q^u
    have e : a ≤ x := le
    rw [Nat.add_sub_of_le (e.trans (Nat.le_add_right _ _))]

theorem next_spot (s : Scale d r q n) (hu : u < depth d q n) (hj : j < n) :
    ∃ p : Fin r → ℕ, (∀ i, p i < width d q n) ∧
      ∀ i, grid q u (lower d r q n u j) (p i) = path r q n j (u+1) i := by
  obtain ⟨_,_,le,small⟩ := s.transfer hu hj
  let a := lower d r q n u j
  let y := start r q n (u+1) j
  refine ⟨fun i => (y+i.val)*q-a,fun i => ?_,fun i => ?_⟩
  · have ha : (y+i.val)*q < (y+r)*q :=
      Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left i.isLt _) s.prime.pos
    change (y+i.val)*q-a < width d q n
    have hb : (y+r)*q ≤ a+width d q n := small
    have hc : 0 < width d q n := (W_pos d).trans_le s.fits
    omega
  · change (a+((y+i.val)*q-a))*q^u = (y+i.val)*q^(u+1)
    have e : a ≤ y*q := le
    rw [Nat.add_sub_of_le (e.trans (Nat.mul_le_mul_right q (Nat.le_add_right y i.val))),
      pow_succ']
    ring

theorem step (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    (hu : u < depth d q n) (hj : j < n) (t : Track (column G) q n d j) :
    ∃ c : Fin (width d q n) → ℤ, (∀ k, |c k| ≤ (bound d (width d q n) : ℤ)) ∧
      ∑ k, c k • column G (grid q u (lower d G.natDegree q n u j) k) =
        packet t (u+1) - packet t u := by
  obtain ⟨p,hp,ep⟩ := current_spot s hu hj
  obtain ⟨b,hb,eb⟩ := next_spot s hu hj
  refine move_window g h s.prime s.large s.fits u _
    (ι:=Fin G.natDegree ⊕ Fin G.natDegree) ?_ (Sum.elim p b) ?_ _
    (Sum.elim (fun i => -t.z u i) (t.z (u+1))) (Sum.elim (t.e u) (fun i => -t.e (u+1) i))
    ?_ ?_ ?_
  · rw [Fintype.card_sum,Fintype.card_fin]
    nlinarith [s.size]
  · intro i
    cases i with
    | inl i => exact hp i
    | inr i => exact hb i
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ep,eb,neg_smul,sum_neg_distrib,
      packet,whole,sub_eq_neg_add]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ep,eb,neg_smul,sum_neg_distrib,
      ← sub_eq_add_neg,toR_sub]
    have eq := (t.exact u).trans (t.exact (u+1)).symm
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (toR (packet t u))]
    exact eq
  · intro i
    cases i with
    | inl i => exact t.short u i
    | inr i => simpa only [Sum.elim_inr,abs_neg] using t.short (u+1) i

end
end SignReserve
