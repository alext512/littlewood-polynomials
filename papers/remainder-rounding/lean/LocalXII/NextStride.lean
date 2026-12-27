import LocalXII.Positions

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

variable {S : Finset Batch} {P : Batch → ℕ} {a : Anchor} {b : Batch} {r t : ℕ}

theorem fit (S : Finset Batch) (P : Batch → ℕ) (a : Anchor) (r : ℕ) :
    ∃ t, r < t ∧ t ≤ r+span ∧ free (busy S P) a t := by
  let B := busy S P
  let R := Ioc r (r+span)
  by_contra! h
  have hit : ∀ t : ↥R, ∃ i : Fin 11, center a t.val i ∈ B := by
    intro t
    obtain ⟨l,u⟩ := mem_Ioc.mp t.property
    have e := h _ l u
    unfold free at e
    simpa [B] using e
  choose i hi using hit
  let selector (t : ↥R) : Fin 11 × ↥B := (i t,⟨center a t.val (i t),hi t⟩)
  have inj : Function.Injective selector := by
    intro v w e
    have q : i v = i w := congrArg Prod.fst e
    have g : center a v.val (i v) = center a w.val (i w) :=
      congrArg (fun p : Fin 11 × ↥B => p.2.val) e
    rw [q] at g
    exact Subtype.ext (unique_stride a _ g)
  have low := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at low
  have upper : B.card ≤ 3906*11 := busy_bound _ _
  unfold R span at low
  rw [Nat.card_Ioc] at low
  omega

structure First (S : Finset Batch) (P : Batch → ℕ) (r : ℕ) (a : Anchor) (t : ℕ) : Prop where
  advances : r < t
  cutoff : t ≤ r+span
  avoids : free (busy S P) a t
  skips : ∀ v, r < v → v < t → ¬free (busy S P) a v

theorem next_free (S : Finset Batch) (P : Batch → ℕ) (r : ℕ) (a : Anchor) :
    ∃ t, First S P r a t := by
  let h := fit S P a r
  obtain ⟨l,u,f⟩ := Nat.find_spec h
  exact ⟨Nat.find h,l,u,f,fun v p q clear =>
    Nat.find_min h q ⟨p,q.le.trans u,clear⟩⟩

structure Good (S : Finset Batch) (P : Batch → ℕ) (r : ℕ) : Prop where
  bound : ∀ a ∈ S, 0 < P a ∧ P a ≤ r
  inj : ∀ u v : Item, u.1 ∈ S → v.1 ∈ S → spot P u = spot P v → u = v
  budget : r ≤ S.card*span

theorem away (fresh : b ∉ S) (first : First S P r b.1 t)
    {u v : Item} (l : u.1 = b) (p : v.1 ∈ S) :
    spot (Function.update P b t) u ≠ spot (Function.update P b t) v := by
  have ne : v.1 ≠ b := by rintro q; exact fresh (q ▸ p)
  unfold spot
  rw [l,Function.update_self,Function.update_of_ne ne]
  intro eq
  apply first.avoids u.2
  exact mem_image.mpr ⟨v,mem_product.mpr ⟨p,mem_univ _⟩,eq.symm⟩

theorem augment (e : Good S P r) (fresh : b ∉ S) (first : First S P r b.1 t) :
    Good (insert b S) (Function.update P b t) t := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with q|p
    · rw [q,Function.update_self]
      exact ⟨Nat.zero_lt_of_lt first.advances,le_rfl⟩
    · have ne : j ≠ b := by rintro q; exact fresh (q ▸ p)
      rw [Function.update_of_ne ne]
      exact ⟨(e.bound j p).1,(e.bound j p).2.trans first.advances.le⟩
  · intro u v l z eq
    rcases mem_insert.mp l with q|w <;> rcases mem_insert.mp z with p|x
    · unfold spot at eq
      rw [q,p,Function.update_self] at eq
      exact Prod.ext (q.trans p.symm)
        (unique_in b.1 (Nat.zero_lt_of_lt first.advances) eq)
    · exact (away fresh first q x eq).elim
    · exact (away fresh first p w eq.symm).elim
    · apply e.inj _ _ w x
      have u₀ : u.1 ≠ b := by rintro h; exact fresh (h ▸ w)
      have v₀ : v.1 ≠ b := by rintro h; exact fresh (h ▸ x)
      rwa [spot,spot,Function.update_of_ne u₀,Function.update_of_ne v₀] at eq
  · rw [card_insert_of_not_mem fresh,Nat.succ_mul]
    exact first.cutoff.trans (Nat.add_le_add_right e.budget _)

end Tracks

end Demo

end
end LocalXII
