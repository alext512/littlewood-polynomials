import Sw.Nudge

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry Reflection

variable {m n k i r G : ℕ} {s : Frame} {E : Finset ℕ}
    {w : Seq ℝ} {A S : ℤ[X]} {u f : Word}

def Consistent (n r : ℕ) (E : Finset ℕ) (u : Word) : Prop :=
  ∀ i ∈ E, turn n i ∈ E → u (turn n i) = (-1)^r*u i

def Follows (E : Finset ℕ) (u f : Word) : Prop := ∀ i ∈ E, f i = u i

theorem Requests.close (p : Requests n E u) (c : Consistent n r E u) :
    ∃ B : Finset ℕ, ∃ v : Word, B ⊆ range n ∧ 2^299*B.card ≤ n ∧
      (∀ i ∈ B, v i = 1 ∨ v i = -1) ∧ E ⊆ B ∧ Follows E u v ∧
      ∀ i ∈ B, turn n i ∈ B ∧ v (turn n i) = (-1)^r*v i := by
  let B := E ∪ E.image (turn n)
  let v : Word := fun i => if i ∈ E then u i else (-1)^r*u (turn n i)
  have incl : E ⊆ B := subset_union_left
  have up : Follows E u v := fun i h => if_pos h
  have into (i : ℕ) (h : i ∈ E) : turn n i ∈ B :=
    mem_union_right _ (mem_image_of_mem _ h)
  have first (i : ℕ) (h : i ∈ E) : v (turn n i) = (-1)^r*v i := by
    rw [up i h]
    by_cases b : turn n i ∈ E
    · rw [up _ b,c i h b]
    rw [show v (turn n i) = (-1)^r*u (turn n (turn n i)) from if_neg b,
      turn_turn (mem_range.mp (p.within h))]
  refine ⟨B,v,?_,?_,?_,incl,up,?_⟩
  · intro j hj
    rcases mem_union.mp hj with t|t
    · exact p.within t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (turn_lt (mem_range.mp (p.within hi)))
  · have x : B.card ≤ E.card + E.card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have := p.few
    omega
  · intro j hj
    rcases mem_union.mp hj with t|t
    · rw [up j t]; exact p.signs _ t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    rw [first _ hi,up i hi]
    rcases sign_cases r with a|a <;> rcases p.signs _ hi with b|b <;> norm_num [a,b]
  intro j hj
  rcases mem_union.mp hj with t|t
  · exact ⟨into j t,first j t⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp t
  rw [turn_turn (mem_range.mp (p.within hi)),first _ hi]
  refine ⟨incl hi,?_⟩
  rcases sign_cases r with a|a <;> simp [a]

theorem follow {z : Seq ℝ} {B : Finset ℕ} {v : Word}
    (p : Requests n E u) (inc : E ⊆ B) (ok : Follows E u v)
    (b : ∀ i ∈ B, z i = v i)
    (fixed : ∀ i < n, |z i|=1 → (f i:ℝ)=z i) : Follows E u f := by
  intro i hi
  have h : z i = u i := by rw [b _ (inc hi),ok _ hi]
  have y := fixed i (mem_range.mp (p.within hi)) (by rw [h,real_sign p.signs hi])
  exact_mod_cast y.trans h

theorem Ready.choose (h : Ready s r n S A w)
    (size : 2^115 ≤ n) (t : r+1+4*s.U^2 ≤ 2^55)
    (b : Survey s (r+1) n G) (l : s.Q ≤ 2^25) (p : Requests n E u) :
    ∃ f, Signs n f ∧ Exact n r f ∧ X^s.Q-1 ∣ S - poly n f ∧ Follows E u f := by
  have j := p.few
  obtain ⟨_,a,v,fixed,_⟩ := h.move size t p.within (by omega) p.signs
  obtain ⟨f,sg,ord,fl,wf⟩ := h.force b l a v
  exact ⟨f,sg,ord,fl,follow p (Subset.refl _) (fun _ _ => rfl) fixed wf⟩

theorem Ready.choose_flip (h : Ready s r n S A w)
    (size : 2^115 ≤ n) (t : r+1+4*s.U^2 ≤ 2^55)
    (b : Survey s (r+1) n G) (l : s.Q ≤ 2^25)
    (even : Even n) (sym : SymCycle n r s.Q S) (pair : Paired n r A)
    (p : Requests n E u) (c : Consistent n r E u) :
    ∃ f, Signs n f ∧ Exact n r f ∧ X^s.Q-1 ∣ S - poly n f ∧
      Prescribed n r f ∧ Follows E u f := by
  obtain ⟨m,rfl⟩ := even
  obtain ⟨B,v,le,j,yes,inc,ok,fixed⟩ := p.close c
  obtain ⟨z,a,av,hit,only⟩ := h.move size t le j yes
  obtain ⟨f,sg,ord,fl,sp,wf⟩ := h.reflect_force sym pair b l a av (by
    intro i hi he
    have e := (only i hi).mp he
    obtain ⟨ib,tb⟩ := fixed i e
    rw [hit _ ib,hit _ e,tb,Int.cast_mul])
  exact ⟨f,sg,ord,fl,sp,follow p inc ok hit wf⟩

end
end Shortest.Frequency
