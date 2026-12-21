import Sw.OneEntry

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r : ℕ} {F G H D R S : ℤ[X]} {v w : Tag} {s : Frame}

structure Opened (s : Frame) (n r : ℕ) (S A : ℤ[X]) : Prop where
  start : s.beginning r ∣ A
  odd : Parity n A
  len : A.natDegree < n
  endHit : phi s.Q ∣ S-A

theorem Frame.change_len (hv : v ∈ s.flex) (r : ℕ) :
    (s.change r v).natDegree ≤ r+2*s.U^2 :=
  (natDegree_le_of_dvd (Frame.change_dvd hv r) (s.complete_monic r).ne_zero).trans
    (s.degree r)

theorem Opened.step (h : Opened s n r S F) (hv : v ∈ s.fresh)
    (len : G.natDegree < (idx v).totient) (sz : r+2*s.U^2+s.U ≤ n) :
    Opened s n r S (F-C 2*s.change r v*G) := by
  obtain ⟨ne,a⟩ := mem_erase.mp hv
  have two : C (2:ℤ) ∣ C (2:ℤ)*s.change r v*G :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have g : s.beginning r ∣ C (2:ℤ)*s.change r v*G :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have q := Frame.interfere s.end_free ne.symm r
  rw [s.end_count,pow_one] at q
  refine ⟨dvd_sub h.start g,?_,?_,?_⟩
  · rw [Parity,sub_right_comm]
    exact dvd_sub h.odd two
  · refine lt_of_le_of_lt (natDegree_sub_le ..) (max_lt h.len ?_)
    have d := Frame.change_len a r
    have e := (Nat.totient_le (idx v)).trans (Frame.member.mp (mem_filter.mp a).1).2.1
    have u := natDegree_mul_le (p:=C (2:ℤ)) (q:=s.change r v)
    rw [natDegree_C,zero_add] at u
    exact natDegree_mul_le.trans_lt (by omega)
  · rw [show S-(F-C 2*s.change r v*G) = S-F+C 2*s.change r v*G by ring]
    exact dvd_add h.endHit (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right q _) _)

theorem Entry.keep (h : Entry s w r F H) (hw : w ∈ s.flex) (ne : w ≠ v) (G : ℤ[X]) :
    Entry s w r (F-C 2*s.change r v*G) H := by
  refine ⟨h.len,h.peak,?_⟩
  rw [mul_sub,sub_right_comm]
  exact dvd_sub h.hit (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Frame.interfere hw ne r) _) _) _)

theorem Admitted.round_set (a : Admitted s n r S) (I : Finset Tag) (sub : I ⊆ s.fresh) :
    ∃ F, Opened s n r S F ∧ ∀ v ∈ I, ∃ Y, Entry s v r F Y := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨F,g,len,p,q⟩ := a.odd
    exact ⟨F,⟨g,p,len,(cyclotomic.dvd_X_pow_sub_one s.Q ℤ).trans q⟩,by simp⟩
  | @insert v I h ih =>
    obtain ⟨F,f,done⟩ := ih (fun w hw => sub (mem_insert_of_mem hw))
    have hv := sub (mem_insert_self v I)
    obtain ⟨G,Y,len,hit⟩ := Frame.correct (mem_erase.mp hv).2 f.start
    refine ⟨_,f.step hv len a.fit,?_⟩
    intro w hw
    rcases mem_insert.mp hw with e|m
    · subst w; exact ⟨Y,hit⟩
    obtain ⟨H,old⟩ := done w m
    exact ⟨H,old.keep (v:=v) (mem_erase.mp (sub hw)).2 (fun e => h (e ▸ m)) G⟩

theorem Admitted.rounded (a : Admitted s n r S) :
    ∃ F, Opened s n r S F ∧ ∀ v ∈ s.fresh, ∃ Y, Entry s v r F Y :=
  a.round_set _ (Subset.refl _)

end
end Shortest.Frequency
