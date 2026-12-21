import Sw.Wide
import Sw.EvenOpen

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

variable {w : Tag}

def Paired (n r : ℕ) (A : ℤ[X]) := C (4:ℤ) ∣ A-flipAt (n-1) r A

theorem Paired.change (z : Paired n r F) (e : C (4:ℤ) ∣ G-F) : Paired n r G := by
  obtain ⟨U,h⟩ := e
  have g : C (4:ℤ) ∣ flipAt (n-1) r (G-F) := by
    rw [h,flipAt,reflect_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [flipAt_sub] at g
  unfold Paired at *
  convert dvd_sub (dvd_add z (show C (4:ℤ) ∣ G-F from ⟨U,h⟩)) g using 1
  ring

theorem Wide.keep (h : Wide s w r F H) (hw : w ∈ s.flex) (ne : w ≠ v) (G : ℤ[X]) :
    Wide s w r (F-C 2*s.change r v*G) H := by
  refine ⟨h.len,h.peak,?_⟩
  rw [mul_sub,sub_right_comm]
  exact dvd_sub h.hit (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Frame.interfere hw ne r) _) _) _)


theorem Admitted.paired_set (a : Admitted s n r S) (z : SymCycle n r s.Q S)
    (I : Finset Tag) (sub : I ⊆ s.fresh) :
    ∃ F, Opened s n r S F ∧ Paired n r F ∧ ∀ v ∈ I, ∃ Y, Wide s v r F Y := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨F,g,e⟩ := a.symmetric z
    exact ⟨F,g,show Paired n r F by unfold Paired; rw [sub_eq_zero.mpr e]; exact dvd_zero _,by simp⟩
  | @insert v I h ih =>
    obtain ⟨F,f,c,done⟩ := ih (fun w hw => sub (mem_insert_of_mem hw))
    have hv := sub (mem_insert_self v I)
    obtain ⟨G,Y,len,hit⟩ := Frame.wide (mem_erase.mp hv).2 f.start
    have d : (C (2:ℤ)*G).natDegree < (idx v).totient := by
      refine natDegree_mul_le.trans_lt ?_
      rwa [natDegree_C,zero_add]
    refine ⟨_,f.step hv d a.fit,c.change ?_,?_⟩
    · refine ⟨-(s.change r v*G),?_⟩
      rw [show (4:ℤ)=2*2 from rfl,map_mul]
      ring
    intro w hw
    rcases mem_insert.mp hw with e|m
    · subst w;exact ⟨Y,hit⟩
    obtain ⟨H,old⟩ := done w m
    exact ⟨H,old.keep (v:=v) (mem_erase.mp (sub hw)).2 (fun e => h (e ▸ m)) (C 2*G)⟩

end
end Shortest.Frequency
