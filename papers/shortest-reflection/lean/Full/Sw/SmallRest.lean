import Sw.SmallStart

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {S : ℤ[X]}

theorem round_others (a : Admitted s n r S) (start : Opened s n r S A) (p : Paired n r A)
    (ok : w ∈ s.flex) (I : Finset Tag) (sub : I ⊆ s.fresh) (ne : w ∉ I) :
    ∃ F, Opened s n r S F ∧ Paired n r F ∧ factor w ^ s.count w ∣ F-A ∧
        ∀ v ∈ I, ∃ Y, Wide s v r F Y := by
  induction I using Finset.induction_on with
  | empty => exact ⟨_,start,p,by rw [sub_self]; apply dvd_zero,by simp⟩
  | @insert v I h ih =>
    obtain ⟨F,f,c,t,done⟩ := ih (fun w hw => sub (mem_insert_of_mem hw))
      (fun he => ne (mem_insert_of_mem he))
    have hv := sub (mem_insert_self v I)
    obtain ⟨G,Y,len,hit⟩ := Frame.wide (mem_erase.mp hv).2 f.start
    have d : (C (2:ℤ)*G).natDegree < (idx v).totient := by
      refine natDegree_mul_le.trans_lt ?_
      rwa [natDegree_C,zero_add]
    refine ⟨_,f.step hv d a.fit,c.change ?_,?_,?_⟩
    · refine ⟨-(s.change r v*G),?_⟩
      rw [show (4:ℤ)=2*2 from rfl,map_mul]
      ring
    · have dd := Frame.interfere ok (show w ≠ v from fun x => ne (x ▸ mem_insert_self v I)) r
      rw [sub_right_comm]
      exact dvd_sub t (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dd _) _)
    intro w hw
    rcases mem_insert.mp hw with e|m
    · subst w;exact ⟨Y,hit⟩
    obtain ⟨H,old⟩ := done w m
    exact ⟨H,old.keep (v:=v) (mem_erase.mp (sub hw)).2 (fun e => h (e ▸ m)) (C 2*G)⟩

theorem is_primary {j : ℕ} (u : j ≤ s.m) : tag s.P j ∈ s.flex :=
  mem_filter.mpr ⟨s.primary_member u,.inl rfl⟩

theorem before_last {j : ℕ} (u : j < s.m) : tag s.P j ∈ s.fresh :=
  mem_erase.mpr ⟨fun h => u.ne (congrArg Prod.snd h),is_primary u.le⟩

theorem quad_count : frame3.count (tag frame3.P 6) = 3 :=
  frame3.first_count (by decide : 6 ≤ frame3.m)

def unpaid := frame3.fresh.erase (tag frame3.P 6)

structure Rounded (n : ℕ) (F : ℤ[X]) : Prop where
  left : Opened frame3 n H main F
  paired : Paired n H F
  jet : ∃ U, phi m^3 ∣ F - P*U ∧ ∀ i < l, Good U i
  done : ∀ v ∈ unpaid, ∃ Y, Wide frame3 v H F Y

theorem round_w (a : Admitted s n r S) (start : Opened s n r S A) (p : Paired n r A)
    (ok : w ∈ s.flex) :
    ∃ F, Opened s n r S F ∧ Paired n r F ∧ factor w ^ s.count w ∣ F-A ∧
        ∀ v ∈ s.fresh.erase w, ∃ Y, Wide s v r F Y :=
  round_others a start p ok _ (erase_subset _ _) (fun e => (mem_erase.mp e).1 rfl)

theorem round_index (a : Admitted s n r S) (start : Opened s n r S A) (p : Paired n r A)
    (hi : 6 ≤ s.m) :
    ∃ F, Opened s n r S F ∧ Paired n r F ∧ factor (tag s.P 6) ^ s.count (tag s.P 6) ∣ F-A ∧
        ∀ v ∈ s.fresh.erase (tag s.P 6), ∃ Y, Wide s v r F Y :=
  round_w a start p (is_primary hi)

theorem rounded : ∃ F, Rounded small F := by
  obtain ⟨A,b,p,T,e,t⟩ := beginning
  obtain ⟨F,f,g,u,v⟩ := round_index (s:=frame3) (admitted (by decide : 0 < H) le_rfl) b p (by decide)
  rw [quad_count,e] at u
  exact ⟨F,f,g,⟨T,u,t⟩,v⟩

end Little

end
end Shortest.Frequency
