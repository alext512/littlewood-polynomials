import Sw.Compatible

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k r n : ℕ} {s : Frame} {S : ℤ[X]}

theorem Frame.first_count (s : Frame) (hi : i ≤ s.m) :
    s.count (tag s.P i) = s.P^(s.m-i) := by
  rw [Frame.count,if_pos (show (tag s.P i).1 = s.P from rfl),idx_tag,Frame.Q,
    show s.m+1=i+1+(s.m-i) by omega,pow_add,Nat.mul_div_cancel_left _ (pow_pos s.pr.pos _)]

theorem Frame.first_start (s : Frame) (hi : i < s.m) :
    0 < s.start (tag s.P i) := by
  have h := one_lt_pow₀ s.pr.one_lt (show s.m-i ≠ 0 by omega)
  rw [Frame.start,if_pos (show s.Free (tag s.P i) from .inl rfl),s.first_count hi.le]
  omega

theorem primary_expand (hp : Nat.Prime p) (j : ℕ) :
    X^(p^j)-1 = (X-1)* ∏ i ∈ range j, factor (tag p i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ,←mul_assoc,←ih,←phi_factor hp j]
    rfl

theorem Frame.basic_dvd (s : Frame) (h : 0 < r) :
    X^(s.P^s.m)-1 ∣ s.beginning r := by
  rw [primary_expand s.pr,Frame.beginning]
  have sub : (range s.m).image (tag s.P) ⊆ s.tests := by
    intro w hw
    obtain ⟨i,u,rfl⟩ := mem_image.mp hw
    exact s.primary_member (mem_range.mp u).le
  have g : Set.InjOn (tag s.P) (range s.m) := fun _ _ _ _ e => congrArg Prod.snd e
  apply mul_dvd_mul (dvd_pow_self _ h.ne')
  have z := prod_dvd_prod_of_subset (f:=fun v => factor v ^ s.start v) _ _ sub
  rw [prod_image g] at z
  exact dvd_trans (prod_dvd_prod_of_dvd _ _ fun i hi =>
    dvd_pow_self _ (s.first_start (mem_range.mp hi)).ne') z

structure Admitted (s : Frame) (n r : ℕ) (S : ℤ[X]) : Prop where
  pos : 0 < r
  main : LocalDiv s.Q ((X-1)^s.need r) S
  target : Compatible n s.Q S
  balance : X^(s.P^s.m)-1 ∣ S
  even : reduce 2 (s.beginning r) ∣ reduce 2 (layer n 1)
  fit : r+2*s.U^2+s.U ≤ n

theorem Admitted.odd (h : Admitted s n r S) :
    ∃ A, s.beginning r ∣ A ∧ A.natDegree < n ∧ Parity n A ∧ X^s.Q-1 ∣ S-A := by
  obtain ⟨W,deg,t,g⟩ := s.initial h.main h.target h.even h.fit
  refine ⟨_,dvd_mul_right _ W,lt_of_le_of_lt (natDegree_mul_le) deg,t,?_⟩
  have small := dvd_sub h.balance (dvd_mul_of_dvd_left (s.basic_dvd h.pos) W)
  obtain ⟨H,eq⟩ := g
  rw [eq,Frame.Q,← phi_factor s.pr]
  rw [eq,Frame.Q,phi_layer s.pr] at small
  have l := layer_cancel s.pr.pos (pow_pos s.pr.pos _) (dvd_refl _) small
  exact (mul_comm _ _).dvd.trans (mul_dvd_mul_left _ l)

end
end Shortest.Frequency
