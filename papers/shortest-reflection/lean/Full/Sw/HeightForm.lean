import Sw.Compatible

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays
variable {p m k a b j d s ρ : ℕ} {F G : ℤ[X]} {u z : Word}

theorem difference_cost (hp : Nat.Prime p) (e : m=p^j) :
    LocalDiv (p*m) (X^m-1) (C (p:ℤ)) := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  have g : X^m-1 ∣ C (p:ℤ)-phi (p*m) := by
    rw [show phi (p*m) = layer p m by rw [e,←pow_succ',phi_layer hp],cycle_iff pm]
    intro i _
    rw [map_sub,sub_eq_zero]
    simpa only [mul_one] using (scalar_slot m i (p:ℤ) 1).trans
      (layer_on_cycle (dvd_refl m) i p 1).symm
  have h := (LocalDiv.of_dvd (p*m) g).add
    (LocalDiv.vanish (F:=X^m-1) (dvd_refl (phi (p*m))))
  rwa [sub_add_cancel] at h

theorem difference_divides (hp : Nat.Prime p) (e : m=p^j) :
    LocalDiv (p*m) (X^m-1) ((X-1)^m) := by
  have g : C (p:ℤ) ∣ (X^m-1)-(X-1)^m := by rw [e]; exact delta_mod hp j
  have h := (LocalDiv.refl (p*m) (X^m-1)).sub ((difference_cost hp e).right g)
  rwa [sub_sub_cancel] at h

theorem difference_level (hp : Nat.Prime p) (e : m=p^j) :
    Level p ((p-1)*m) m (X^m-1) := by
  have g : C (p:ℤ) ∣ (X^m-1)-(X-1)^m := by rw [e]; exact delta_mod hp j
  obtain ⟨T,eq⟩ := g
  rw [sub_eq_iff_eq_add.mp eq]
  refine .add ?_ (.linear _ _ _)
  have f : m ≤ (p-1)*m := Nat.le_mul_of_pos_left _ (by have := hp.one_lt; omega)
  simpa using Level.term (p:=p) (φ:=(p-1)*m) (n:=m) 1 0 T (by simpa)

theorem whole_cycle (hp : Nat.Prime p) (e : m=p^j)
    (l : X^m-1 ∣ F) (t : phi (p*m) ∣ F) : X^(p*m)-1 ∣ F := by
  rw [show phi (p*m) = layer p m by rw [e,←pow_succ',phi_layer hp]] at t
  obtain ⟨T,rfl⟩ := t
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  obtain ⟨W,w⟩ := layer_cancel hp.pos pm (dvd_refl _) l
  exact ⟨W,by rw [w,←layer_identity p m]; ring⟩

theorem height_form (hp : Nat.Prime p) (e : m=p^j) (l : m ≤ b) (a : ℕ) :
    LocalDiv (p*m) ((X^m-1)*(C ((p:ℤ)^a)*(X-1)^(b-m)))
      ((X-1)^(b+a*((p-1)*m))) := by
  have d : p*m = p^(j+1) := by rw [pow_succ',e]
  have y : (p*m).totient = (p-1)*m := by
    rw [d,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,e,mul_comm]
  have h := (phi_up hp d).pow a
  rw [←pow_mul,y,←map_pow] at h
  have g := (difference_divides hp e).mul (h.mul (LocalDiv.refl (p*m) ((X-1)^(b-m))))
  rw [←pow_add,←pow_add,show m+((p-1)*m*a+(b-m))=b+a*((p-1)*m) by
    rw [mul_comm _ a]; omega] at g
  exact g

end
end Shortest.Frequency
