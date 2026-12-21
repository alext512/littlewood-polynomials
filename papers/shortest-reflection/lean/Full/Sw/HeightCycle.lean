import Sw.HeightForm

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays
variable {p m k a b j d s ρ : ℕ} {F G : ℤ[X]} {u z : Word}

theorem canonical_level (hp : Nat.Prime p) (e : m=p^j) (l : m ≤ b) (a : ℕ) (T : ℤ[X]) :
    Level p ((p-1)*m) (b+a*((p-1)*m)) ((X^m-1)*(C ((p:ℤ)^a)*(X-1)^(b-m))*T) := by
  have g := (difference_level hp e).mul
    (Level.term (p:=p) (φ:=(p-1)*m) (n:=a*((p-1)*m)+(b-m)) a (b-m) T le_rfl)
  rw [show m+(a*((p-1)*m)+(b-m))=b+a*((p-1)*m) by omega] at g
  simpa only [mul_assoc] using g

theorem canonical_cycle (hp : Nat.Prime p) (e : m=p^j) (l : m ≤ b)
    (z : X^m-1 ∣ F) (w : LocalDiv (p*m) ((X-1)^(b+a*((p-1)*m))) F) :
    ∃ G, Level p ((p-1)*m) (b+a*((p-1)*m)) G ∧ X^m-1 ∣ G ∧ X^(p*m)-1 ∣ F-G := by
  obtain ⟨T,eq⟩ := (height_form hp e l a).trans w
  have g : X^m-1 ∣ (X^m-1)*(C ((p:ℤ)^a)*(X-1)^(b-m))*T :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨_,canonical_level hp e l a T,g,whole_cycle hp e (dvd_sub z g) eq⟩

theorem local_profile (hp : Nat.Prime p) (e : m=p^j)
    (hs : 0 < s) (hsp : s < p) (hr : ρ < m)
    (h : X^m-1 ∣ F) (w : LocalDiv (p*m) ((X-1)^(m*s+ρ+a*((p-1)*m))) F) :
    ∃ z, Input p m s ρ z ∧ ∀ i < p*m, slot (p*m) i F = (p:ℤ)^a * z i := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  have g : m ≤ m*s+ρ := (Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_right ..)
  obtain ⟨G,y,t,c⟩ := canonical_cycle hp e g h w
  obtain ⟨z,u⟩ := profile hp ⟨j,e⟩ hs hsp hr y t
  refine ⟨_,⟨u.balance,u.low,u.final⟩,fun i hi => ?_⟩
  have k := (cycle_iff (Nat.mul_pos hp.pos pm)).mp c i hi
  rw [map_sub,sub_eq_zero] at k
  exact k.trans (u.read i)

theorem rebuild_local (hp : Nat.Prime p) (e : m=p^j)
    (hs : 0 < s) (hsp : s < p) (hr : ρ < m)
    (ix : Input p m s ρ z) (a : ℕ) :
    LocalDiv (p*m) ((X-1)^(m*s+ρ+a*((p-1)*m))) (C ((p:ℤ)^a)*poly (p*m) z) := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  have q : p*m = p^(j+1) := by rw [pow_succ',e]
  have hi : m*s+ρ ≤ p*m := by
    have y := Nat.mul_le_mul_right m hsp
    rw [Nat.succ_mul,Nat.mul_comm s m] at y
    omega
  apply level_scaled hp q e ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_right ..))
    hi (ix.cycle hp.pos pm) (ix.residual hp ⟨_,e⟩ hr)
  have y : (p*m).totient=(p-1)*m := by
    rw [q,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,e,mul_comm]
  rw [y,add_comm]

end
end Shortest.Frequency
