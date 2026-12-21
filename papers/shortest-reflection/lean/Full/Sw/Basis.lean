import Sw.Assemble

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {p m k b n a h ρ r : ℕ} {s : Frame} {z : Word}

structure Allowed (s : Frame) (n r : ℕ) : Prop where
  pos : 0 < r
  even : reduce 2 (s.beginning r) ∣ reduce 2 (layer n 1)
  fit : r+2*s.U^2+s.U ≤ n

theorem Input.admit (w : Input s.P (s.P^s.m) h ρ z)
    (lo : 0 < h) (hi : h < s.P) (lt : ρ < s.P^s.m)
    (par : ∀ i < s.Q, z i%2 = (Rays.size n s.Q i:ℤ)%2)
    (len : s.need r ≤ a*s.Q.totient+(s.P^s.m*h+ρ))
    (ok : Allowed s n r) :
    Admitted s n r (C ((s.P:ℤ)^a) * poly s.Q z) := by
  have eq : s.Q = s.P*s.P^s.m := pow_succ' _ _
  have cyc : X^(s.P^s.m)-1 ∣ poly s.Q z := by
    rw [eq]; exact w.cycle s.pr.pos (pow_pos s.pr.pos _)
  have f : (X-1)^(s.P^s.m*h+ρ) ∣ reduce s.P (poly s.Q z) := by
    rw [eq]; exact w.residual s.pr ⟨_,rfl⟩ lt
  have bound : s.P^s.m*h+ρ ≤ s.Q := by
    have t := Nat.mul_le_mul_left (s.P^s.m) hi
    rw [Nat.mul_succ,mul_comm _ s.P] at t
    omega
  refine ⟨ok.pos,level_scaled s.pr rfl rfl ?_ bound cyc f len,?_,
    dvd_mul_of_dvd_right cyc _,ok.even,ok.fit⟩
  · exact (Nat.le_mul_of_pos_right _ lo).trans (Nat.le_add_right _ _)
  · rw [← Nat.cast_pow]
    exact compatible_scaled s.qpos (s.pr.odd_of_ne_two s.odd.ne').pow par

end
end Shortest.Frequency
