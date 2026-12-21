import Sw.Local

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j : ℕ} {F G : ℤ[X]}

theorem phi_layer (hp : Nat.Prime p) (j : ℕ) :
    phi (p^(j+1)) = layer p (p^j) := by
  simp only [phi,cyclotomic_prime_pow_eq_geom_sum hp,layer,pow_mul]

theorem phi_factor (hp : Nat.Prime p) (j : ℕ) :
    (X^(p^j)-1) * phi (p^(j+1)) = X^(p^(j+1))-1 := by
  rw [phi_layer hp,layer_identity,pow_succ' p j]

theorem phi_shift (hp : Nat.Prime p) (j : ℕ) :
    C (p:ℤ) ∣ phi (p^(j+1)) - (X-1)^(p^(j+1)).totient := by
  rw [phi_layer hp,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,mul_comm (p^j)]
  exact layer_mod hp j

theorem phi_down (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    LocalDiv d ((X-1)^d.totient) (C (p:ℤ)) := by
  have hd : 0 < d := by rw [eq]; exact pow_pos hp.pos _
  have val := toll_at (show 1 < d by rw [eq]; exact one_lt_pow₀ hp.one_lt (by omega))
  rw [show toll d = p by rw [eq,toll_prime hp]] at val
  have f := packet_price hd (show d = 1*d by simp) val
  simpa only [phi,cyclotomic_one] using f

theorem phi_up (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    LocalDiv d (C (p:ℤ)) ((X-1)^d.totient) := by
  have s : LocalDiv d (C (p:ℤ)) (phi d - (X-1)^d.totient) :=
    .of_dvd _ (by rw [eq]; exact phi_shift hp j)
  simpa using (LocalDiv.vanish (F:=C (p:ℤ)) (dvd_refl (phi d))).sub s

theorem delta_mod (hp : Nat.Prime p) (i : ℕ) :
    C (p:ℤ) ∣ (X^(p^i)-1)-(X-1)^(p^i) := by
  rw [← red_zero,map_sub,red_cycle hp]
  simp [reduce]

theorem factor_lift (hp : Nat.Prime p) (eq : d = p^(j+1))
    (lim : m ≤ d.totient) (h : C (p:ℤ) ∣ F-(X-1)^m) :
    LocalDiv d ((X-1)^m) F := by
  have c := (LocalDiv.of_dvd d (pow_dvd_pow _ lim)).trans (phi_down hp eq)
  have r := (c.right h).add (LocalDiv.refl d ((X-1)^m))
  rwa [sub_add_cancel] at r

theorem lower_phi (hp : Nat.Prime p) (eq : d = p^(j+1)) (l : i < j) :
    LocalDiv d ((X-1)^(p^(i+1)).totient) (phi (p^(i+1))) := by
  refine factor_lift hp eq ?_ (phi_shift hp i)
  rw [eq,Nat.totient_prime_pow hp (Nat.succ_pos i),
    Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,Nat.succ_sub_one]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos l.le)

theorem lower_delta (hp : Nat.Prime p) (eq : d = p^(j+1)) (l : i ≤ j) :
    LocalDiv d ((X-1)^(p^i)) (X^(p^i)-1) := by
  refine factor_lift hp eq ?_ (delta_mod hp i)
  rw [eq,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one]
  exact (Nat.pow_le_pow_right hp.pos l).trans (Nat.le_mul_of_pos_right _ (by have := hp.one_lt; omega))

end
end Shortest.Frequency
