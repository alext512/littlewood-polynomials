import Sw.PrimeLocal

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j : ℕ} {F G : ℤ[X]}

theorem upper_phi (hp : Nat.Prime p) (eq : d = p^(j+1)) (l : j < i) :
    LocalDiv d (phi (p^(i+1))) (C (p:ℤ)) := by
  obtain ⟨b,v⟩ := Nat.exists_eq_add_of_le l
  have hd : 0 < d := by rw [eq]; exact pow_pos hp.pos _
  have f : p^(i+1) = d*p^(b+1) := by
    rw [eq,← pow_add]; congr 1; omega
  have h := toll_at (show 1 < p^(b+1) by exact one_lt_pow₀ hp.one_lt (by omega))
  rw [toll_prime hp] at h
  exact upper_price hd (pow_pos hp.pos _) f h

theorem lower_phi_inv (hp : Nat.Prime p) (eq : d = p^(j+1)) (l : i < j) :
    LocalDiv d (phi (p^(i+1))) ((X-1)^(p^(i+1)).totient) := by
  have s : LocalDiv d (phi (p^(i+1))) (C (p:ℤ)) :=
    by
      rw [eq]
      exact Pays.swap (d:=p^(i+1)) (e:=p^(j+1)) (k:=p) (upper_phi hp rfl l)
  have f := (LocalDiv.refl d (phi (p^(i+1)))).sub (s.right (phi_shift hp i))
  rwa [sub_sub_cancel] at f

theorem primary_cost (hp : Nat.Prime p) (eq : d = p^(j+1))
    (l : i < j) {v t : ℕ} (size : (p^(i+1)).totient * v ≤ d.totient * t) :
    LocalDiv d (phi (p^(i+1))^v) (C (p:ℤ)^t) := by
  have g := (lower_phi_inv hp eq l).pow v
  have h := (phi_down hp eq).pow t
  rw [← pow_mul] at g h
  exact (g.right (pow_dvd_pow _ size)).trans h

theorem lower_price (hp : Nat.Prime p) (eq : d = p^(j+1))
    {i v t : ℕ} (l : i < j) (rel : p^(i+1) * v = d*t) :
    LocalDiv d (phi (p^(i+1))^v) (C (p:ℤ)^t) := by
  apply primary_cost hp eq l
  rw [eq,Nat.totient_prime_pow hp (Nat.succ_pos i),
    Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,Nat.succ_sub_one]
  rw [eq,pow_succ' p i,pow_succ' p j,mul_assoc,mul_assoc p] at rel
  have z := Nat.eq_of_mul_eq_mul_left hp.pos rel
  rw [mul_right_comm _ _ v,mul_right_comm _ _ t,z]

theorem top_split (hp : Nat.Prime p) (eq : d = p^(j+1))
    {b t : ℕ} (h : (p-1)*t ≤ b) :
    LocalDiv d (C (p:ℤ)^t) ((X^(p^j)-1)^b) := by
  have g := (phi_up hp eq).pow t
  have w := (lower_delta hp eq (le_refl j)).pow b
  rw [←pow_mul] at g w
  apply LocalDiv.trans _ w
  apply LocalDiv.right g (pow_dvd_pow _ _)
  rw [eq,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem regular_cost (hp : Nat.Prime p) (eq : d = p^(j+1)) (k : ℕ) :
    LocalDiv d ((X-1)^k) (C (p:ℤ)^up k d.totient) := by
  have h := (phi_down hp eq).pow (up k d.totient)
  rw [← pow_mul] at h
  have hd : 0 < d := by rw [eq]; exact pow_pos hp.pos _
  exact (LocalDiv.of_dvd d (pow_dvd_pow _
    ((up_le (Nat.totient_pos.mpr hd)).mp le_rfl))).trans h

end
end Shortest.Frequency
