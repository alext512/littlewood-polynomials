import Sw.Amount

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {p d m k b a j : ℕ} {F : ℤ[X]}

theorem residue_div (hp : Nat.Prime p) (e : d = p^(j+1)) (l : b ≤ d.totient)
    (div : (X-1)^b ∣ reduce p F) : LocalDiv d ((X-1)^b) F := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,eq⟩ := div
  obtain ⟨P,rfl⟩ := representative p f
  have two : C (p:ℤ) ∣ F-(X-1)^b*P := by
    rw [← red_zero,map_sub,map_mul,map_pow,show reduce p (X-1) = X-1 by simp [reduce],eq,sub_self]
  have h := (LocalDiv.of_dvd d (pow_dvd_pow _ l)).trans (phi_down hp e)
  simpa using (h.right two).add (LocalDiv.of_dvd d (dvd_mul_right ((X-1)^b) P))

theorem level_at (hp : Nat.Prime p) (e : d = p^(j+1)) (eq : m = p^j)
    (bl : m ≤ b) (hi : b ≤ d)
    (cyc : X^m-1 ∣ F) (dv : (X-1)^b ∣ reduce p F) :
    LocalDiv d ((X-1)^b) F := by
  obtain ⟨G,rfl⟩ := cyc
  have φ : d.totient + m = d := by
    rw [e,eq,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,
      pow_succ,←Nat.mul_succ,show (p-1).succ=p by have := hp.pos; omega]
  have ht : reduce p (X^m-1) = (X-1)^m := by
    rw [eq,show reduce p (X^(p^j)-1) = X^(p^j)-1 by simp [reduce],← red_cycle hp]
    simp [reduce]
  haveI : Fact p.Prime := ⟨hp⟩
  have ne : (X-1 : (ZMod p)[X]) ≠ 0 := by
    intro h
    have H := congrArg (Polynomial.eval (0:ZMod p)) h
    simp at H
  have b1 : b = m+(b-m) := (Nat.add_sub_of_le bl).symm
  rw [map_mul,ht,b1,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ ne)] at dv
  have q : LocalDiv d ((X-1)^m) (X^m-1) := by
    rw [eq]; exact lower_delta hp e le_rfl
  have g := q.mul (residue_div hp e (show b-m ≤ d.totient by omega) dv)
  rwa [←pow_add,Nat.add_sub_of_le bl] at g

theorem level_scaled (hp : Nat.Prime p) (e : d = p^(j+1)) (eq : m = p^j)
    (bl : m ≤ b) (hi : b ≤ d)
    (cyc : X^m-1 ∣ F) (dv : (X-1)^b ∣ reduce p F)
    (len : k ≤ a*d.totient+b) : LocalDiv d ((X-1)^k) (C ((p:ℤ)^a)*F) := by
  have u := ((phi_down hp e).pow a).mul (level_at hp e eq bl hi cyc dv)
  rw [←pow_mul,←pow_add,←map_pow,mul_comm d.totient] at u
  exact (LocalDiv.of_dvd _ (pow_dvd_pow _ len)).trans u

end
end Shortest.Frequency
