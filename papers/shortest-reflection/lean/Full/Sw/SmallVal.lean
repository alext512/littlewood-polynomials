import Sw.SmallFactor

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B J Y : ℤ[X]} {a c : ℤ}

def C₀ : ℤ := 3^115778
def charge (i : ℕ) := 3^i*2*rcount i

theorem single (hi : i < 6) :
    LocalDiv m (factor (tag 3 i) ^ rcount i) ((X-1)^charge i) ∧
    LocalDiv m ((X-1)^charge i) (factor (tag 3 i) ^ rcount i) := by
  have pm : Nat.Prime 3 := by decide
  have h := (lower_phi_inv pm (show m = 3^(6+1) by rfl) hi).pow (rcount i)
  have g := (lower_phi pm (show m = 3^(6+1) by rfl) hi).pow (rcount i)
  rw [←pow_mul,Nat.totient_prime_pow pm (Nat.succ_pos i),Nat.succ_sub_one] at h g
  exact ⟨h,g⟩

theorem charges : H-2 + ∑ i ∈ range 6, charge i = 1458*115778+1457 := by
  decide +kernel

theorem remainder :
    LocalDiv m R ((X-1)^(1458*115778+1457)) ∧
    LocalDiv m ((X-1)^(1458*115778+1457)) R := by
  have f : LocalDiv m rest ((X-1)^(∑ i ∈ range 6, charge i)) :=
    LocalDiv.prod fun _ hi => (single (mem_range.mp hi)).1
  have g : LocalDiv m ((X-1)^(∑ i ∈ range 6, charge i)) rest := by
    rw [←prod_pow_eq_pow_sum]
    exact LocalDiv.multi fun _ hi => (single (mem_range.mp hi)).2
  rw [←charges,pow_add]
  have h := LocalDiv.refl m ((X-1)^(H-2))
  have a := (h.mul f).mul unitE
  have b := (h.mul g).mul (LocalDiv.of_dvd m (one_dvd E))
  rw [mul_one] at a b
  exact ⟨a,b⟩

theorem ter : m.totient = 1458 := by
  rw [show m=3^(6+1) by rfl,Nat.totient_prime_pow (by decide : Nat.Prime 3) (Nat.succ_pos 6)]
  rfl

theorem normalized :
    LocalDiv m R (C C₀*(X-1)^1457) ∧ LocalDiv m (C C₀) R := by
  have p := (phi_down (by decide : Nat.Prime 3) (show m=3^(6+1) by rfl)).pow 115778
  have q' := (phi_up (by decide : Nat.Prime 3) (show m=3^(6+1) by rfl)).pow 115778
  rw [←pow_mul,ter,←map_pow] at p q'
  have ⟨f,g⟩ := remainder
  rw [pow_add] at f g
  exact ⟨f.trans (p.mul (.refl _ _)),(q'.right (dvd_mul_right _ _)).trans g⟩

theorem coins : LocalDiv m R (C C₀*C 3) := by
  have a := phi_down (by decide : Nat.Prime 3) (show m=3^(6+1) by rfl)
  rw [ter] at a
  exact normalized.1.trans ((LocalDiv.refl m (C C₀)).mul
    ((LocalDiv.of_dvd m (pow_dvd_pow (X-1:ℤ[X]) (show 1457 ≤ 1458 by decide))).trans a))

end Little

end
end Shortest.Frequency
