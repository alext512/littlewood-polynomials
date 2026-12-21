import Sw.HeightTest
import Sw.Parameters

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays
variable {p m k a b j d s ρ : ℕ} {F G : ℤ[X]} {u z : Word}

theorem power_test (hp : Nat.Prime p) (e : m=p^j) (hs : 0 < s) (hsp : s < p) (hr : ρ < m)
    (a : ℕ) (u : Word) (balance : ∀ j < m, ∑ i ∈ range p, u (m*i+j)=0)
    {ζ : ℂ} (root : IsPrimitiveRoot ζ (p*m)) :
    (∃ y ∈ Algebra.adjoin ℤ ({ζ}:Set ℂ),
        aeval ζ (poly (p*m) u) = (1-ζ)^(m*(a*(p-1)+s)+ρ)*y) ↔
      ∃ z, Input p m s ρ z ∧ ∀ i < p*m, u i = (p:ℤ)^a * z i := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  rw [←residue_ring (Nat.mul_pos hp.pos pm) root,
    show m*(a*(p-1)+s)+ρ=m*s+ρ+a*((p-1)*m) by ring]
  exact height_test hp e hs hsp hr _ _ balance

set_option exponentiation.threshold 1200000

theorem lemma_six (hs : 0 < s) (hsp : s ≤ 30) (hr : ρ < 29791)
    (u : Word) (balance : ∀ j < 29791, ∑ i ∈ range 31, u (29791*i+j)=0)
    {ζ : ℂ} (root : IsPrimitiveRoot ζ 923521) :
    (∃ y ∈ Algebra.adjoin ℤ ({ζ}:Set ℂ),
        aeval ζ (poly 923521 u) = (1-ζ)^(29791*(1151147*30+s)+ρ)*y) ↔
      ∃ z, Input 31 29791 s ρ z ∧ ∀ i < 923521, u i = (31:ℤ)^1151147 * z i :=
  power_test (by decide : Nat.Prime 31) (show 29791=31^3 by decide) hs (by omega) hr
    1151147 u balance root

theorem valuation_54 (s ρ : ℕ) :
    wide_order s ρ + ∑ i ∈ Icc 1 3, (923521/31^i-1)*(31^i).totient =
      29791*(1151147*30+s)+ρ := by
  have ar (i : ℕ) (p : 0 < i) : (31^i).totient = 31^(i-1)*30 :=
    Nat.totient_prime_pow (by decide) p
  have f : ∑ i ∈ Icc 1 3, (923521/31^i-1)*(31^i).totient =
      ∑ i ∈ Icc 1 3, (923521/31^i-1)*(31^(i-1)*30) :=
    sum_congr rfl fun i hi => congrArg (_ * ·) (ar i (mem_Icc.mp hi).1)
  have z : ∑ i ∈ Icc 1 3, (923521/31^i-1)*(31^(i-1)*30) = 2651400 := by decide +kernel
  rw [f,z]
  unfold wide_order
  omega

end
end Shortest.Frequency
