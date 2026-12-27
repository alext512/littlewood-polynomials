import LocalXII.Window

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d q D w : ℕ} {δ : ℝ}

def supportBase (d : ℕ) := max 4 (2*d)

theorem base_bounds (d : ℕ) (pos : 0 < d) :
    4 ≤ supportBase d ∧ 2*d ≤ supportBase d ∧ d+1 ≤ supportBase d := by
  unfold supportBase
  omega

theorem baseN (pos : 0 < d) : N d ≤ supportBase d ^ 9 := by
  obtain ⟨lo,_,hi⟩ := base_bounds _ pos
  have h : 32 ≤ supportBase d ^ 3 := (by decide : 32 ≤ (4:ℕ)^3).trans
    (Nat.pow_le_pow_left lo _)
  rw [show 9 = 3+6 by decide,pow_add]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hi _)

theorem baseM (pos : 0 < d) (up : q ≤ 2*d) : M d q ≤ supportBase d ^ 11 := by
  let x := supportBase d
  obtain ⟨lo,mid,_⟩ := base_bounds _ pos
  have hx : 4 ≤ x := lo
  have h : q * N d ≤ x^10 := by
    rw [show x^10 = x*x^9 by ring]
    exact Nat.mul_le_mul (up.trans mid) (baseN pos)
  have ex : 1 ≤ x^10 := one_le_pow₀ (by omega)
  change q * N d + 1 ≤ x^11
  rw [pow_succ]
  exact le_trans (by omega : q*N d+1 ≤ x^10*4) (Nat.mul_le_mul_left _ hx)

theorem baseC (pos : 0 < d) (up : q ≤ 2*d) : C0 d q ≤ supportBase d ^ 12 := by
  set x := supportBase d
  obtain ⟨lo,mid,hi⟩ := base_bounds _ pos
  change 4 ≤ x at lo
  change 2*d ≤ x at mid
  have small : 2*d^2 ≤ x^3 := by
    rw [show x^3=x*x^2 by ring]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have first : M d q ≤ x^11 := baseM pos up
  have next : 2*d^2 ≤ x^11 :=
    small.trans (pow_le_pow_right₀ (by omega) (by decide : 3 ≤ 11))
  have last : 2*d ≤ x^11 := mid.trans (Nat.le_self_pow (by decide : 11 ≠ 0) _)
  rw [C0,pow_succ x 11]
  exact le_trans (by omega : _ ≤ x^11*4) (Nat.mul_le_mul_left _ lo)

theorem baseJ (pos : 0 < d) (up : q ≤ 2*d) : J0 d q ≤ supportBase d ^ 24 := by
  have b := base_bounds _ pos
  refine (Nat.mul_le_mul (Nat.mul_le_mul b.2.1 (baseC pos up)) (baseM pos up)).trans_eq ?_
  ring

theorem cubic_payment (pos : 0 < d) (up : q ≤ 2*d) :
    32*(1000*d^3*(J0 d q + 10)) ≤ (supportBase d)^40 := by
  set x := supportBase d
  have lo : 4 ≤ x := (base_bounds _ pos).1
  have hi : d+1 ≤ x := (base_bounds _ pos).2.2
  have big : 10 ≤ x^24 :=
    (by decide : 10 ≤ (4:ℕ)^24).trans (Nat.pow_le_pow_left lo _)
  have slot : J0 d q + 10 ≤ x^25 := by
    have hj : J0 d q ≤ x^24 := baseJ pos up
    rw [pow_succ]
    exact le_trans (by omega : _ ≤ x^24*4) (Nat.mul_le_mul_left _ lo)
  have const : 32 * 1000 ≤ x^12 :=
    (by decide : 32*1000 ≤ (4:ℕ)^12).trans (Nat.pow_le_pow_left lo _)
  calc
    _ = (32*1000)*d^3*(J0 d q+10) := by ring
    _ ≤ x^12*x^3*x^25 := Nat.mul_le_mul (Nat.mul_le_mul const
        (Nat.pow_le_pow_left (by omega) _)) slot
    _ = _ := by ring

theorem base_room (pos : 0 < d) :
    N d + 1 ≤ (supportBase d)^40 ∧ 10*d^2 ≤ (supportBase d)^40 := by
  set x := supportBase d
  have lo : 4 ≤ x := (base_bounds _ pos).1
  have hi : d+1 ≤ x := (base_bounds _ pos).2.2
  constructor
  · have a : N d ≤ x^9 := baseN pos
    have b : 1 ≤ x^9 := one_le_pow₀ (by omega)
    have c := Nat.mul_le_mul_left (x^9) lo
    refine le_trans ?_ (pow_le_pow_right₀ (by omega : 1 ≤ x) (by decide : 10 ≤ 40))
    rw [pow_succ]
    omega
  · have big : 10 ≤ x^38 :=
      (by decide : 10 ≤ (4:ℕ)^38).trans (Nat.pow_le_pow_left lo _)
    rw [show x^40 = x^38*x^2 by ring]
    exact Nat.mul_le_mul big (Nat.pow_le_pow_left (by omega) _)

end
end LocalXII
