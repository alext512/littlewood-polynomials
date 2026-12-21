import Sw.SmallJoin

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}
def distance : ℕ := 3*(1669*D/4000)
def window : ℕ := 1668*q*D/4000
def box : ℕ := 1668*q*D/1000

def baseRate : ℕ := 600000000000000
def jetRate : ℕ := 102500000000000
def sharedRate : ℕ := 922500000000000

def primary_fee (i : ℕ) := if free i then 0 else baseRate
def jet_fee (i : ℕ) := cold i*jetRate

theorem merge_fee (i : ℕ) : jet_fee i+primary_fee i ≤ sharedRate := by
  unfold primary_fee jet_fee cold
  split <;> decide

theorem distance_div : q ∣ m*distance :=
  ⟨1669*D/4000,by rw [distance,←Nat.mul_assoc]; rfl⟩

theorem setup : 0 < distance ∧ 0 < box ∧ 0 < window ∧
    trim + box ≤ small ∧ trim + window ≤ m*distance ∧ 4*(m*distance) ≤ small := by
  refine ⟨?_,?_,?_,le_trans ?_ smallProof.1,?_,le_trans ?_ smallProof.1⟩ <;> decide +kernel

theorem primary_charge : denom*D*q ≤ box*baseRate := by decide +kernel

theorem jet_charge :
    (denom:ℤ)*C₀*18*q ≤ 2*(distance:ℤ)^2*(45*window)*jetRate := by
  have e : denom*3^115778*18*q ≤ 2*distance^2*(45*window)*jetRate := by decide +kernel
  unfold C₀
  exact_mod_cast e

theorem principal_arithmetic {u z : ℤ} (p : 0 < u) (h : |z| ≤ D*((q:ℤ)*u)) :
    (denom:ℤ)*|z| ≤ u*box*baseRate := by
  have t : (denom:ℤ)*D*q ≤ (box:ℤ)*baseRate := by exact_mod_cast primary_charge
  calc
    _ ≤ denom*(D*((q:ℤ)*u)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = u*(denom*D*q) := by ring
    _ ≤ u*(box*baseRate) := mul_le_mul_of_nonneg_left t p.le
    _ = _ := by ring

theorem jet_arithmetic {u z : ℤ} (p : 0 < u)
    (h : |z| ≤ C₀*((cold i:ℤ)*18)*(q*u)) :
    (denom:ℤ)*|z| ≤ 2*(distance:ℤ)^2*(45*(u*window))*(jet_fee i:ℤ) := by
  have t := mul_le_mul_of_nonneg_left jet_charge (mul_nonneg p.le (Nat.cast_nonneg (cold i) : (0:ℤ) ≤ _))
  calc
    _ ≤ (denom:ℤ)*(C₀*((cold i:ℤ)*18)*(q*u)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = (u*cold i)*((denom:ℤ)*C₀*18*q) := by ring
    _ ≤ _ := t
    _ = _ := by rw [jet_fee,Nat.cast_mul]; ring

end Little

end
end Shortest.Frequency
