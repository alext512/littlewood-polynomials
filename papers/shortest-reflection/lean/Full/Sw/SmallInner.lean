import Sw.SmallCosts
import Sw.SmallGap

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
variable {M p scale fee u : ℕ}

def stride : ℕ := 1669*D/1000
def span : ℕ := 1668*D/1000

theorem stride_data :
    0 < span ∧ frame3.padding H+span ≤ stride ∧ q*stride ≤ small ∧
    1667*D ≤ 1000*span := by
  refine ⟨?_,?_,le_trans ?_ smallProof.1,?_⟩ <;> decide +kernel

theorem fee_convert {t power : ℕ} (a : power+u=38593*t)
    (test : M*1000^t ≤ 1667^t*3^u*fee) :
    M*3^power ≤ span^t*fee := by
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by decide : 0 < 1000) t)
  calc
    _ = M*1000^t*3^power := mul_right_comm _ _ _
    _ ≤ 1667^t*3^u*fee*3^power := Nat.mul_le_mul_right _ test
    _ = (1667*D)^t*fee := by
      rw [mul_right_comm _ fee, mul_assoc (1667^t),←pow_add,Nat.add_comm u,a,pow_mul,mul_pow]
      rfl
    _ ≤ (1000*span)^t*fee := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left stride_data.2.2.2 t)
    _ = _ := by rw [mul_pow]; ring

theorem fit_index (hd : 0 < d) (eq : (b+1)*d=q) :
    0 < d*span ∧ 0 < stride ∧
      b*(d*stride)+(frame3.padding H+d*span) ≤ small ∧
      frame3.padding H+d*span ≤ d*stride := by
  obtain ⟨p,h,j,_⟩ := stride_data
  have t := Nat.mul_le_mul_left d h
  rw [Nat.mul_add] at t
  have s := Nat.le_mul_of_pos_left (frame3.padding H) hd
  have u := le_trans (Nat.add_le_add_right s _) t
  have y : (b+1)*(d*stride) ≤ small := by rw [←mul_assoc,eq]; exact j
  rw [Nat.succ_mul] at y
  exact ⟨Nat.mul_pos hd p,(Nat.add_pos_right _ p).trans_le h,
    le_trans (Nat.add_le_add_left u _) y,u⟩

def Cheap (b power fee : ℕ) :=
  ∃ u : ℕ, power+u = 38593*(b+1) ∧
    2*denom*2^(b-1)*2*1000^(b+1) ≤ 1667^(b+1)*3^u*fee

theorem shift_price (h : Cheap b p fee) (d : ℕ) :
    2*denom*d*2^(b-1)*2*3^p ≤ d*span*stride^b*fee := by
  obtain ⟨u,a,e⟩ := h
  have t := Nat.mul_le_mul_left d (fee_convert a e)
  rw [pow_succ' span b] at t
  calc
    _ = d*(2*denom*2^(b-1)*2*3^p) := by ring
    _ ≤ d*(span*span^b*fee) := t
    _ ≤ _ := by
      rw [←mul_assoc d,←mul_assoc d]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left ((Nat.le_add_left _ _).trans stride_data.2.1) _))

end Little

end
end Shortest.Frequency
