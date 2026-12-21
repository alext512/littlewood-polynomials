import Sw.SmallSum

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

def expense (s : Frame) := s.x*((s.x+2)*s.U)

theorem low_eval (s : Frame) (h : 2*s.cap ≤ s.U) :
    s.cycle.eval 1 ≤ 2^expense s := by
  rw [Frame.cycle,Frame.mult,eval_prod]
  calc
    _ ≤ ∏ v ∈ s.tests, ((2:ℤ)^s.x)^s.count v := by
      refine prod_le_prod ?_ ?_
      · intro w hw
        exact (Average.pow (factor_average (Frame.member.mp hw).1) _).1.le
      intro w hw
      obtain ⟨p,t,_⟩ := Frame.member.mp hw
      rw [eval_pow]
      apply pow_le_pow_left₀ (factor_average p).1.le _ _
      rw [factor,idx,phi_layer p,layer_eval]
      exact_mod_cast (Nat.le_self_pow (by omega : w.2+1 ≠ 0) w.1).trans
        (show w.1^(w.2+1) ≤ 2^s.x from t)
    _ = (2:ℤ)^(s.x * ∑ v ∈ s.tests, s.count v) := by rw [pow_mul,Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ (sum_counts s h))

theorem smooth_saving (s : Frame) (r d : ℕ) (h : 2*s.cap ≤ s.U) :
    Peak ((X^d-1)^r * s.cycle) (2^r * 2^expense s) := by
  have peak : Peak s.cycle (2^expense s) := by
    have e : Peak (1:ℤ[X]) 1 := by simpa [layer] using flat 1
    have g := s.cycle_average.2 1 1 zero_le_one e
    rw [mul_one,mul_one] at g
    exact fun j => (g j).trans (low_eval s h)
  exact peak.diff (by positivity) d r

end Little

end
end Shortest.Frequency
