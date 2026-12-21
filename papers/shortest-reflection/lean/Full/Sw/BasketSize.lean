import Sw.Basket

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

theorem price_refine (s : Frame) (k : ℕ) :
    (basket s k).eval 1 ≤ (2:ℤ)^(s.x*((s.x+1)*(k/500))) := by
  rw [basket,Frame.mult,eval_prod]
  calc
    _ ≤ ∏ v ∈ s.tests, ((2:ℤ)^s.x)^limit s k v := by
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
    _ = (2:ℤ)^(s.x * ∑ v ∈ s.tests, limit s k v) := by rw [pow_mul,Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ (sum_limit s k))

theorem price_three (k : ℕ) : (basket frame3 k).eval 1 ≤ (2:ℤ)^k := by
  apply (price_refine _ _).trans
  apply pow_le_pow_right₀ (by decide)
  change 18*(19*(k/500)) ≤ k
  omega

theorem kept_peak (r d : ℕ) : Peak ((X^d-1)^r * basket frame3 (r+1)) (2^r*2^(r+1)) := by
  have peak : Peak (basket frame3 (r+1)) (2^(r+1)) := by
    have e : Peak (1:ℤ[X]) 1 := by simpa [layer] using flat 1
    have g := (basket_average frame3 (r+1)).2 1 1 zero_le_one e
    rw [mul_one,mul_one] at g
    exact fun j => (g j).trans (price_three _)
  exact peak.diff (by positivity) d r

end Refinement

end
end Shortest.Frequency
