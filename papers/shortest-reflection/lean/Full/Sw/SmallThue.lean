import Sw.Target
import Sw.TuneNumber

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

open Reflection
variable {n d r k i : ℕ} {u f g : Word} {F : ℤ[X]} {a : ℤ}

def split_sign (n : ℕ) (u : Word) (i : ℕ) := if i < n then u i else -u (i-n)

theorem split_valid (h : Signs n u) : Signs (2*n) (split_sign n u) := by
  intro i hi
  rw [split_sign]
  split
  · exact h _ (by assumption)
  rcases h (i-n) (by omega) with g|g <;> simp [g]

theorem split_reflect (h : Prescribed n r u) :
    Prescribed (2*n) (r+1) (split_sign n u) := by
  intro i hi
  by_cases a : i < n
  · have g : turn (2*n) i - n = turn n i := by unfold turn; omega
    rw [split_sign,split_sign,if_neg (by unfold turn; omega : ¬turn (2*n) i < n),if_pos a,
      g,h _ a,pow_succ]
    ring
  have g : turn (2*n) i = turn n (i-n) := by unfold turn; omega
  rw [split_sign,split_sign,if_pos (by unfold turn; omega : turn (2*n) i < n),if_neg a,
    g,h _ (by omega),pow_succ]
  ring

theorem split_polynomial (n : ℕ) (u : Word) :
    poly (2*n) (split_sign n u) = poly n u * (1-X^n) := by
  unfold poly Obstruction.polynomial
  rw [two_mul,sum_range_add,mul_sub,mul_one,sum_mul,sub_eq_add_neg,←sum_neg_distrib]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun i hi => by rw [split_sign,if_pos (mem_range.mp hi)]
  refine sum_congr rfl fun i _ => ?_
  rw [split_sign,if_neg (by omega : ¬n+i<n),Nat.add_sub_cancel_left,map_neg,pow_add]
  ring

theorem more_exact (h : (X-1)^r ∣ F) (e : ¬(X-1)^(r+1) ∣ F) (p : 0 < n) :
    (X-1)^(r+1) ∣ F*(1-X^n) ∧ ¬(X-1)^(r+1+1) ∣ F*(1-X^n) := by
  obtain ⟨G,rfl⟩ := h
  have g : (X:ℤ[X])^n-1 = (X-1)*layer n 1 := (layer_line n).symm
  have a : (X-1)^r * G * (1-X^n) = (X-1)^(r+1)*(-G*layer n 1) := by
    rw [←neg_sub (X^n) 1,g,pow_succ]; ring
  rw [a,pow_succ (X-1) (r+1)]
  refine ⟨dvd_mul_right _ _,fun h => ?_⟩
  have b : ((X:ℤ[X])-1)^(r+1) ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:ℤ))
  have y := dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left b).mp h)
  rw [IsRoot.def,eval_mul,eval_neg,layer_eval] at y
  have t := neg_eq_zero.mp ((mul_eq_zero.mp y).resolve_right (by positivity))
  apply e
  rw [pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr t)

theorem thue (r : ℕ) :
    ∃ f, Signs (2^r) f ∧ Exact (2^r) r f ∧ Prescribed (2^r) r f ∧
      poly (2^r) f = ∏ i ∈ range r, (1-X^(2^i)) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1,fun _ _ => .inl rfl,⟨fun _ h => by omega,?_⟩,fun i _ => ?_,?_⟩
    · norm_num [moment]
    · simp
    simp [poly,Obstruction.polynomial]
  | succ r ih =>
    obtain ⟨f,s,o,t,b⟩ := ih
    rw [pow_succ' (2:ℕ)]
    refine ⟨_,split_valid s,?_,split_reflect t,?_⟩
    · rw [exact_iff,split_polynomial]
      exact more_exact (exact_iff.mp o).1 (exact_iff.mp o).2 (by positivity)
    rw [split_polynomial,b,prod_range_succ]

end Little

end
end Shortest.Frequency
