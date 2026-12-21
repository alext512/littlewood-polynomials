import Sw.BasketSize

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

variable {m z h : ℤ}

def piece (P : ℤ[X]) (k : ℕ) := (X-1)^k*P

def climb (P : ℤ[X]) (r : ℕ) (A : ℤ[X]) (z : ℤ) := A+piece P r*C (4*z)

theorem price_at (hm : 0 < m) (t : ℤ) :
    ∃ z : ℤ, 0 < 4*z*m-t ∧ 4*z*m-t ≤ 4*m := by
  let x := t/(4*m)
  have he : t%(4*m)+4*m*x=t := Int.emod_add_ediv _ _
  have l := Int.emod_nonneg t (by omega : 4*m ≠ 0)
  have u := Int.emod_lt_of_pos t (by omega : 0 < 4*m)
  have w : 4*(x+1)*m = 4*m*x+4*m := by ring
  exact ⟨x+1,by omega,by omega⟩

theorem trim_exact (a : (X-1)^r ∣ A) (b : (X-1)^(r+1) ∣ Z)
    (e : Z - C m*A = piece P r*T) (hm : 0 < m) (p : 0 < P.eval 1) :
    ∃ z : ℤ, |4*z*m-T.eval 1| ≤ 8*m ∧ ∃ Y : ℤ[X],
      climb P r A z = (X-1)^r*Y ∧ 0 < Y.eval 1 ∧ Y.eval 1 ≤ 4*P.eval 1 := by
  obtain ⟨Q,hQ⟩ := a
  obtain ⟨B,hB⟩ := b
  have n0 : ((X:ℤ[X])-1)^r ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:ℤ))
  have g : (X-1)*B - C m*Q = P*T := by
    apply mul_left_cancel₀ n0
    rw [piece,hB,hQ,pow_succ] at e
    rw [← mul_assoc _ P T,←e]; ring
  have x := congrArg (eval (1:ℤ)) g
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,sub_self,zero_mul,zero_sub] at x
  obtain ⟨z,l,u⟩ := price_at hm (T.eval 1)
  refine ⟨z,abs_le.mpr ⟨by omega,by omega⟩,Q+P*C (4*z),?_,?_⟩
  · rw [climb,hQ,piece]; ring
  rw [eval_add,eval_mul,eval_C]
  have f : m*(Q.eval 1 + P.eval 1*(4*z)) = P.eval 1*(4*z*m-T.eval 1) := by
    rw [mul_sub,←x]; ring
  constructor
  · apply pos_of_mul_pos_right _ hm.le
    rw [f]; exact mul_pos p l
  apply le_of_mul_le_mul_left _ hm
  rw [f]
  convert mul_le_mul_of_nonneg_left u p.le using 1
  ring

end Refinement

end
end Shortest.Frequency
