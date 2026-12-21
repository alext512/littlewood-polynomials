import Sw.FiberMoment
import Sw.Half

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Reflection

theorem signs_mod (s : Signs n u) : reduce 2 (poly n u) = reduce 2 (layer n 1) := by
  simp only [layer,poly,Obstruction.polynomial,map_sum,one_mul]
  apply sum_congr rfl
  intro i hi
  have eq : ((u i:ℤ):ZMod 2) = 1 := by
    rcases s i (mem_range.mp hi) with h|h <;> rw [h] <;> norm_num
    decide
  simp [reduce]
  simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) eq

theorem binary_order (s : Signs n u) (e : n=m*2^j) (o : Odd m) :
    (X-1)^(2^j-1) ∣ reduce 2 (poly n u) ∧ ¬(X-1)^(2^j) ∣ reduce 2 (poly n u) := by
  rw [signs_mod s,layer_split n m j e]
  refine ⟨dvd_mul_right _ _,?_⟩
  have ne : (X-1 : (ZMod 2)[X]) ≠ 0 := by
    intro h
    have H := congrArg (Polynomial.eval (0:ZMod 2)) h
    simp at H
  have one : (reduce 2 (layer m 1)).eval 1 = 1 := by
    have mod : (m:ZMod 2) = 1 := by
      obtain ⟨l,rfl⟩ := o
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,show (2:ZMod 2)=0 by decide]
      ring
    simp [layer,reduce,Polynomial.eval_finset_sum,mod]
  intro dv
  conv_lhs at dv =>
    rw [show (2:ℕ)^j = 2^j-1+1 from (Nat.sub_add_cancel (Nat.two_pow_pos j)).symm,pow_succ]
  obtain ⟨R,g⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ ne)).mp dv
  have k := congrArg (eval (1:ZMod 2)) g
  rw [eval_pow,one,one_pow,eval_mul,eval_sub,eval_X,eval_one,sub_self,zero_mul] at k
  exact one_ne_zero k

end Fibers

end
end Shortest.Frequency
