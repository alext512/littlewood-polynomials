import Sw.FiberKernel

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

/-- Differences from the last cell in each fiber. -/
def differences (p m : ℕ) (u : Word) (x : ℕ) :=
  u x - u (m*(p-1) + x%m)

theorem final_zero (p : ℕ) (ha : a < m) (u : Word) :
    differences p m u (m*(p-1)+a) = 0 := by
  rw [differences,Nat.mul_add_mod,Nat.mod_eq_of_lt ha,sub_self]

theorem erase_last (hp : Nat.Prime p) (e : m=p^j) (prim : IsPrimitiveRoot ζ (p*m))
    (u : Word) : readAt (p*m) (integral (differences p m u)) ζ = readAt (p*m) (integral u) ζ := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  rw [readAt,readAt,rectangles p m,rectangles p m]
  refine sum_congr rfl fun a ha => ?_
  simp only [integral,differences,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp ha),
    Int.cast_sub,sub_mul,sum_sub_distrib,←mul_sum,
    kill_const hp rfl (Nat.mul_pos hp.pos pm) prim,mul_zero,sub_zero]

theorem visible (hp : Nat.Prime p) (e : m=p^j) (prim : IsPrimitiveRoot ζ (p*m))
    (u : Word) (t : ∀ a < m, u (m*(p-1)+a)=0)
    (h : readAt (p*m) (integral u) ζ = 0) :
    ∀ x < p*m, u x = 0 := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  have g := (integral_kernel hp e prim u).mp h
  intro x hx
  have a := g _ (Nat.mod_lt x pm) (x/m) ((Nat.div_lt_iff_lt_mul pm).mpr hx)
  have b := g _ (Nat.mod_lt x pm) (p-1) (by have := hp.pos; omega)
  rw [Nat.div_add_mod] at a
  rw [integral, t _ (Nat.mod_lt x pm),Int.cast_zero] at b
  simpa only [integral,Int.cast_eq_zero] using a.trans b.symm

end Fibers

end
end Shortest.Frequency
