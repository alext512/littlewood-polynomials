import Sw.FiberProject

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

theorem kill_const (hp : Nat.Prime p) (e : d=p*m) (pd : 0 < d)
    (prim : IsPrimitiveRoot ζ d) (a : ℕ) :
    ∑ i ∈ range p, ζ^(m*i+a) = 0 := by
  have z : IsPrimitiveRoot (ζ^m) p :=
    IsPrimitiveRoot.pow pd prim (e.trans (Nat.mul_comm _ _))
  have t : ∑ i ∈ range p, (ζ^m)^i = 0 := by
    simpa [Nat.mod_eq_of_lt hp.one_lt] using full z 1
  simp only [pow_add,pow_mul,←sum_mul,t,zero_mul]

theorem keeps (hp : Nat.Prime p) (hm : 0 < m)
    (prim : IsPrimitiveRoot ζ (p*m)) (y : ℕ → ℂ) :
    readAt (p*m) (project p m y) ζ = readAt (p*m) y ζ := by
  rw [readAt,readAt,rectangles p m,rectangles p m]
  refine sum_congr rfl fun a ha => ?_
  simp only [on_fiber _ _ (mem_range.mp ha),sub_mul,sum_sub_distrib,←mul_sum,
    kill_const hp rfl (Nat.mul_pos hp.pos hm) prim,mul_zero,sub_zero]

theorem inverse_sum (prim : IsPrimitiveRoot ζ d) (ha : a < d) (y : ℕ → ℂ) :
    ∑ k ∈ range d, readAt d y (ζ^k) * conj ((ζ^k)^a) = (d:ℂ)*y a := by
  simp only [readAt,sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range d, y i*(if i=a then (d:ℂ) else 0) := by
      exact sum_congr rfl fun i hi => by
        rw [←mul_sum,orthogonal prim (mem_range.mp hi) ha]
    _ = _ := by simp [mul_ite,mem_range,ha,mul_comm]

end Fibers

end
end Shortest.Frequency
