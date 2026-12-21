import Sw.FiberSynthesis

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

def integral (u : Word) (x : ℕ) : ℂ := u x

theorem read_poly (d : ℕ) (u : Word) (ζ : ℂ) :
    readAt d (integral u) ζ = aeval ζ (poly d u) := by
  unfold readAt poly Obstruction.polynomial
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul,map_pow,aeval_X,aeval_C]; rfl

theorem integral_kernel (hp : Nat.Prime p) (e : m=p^j) (prim : IsPrimitiveRoot ζ (p*m))
    (u : Word) : readAt (p*m) (integral u) ζ = 0 ↔ flat p m (integral u) := by
  have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  constructor
  · intro l
    rw [read_poly,←point (Nat.mul_pos hp.pos pm) prim] at l
    intro a ha i hi
    have t := constant hp e ha hi l
    rw [direct_slot _ (node pm ha hi),direct_slot _ (ha.trans_le (Nat.le_mul_of_pos_left _ hp.pos))] at t
    unfold integral
    exact_mod_cast t
  intro l
  rw [readAt,rectangles p m]
  refine sum_eq_zero fun a ha => ?_
  calc
    _ = ∑ i ∈ range p, integral u a * ζ^(m*i+a) :=
      sum_congr rfl fun i hi => by rw [l _ (mem_range.mp ha) _ (mem_range.mp hi)]
    _ = 0 := by rw [←mul_sum,kill_const hp rfl (Nat.mul_pos hp.pos pm) prim, mul_zero]

theorem unique_projection (hp : Nat.Prime p) (e : m=p^j) (prim : IsPrimitiveRoot ζ (p*m))
    (u v : Word) (h : readAt (p*m) (integral u) ζ = readAt (p*m) (integral v) ζ)
    (hi : i < p*m) :
    project p m (integral u) i = project p m (integral v) i := by
  have pd := Nat.zero_lt_of_lt hi
  rw [read_poly,read_poly,←sub_eq_zero,←map_sub,←point pd prim] at h
  rw [synthesize hp e hi,synthesize hp e hi]
  refine congrArg (· / ((p*m:ℕ):ℂ)) (sum_congr rfl fun z hz => ?_)
  rw [read_poly,read_poly]
  have g := (point pd ((mem_primitiveRoots pd).mp hz)).mp h
  rw [map_sub,sub_eq_zero] at g
  rw [g]

end Fibers

end
end Shortest.Frequency
