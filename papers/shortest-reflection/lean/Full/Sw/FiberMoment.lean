import Sw.FiberPeak

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

open Symmetry Spectrum

theorem raw_poly (n b : ℕ) (u : Word) (ζ : ℂ) :
    Spectrum.raw ((poly n u).map (Int.castRingHom ℂ)) b ζ =
      aeval ζ (poly n (weight u b)) := by
  rw [raw_signal,agrees]
  simp only [poly,Obstruction.polynomial,map_sum,act_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [C_mul_X_pow_eq_monomial,act_mono,zero_add,wave,map_mul,map_pow,aeval_X,aeval_C,weight]
  simp [mul_comm,mul_left_comm,mul_assoc]

theorem projected_moment (hp : Nat.Prime p) (hm : 0 < m)
    (prim : IsPrimitiveRoot ζ (p*m)) (n b : ℕ) (u : Word) :
    readAt (p*m) (project p m (integral (row n u b (p*m)))) ζ =
      Spectrum.raw ((poly n u).map (Int.castRingHom ℂ)) b ζ := by
  rw [keeps hp hm prim,raw_poly,folded (Nat.mul_pos hp.pos hm) prim.pow_eq_one]
  simp only [readAt,integral,row_slot]

end Fibers

end
end Shortest.Frequency
