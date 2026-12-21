import Sw.FiberMean
import Sw.Orthogonal

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

def avg (p m : ℕ) (y : ℕ → ℂ) (a : ℕ) : ℂ :=
  (∑ i ∈ range p, y (m*i+a)) / p

def project (p m : ℕ) (y : ℕ → ℂ) (x : ℕ) : ℂ := y x - avg p m y (x%m)

def readAt (d : ℕ) (y : ℕ → ℂ) (ζ : ℂ) : ℂ := ∑ x ∈ range d, y x * ζ^x

def flat (p m : ℕ) (y : ℕ → ℂ) := ∀ a < m, ∀ i < p, y (m*i+a) = y a

theorem on_fiber (p i : ℕ) (ha : a < m) (y : ℕ → ℂ) :
    project p m y (m*i+a) = y (m*i+a)-avg p m y a := by
  rw [project,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]

theorem projected_zero (hp : 0 < p) (ha : a < m) (y : ℕ → ℂ) :
    ∑ i ∈ range p, project p m y (m*i+a) = 0 := by
  simp only [on_fiber _ _ ha,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,avg]
  rw [mul_div_cancel₀ _ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne'),sub_self]

theorem orthogonal_flat (hp : 0 < p) (h : flat p m w) (y : ℕ → ℂ) :
    ∑ x ∈ range (p*m), project p m y x * conj (w x) = 0 := by
  rw [rectangles p m]
  apply sum_eq_zero
  intro b hb
  calc
    _ = ∑ i ∈ range p, project p m y (m*i+b) * conj (w b) :=
      sum_congr rfl fun i hi => by rw [h _ (mem_range.mp hb) _ (mem_range.mp hi)]
    _ = 0 := by rw [←sum_mul,projected_zero hp (mem_range.mp hb),zero_mul]

theorem rejects (hp : 0 < p) (h : ζ^m=1) (y : ℕ → ℂ) :
    readAt (p*m) (project p m y) ζ = 0 := by
  rw [readAt,rectangles p m]
  apply sum_eq_zero
  intro b hb
  simp only [pow_add,pow_mul,h,one_pow,one_mul,←sum_mul,projected_zero hp (mem_range.mp hb),zero_mul]

end Fibers

end
end Shortest.Frequency
