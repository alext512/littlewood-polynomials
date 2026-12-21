import Sw.Tint

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

variable {F G : ℤ[X]} {i j : ℕ}

def dot (F : ℤ[X]) : ℤ[X] →+ ℤ where
  toFun G := (tint F.coeff G).eval 1
  map_zero' := by simp
  map_add' G H := by rw [map_add,eval_add]

theorem commute (F G : ℤ[X]) : dot F G = dot G F := by
  have v : tint F.coeff G = tint G.coeff F := by
    ext i
    rw [tint_coeff,tint_coeff,mul_comm]
  change (tint F.coeff G).eval 1 = (tint G.coeff F).eval 1
  rw [v]

theorem scale (F G : ℤ[X]) (k : ℤ) : dot F (C k*G) = k*dot F G := by
  change (tint F.coeff (C k*G)).eval 1 = k*(tint F.coeff G).eval 1
  rw [tint_times,eval_mul,eval_C]

theorem shift (F G : ℤ[X]) (d : ℕ) : dot (X^d*F) (X^d*G) = dot F G := by
  change (tint (X^d*F).coeff (X^d*G)).eval 1 = (tint F.coeff G).eval 1
  have v : (fun j => (X^d*F).coeff (j+d)) = F.coeff := funext fun _ => coeff_X_pow_mul ..
  rw [tint_X,v,eval_mul,eval_pow,eval_X,one_pow,one_mul]

theorem energy (F : ℤ[X]) :
    dot F F = ∑ i ∈ range (F.natDegree+1), (F.coeff i)^2 := by
  change (tint F.coeff F).eval 1 = _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (tint_len _ _))]
  simp only [one_pow,mul_one,tint_coeff,sq]

theorem pos (F : ℤ[X]) : 0 ≤ dot F F := by
  rw [energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem two_sites (F : ℤ[X]) (j : ℕ) (p : 0 < j) :
    (F.coeff 0)^2 + (F.coeff j)^2 ≤ dot F F := by
  let t := max F.natDegree j + 1
  change _ ≤ (tint F.coeff F).eval 1
  rw [eval_eq_sum_range' (show (tint F.coeff F).natDegree < t from
    Nat.lt_succ_of_le ((tint_len _ _).trans (le_max_left _ _)))]
  simp only [one_pow,mul_one,tint_coeff,← sq]
  have sub : ({0,j} : Finset ℕ) ⊆ range t := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    unfold t
    omega
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun i => (F.coeff i)^2)
    sub (fun i _ _ => sq_nonneg _)
  rw [sum_insert (by simpa using p.ne : 0 ∉ ({j} : Finset ℕ)),sum_singleton] at g
  exact g

theorem add_square (F G : ℤ[X]) :
    dot (F+G) (F+G) = dot F F + 2 * dot F G + dot G G := by
  rw [map_add,commute _ F,commute _ G,map_add,map_add,commute G F]
  ring

theorem weighted (F G : ℤ[X]) (k : ℤ) :
    dot (C k*F+G) (C k*F+G) = k^2*dot F F + 2*k * dot F G + dot G G := by
  rw [add_square,scale,commute _ F,scale,commute _ G,scale,commute G F]
  ring

end Smooth

end
end Shortest.Frequency
