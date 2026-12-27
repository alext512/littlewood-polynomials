import LocalXII.ExampleWord

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

theorem power_law (x : ℤ[X]) (k : ℕ) : 1-x ∣ 1-x^k := by
  refine ⟨∑ i ∈ range k, x^i,?_⟩
  have eq := geom_sum_mul x k
  linear_combination eq

theorem common (i : ℕ) : base ∣ expand ℤ i relation := by
  simp only [relation,base,_root_.map_mul,_root_.map_sub,map_one,expand_X,_root_.map_pow]
  apply dvd_mul_of_dvd_left
  rw [← pow_mul (X:ℤ[X]) i 2,mul_comm i 2,pow_mul]
  exact mul_dvd_mul (power_law _ _) (power_law _ _)

def a (x : ℚ[X]) :=
  let t := x^4
  C (1/2:ℚ) * (-2 - (-8+(2*t+3)*(3-t+t^2))*(2-t-t^2))
def b (x : ℚ[X]) :=
  C (1/2:ℚ) * (1-x) * (2+x^4) * (2*x^4+3)

theorem half : C (1/2:ℚ) * (2:ℚ[X]) = 1 := by
  rw [show (2:ℚ[X]) = C 2 by rw [map_ofNat],← _root_.map_mul]
  norm_num

theorem identity :
    lifts ℚ base = a X * lifts ℚ relation + b X * (expand ℚ 2 (lifts ℚ relation)) := by
  simp only [a,b,SignReserve.lifts,relation,base,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_pow,map_X,_root_.map_mul,_root_.map_sub,
    _root_.map_one,_root_.map_pow,expand_X]
  linear_combination -((1-X)*(1-X^2)) * half

theorem certified : Comb (lifts ℚ relation) 11 (lifts ℚ base) := by
  let f := fun i : ℕ => if i=0 then a X else if i=1 then b X else 0
  refine ⟨f,?_⟩
  rw [← show 2 + 10 = 11 + 1 from rfl,sum_range_add]
  have z : ∑ i ∈ range 10, f (2+i) * expand ℚ (2+i+1) (lifts ℚ relation) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [show f (2+i) = 0 by simp [f,show 2+i ≠ 0 by omega,show 2+i ≠ 1 by omega],zero_mul]
  rw [z,add_zero,show (2:ℕ)=1+1 by rfl,Finset.sum_range_succ,Finset.sum_range_one]
  simpa [f] using identity

theorem correct_gcd : GcdOf relation 11 base :=
  relation_signed.finish base_monic (fun i _ => common (i+1)) certified

end Demo

end
end LocalXII
