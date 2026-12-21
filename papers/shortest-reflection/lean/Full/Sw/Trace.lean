import Sw.Root

namespace Shortest.Edge
open Polynomial Finset Rays
noncomputable section

def integer (p : ℕ) (F : ℤ[X]) : ℤ := slot p 0 (test p F * (1-X))

variable {p i : ℕ} {z : ℂ}

theorem trace (hp : Nat.Prime p) (hz : IsPrimitiveRoot z p) (F : ℤ[X]) :
    value p F = (integer p F : ℂ) := by
  have vanish : ∑ i ∈ range p, z^i = 0 := by
    simpa [Nat.mod_eq_of_lt hp.one_lt] using full hz 1
  have eq (i : ℕ) (hi : i ∈ range p) :
      aeval (z^i) (test p F * (1-X)) = value p F * (1-z^i) := by
    rw [map_mul,map_sub,map_one,aeval_X]
    by_cases h : i=0
    · simp [h]
    rw [test_at hp (root_at hp hz (mem_erase.mpr ⟨h,hi⟩))]
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [integer,←read hz,sum_congr rfl eq,←mul_sum,sum_sub_distrib,vanish,sub_zero,
    sum_const,card_range,nsmul_eq_mul,mul_one,mul_comm]

theorem root (hp : Nat.Prime p) : ∃ z : ℂ, IsPrimitiveRoot z p :=
  ⟨_,Complex.isPrimitiveRoot_exp p hp.ne_zero⟩

theorem integral (hp : Nat.Prime p) (F : ℤ[X]) : value p F = (integer p F : ℂ) := by
  obtain ⟨_,hz⟩ := root hp
  exact trace hp hz F

theorem normalize (hp : Nat.Prime p) : value p (1-X) = (p:ℂ) := by
  obtain ⟨z,hz⟩ := root hp
  haveI : Fact p.Prime := ⟨hp⟩
  have e := eval_one_cyclotomic_prime (R:=ℂ) (p:=p)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz,eval_prod] at e
  simpa only [value,map_sub,map_one,aeval_X,eval_sub,eval_X,eval_C] using e

theorem times (p : ℕ) (F G : ℤ[X]) : value p (F*G) = value p F * value p G := by
  simp only [value,map_mul,prod_mul_distrib]

theorem raised (p k : ℕ) (F : ℤ[X]) : value p (F^k) = value p F ^ k := by
  simp only [value,map_pow,prod_pow]

theorem geom_unit {n : ℕ} (hp : Nat.Prime p) (hn : ¬ p ∣ n) :
    value p (∑ i ∈ range n, (X:ℤ[X])^i) = 1 := by
  obtain ⟨z,hz⟩ := root hp
  have hz' := hz.pow_of_coprime n (hp.coprime_iff_not_dvd.mpr hn).symm
  have eq : value p (1-X^n) = value p (1-X) := by
    rw [value,value,←reindex hp hz (fun z => aeval z (1-X^n : ℤ[X])),
      ←reindex hp hz' (fun z => aeval z (1-X : ℤ[X]))]
    simp only [map_sub,map_one,map_pow,aeval_X]
    exact prod_congr rfl fun i _ => by rw [←pow_mul,←pow_mul,mul_comm]
  apply mul_right_cancel₀ (show value p (1-X) ≠ 0 by
    rw [normalize hp]; exact_mod_cast hp.ne_zero)
  rw [←times,one_mul,geom_sum_mul_neg]
  exact eq

end
end Shortest.Edge
