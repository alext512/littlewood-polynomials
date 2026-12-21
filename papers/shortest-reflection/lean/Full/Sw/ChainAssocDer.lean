import Sw.ChainDer

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

/-- φ(d)·(j+1)−p^j = φ(d)·(j+1−1/(p−1)). -/
theorem derivative_power (hp : Nat.Prime p) (e : d=p^(j+1)) :
    Same d (X*derivative (phi d)) ((X-1)^(d.totient*(j+1)-p^j)) := by
  have pd : 0 < d := by rw [e]; exact pow_pos hp.pos _
  have z := Complex.isPrimitiveRoot_exp d pd.ne'
  have live : ¬ phi d ∣ X^(p^j)-1 := by
    rw [point pd z,map_sub,map_one,map_pow,aeval_X]
    exact not_lower hp e z
  have first : Same d ((X^(p^j)-1)*(X*derivative (phi d))) (C (d:ℤ)) := by
    apply Same.of_eval pd z
    rw [map_mul,map_mul,map_sub,map_pow,aeval_X,map_one,point_der hp e z]
    simp
  have second : Same d (C (d:ℤ)) ((X-1)^(d.totient*(j+1))) := by
    have a := (same_prime hp e).power (j+1)
    rw [←pow_mul,←map_pow,←Nat.cast_pow,←e] at a
    exact a
  have le : p^j ≤ d.totient * (j+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))
    rw [e,Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one]
    exact Nat.le_mul_of_pos_right _ (by have := hp.one_lt; omega)
  have tail := (same_power hp e (le_refl j)).mul
    (Same.refl d ((X-1)^(d.totient*(j+1)-p^j)))
  rw [← pow_add,Nat.add_sub_of_le le] at tail
  exact ((first.trans second).trans tail.symm).remove pd live

end Factors

end
end Shortest.Frequency
