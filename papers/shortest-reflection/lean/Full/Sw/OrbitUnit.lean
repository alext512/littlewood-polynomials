import Sw.OrbitInteger

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

theorem size_one (d : ℕ) : size d 1 = 1 := by simp [size,value]

theorem times_size (d : ℕ) (A B : ℤ[X]) : size d (A*B) = size d A * size d B := by
  rw [size,times,norm_mul]
  rfl

theorem pow_size (d i : ℕ) (A : ℤ[X]) : size d (A^i) = size d A ^ i := by
  rw [size,raised,norm_pow]
  rfl

theorem prod_size {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    size d (∏ i ∈ s, f i) = ∏ i ∈ s, size d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,size_one]
  | insert x s hx ih => rw [prod_insert hx,prod_insert hx,times_size,ih]

theorem eval_eq (pd : 0 < d) {x : ℂ}
    (h : ∀ ζ, IsPrimitiveRoot ζ d → aeval ζ A = x) :
    size d A = ‖x‖^d.totient := by
  have t := (Complex.isPrimitiveRoot_exp d pd.ne').card_primitiveRoots
  rw [size,value,prod_congr rfl (fun ζ hζ => h ζ ((mem_primitiveRoots pd).mp hζ)),prod_const,t,norm_pow]

theorem unit (pd : 0 < d) (h : LocalDiv d A 1) : size d A = 1 := by
  obtain ⟨R,g⟩ := h
  have a : ∀ ζ : ℂ, IsPrimitiveRoot ζ d → aeval ζ (A*R) = 1 := by
    intro ζ p
    have e := (point pd p).mp g
    rwa [map_sub,map_one,sub_eq_zero,eq_comm] at e
  have e := eval_eq pd a
  rw [times_size,norm_one,one_pow] at e
  have z : ¬ phi d ∣ A*R := by
    have h := Complex.isPrimitiveRoot_exp d pd.ne'
    rw [point pd h,a _ h]
    exact one_ne_zero
  have l := lower pd (show ¬ phi d ∣ A from fun h => z (dvd_mul_of_dvd_left h _))
  have r := lower pd (show ¬ phi d ∣ R from fun h => z (dvd_mul_of_dvd_right h _))
  exact le_antisymm ((le_mul_of_one_le_right (zero_le_one.trans l) r).trans e.le) l

end Conjugates

end
end Shortest.Frequency
