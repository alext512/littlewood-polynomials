import Sw.OrbitResultant

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

theorem value_residue (pd : 0 < d) (h : phi d ∣ A-B) :
    size d A = size d B := by
  rw [size,size,value,value]
  congr 1
  apply prod_congr rfl
  intro z hz
  have g := (point pd ((mem_primitiveRoots pd).mp hz)).mp h
  rwa [map_sub,sub_eq_zero] at g

theorem monotone (pd : 0 < d) (h : LocalDiv d A B) (live : ¬ phi d ∣ B) :
    size d A ≤ size d B := by
  obtain ⟨R,g⟩ := h
  have r : ¬ phi d ∣ R := by
    intro w
    have e := dvd_add g (dvd_mul_of_dvd_right w A)
    rw [sub_add_cancel] at e
    contradiction
  rw [value_residue pd g,times_size]
  exact le_mul_of_one_le_right (norm_nonneg _) (lower pd r)

theorem basic (h : 1 < d) : size d (1-X) = toll d := by
  have pd := Nat.zero_lt_of_lt h
  have prim := Complex.isPrimitiveRoot_exp d pd.ne'
  haveI : NeZero d := ⟨pd.ne'⟩
  have t := toll_at h
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots prim,eval_prod] at t
  have eq : value d (1-X) = (toll d:ℂ) := by
    simpa only [value,map_sub,map_one,aeval_X,eval_sub,eval_X,eval_C] using t
  rw [size,eq,Complex.norm_natCast]

theorem priced (hp : Nat.Prime p) (e : d=p^(j+1)) : size d (1-X) = p := by
  rw [e,basic (one_lt_pow₀ hp.one_lt (by omega)),toll_prime hp]

end Conjugates

end
end Shortest.Frequency
