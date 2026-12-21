import Symmetry.Descent

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The integer identity needed in the reverse direction to
Obstruction.iterate_step. It is an identity modulo the cycle sum. -/

variable {a b k s Z : ℕ}

def phi : ℤ[X] := block 1 29

theorem phi_mul : phi * delta 1 = delta 29 := by
  simpa only [Nat.mul_one,phi] using (block_difference 1 29).symm

theorem phi_value : eval (1:ℤ) phi = 29 := by
  simp [phi,block,eval_finset_sum]

theorem period_subtract : ∃ V : ℤ[X], delta 1 ^ 28 = phi + C 29 * V ∧
    delta 1 ∣ 1+V := by
  obtain ⟨V,h⟩ := difference29 1
  have e : delta 1 ^ 28 = phi + C 29 * V := by
    apply mul_right_cancel₀ (delta_ne (by decide : 0 < 1))
    rw [← pow_succ, add_mul,phi_mul]
    simpa only [Nat.mul_one,mul_assoc,mul_comm (delta 1) V] using h
  refine ⟨V,e,?_⟩
  have z := congrArg (eval (1:ℤ)) e
  simp only [eval_pow,eval_add,eval_mul,eval_C,phi_value,delta,
    eval_sub,eval_X,eval_one,pow_one,sub_self,zero_pow (by decide : 28 ≠ 0)] at z
  rw [delta,pow_one, ← C_1,dvd_iff_isRoot, IsRoot.def,eval_add,eval_C]
  omega

theorem ramification : ∃ Q : ℤ[X], phi ∣ C 29 - delta 1 ^ 28 * Q := by
  obtain ⟨V,h,U,e⟩ := period_subtract
  let S := ∑ i ∈ range 28, (1+V)^i
  have t : S * V = (1+V)^28 - 1 := by
    simpa [S] using geom_sum_mul (1+V) 28
  refine ⟨C 29 * U^28 - S,S,?_⟩
  calc
    _ = C 29 - C 29 * (delta 1 * U)^28 + delta 1 ^ 28 * S := by rw [mul_pow]; ring
    _ = _ := by
      rw [← e,h]
      calc
        _ = phi * S + C 29 * (S*V - ((1+V)^28-1)) := by ring
        _ = _ := by rw [t,sub_self,mul_zero,add_zero]

theorem delta_mod {Z : ℕ} (e : Z%29 = 1) : delta 29 ∣ delta Z - delta 1 := by
  have t : 29 ∣ Z-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have f : delta Z - delta 1 = delta (Z-1) * X := by
    rw [delta,delta,delta,sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ Z),pow_one]
    ring
  rw [f]
  exact dvd_mul_of_dvd_left (delta_dvd t) _

theorem to_step {T : ℤ[X]} (z : Z%29 = 1) (h : delta 1 ^ k ∣ T) :
    ∃ V : ℤ[X], delta Z ^ k ∣ V ∧ delta 29 ∣ V-T := by
  obtain ⟨B,rfl⟩ := h
  refine ⟨_,dvd_mul_right (delta Z ^ k) B,?_⟩
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_trans (delta_mod z) (sub_dvd_pow_sub_pow _ _ _)) _

end

end Symmetry
