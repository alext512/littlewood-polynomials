import LocalXII.ExampleGcd
import LocalXII.Necessary
import LocalXII.Carry

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

open Arithmetic Spec
variable {n : ℕ} {w : ℕ → ℤ}

theorem upper_four (hn : n % 8 = 4) : Spec.T n ≤ 4 := by
  by_contra! h
  have large : 3 ≤ n.factorization 2 := by
    by_contra! sm
    exact not_le.mpr h (Nat.pow_le_pow_right (by decide : 0 < 2) (show n.factorization 2 ≤ 2 by omega))
  have d : 8 ∣ n := (pow_dvd_pow 2 large).trans (Nat.ordProj_dvd n 2)
  omega

theorem no_extra (hn : n % 8 = 4) (signs : Obstruction.Signs n w)
    (div : base ∣ Obstruction.polynomial n w) : Exactly 2 (Obstruction.polynomial n w) := by
  have factor : base = (X-1)^2 * (X+1) := by unfold base; ring
  refine ⟨(dvd_mul_right _ (X+1)).trans (factor ▸ div),?_⟩
  rintro ⟨Q,h⟩
  have root : eval (-1:ℤ) (Obstruction.polynomial n w) = 0 := by
    obtain ⟨V,e⟩ := div
    rw [e,factor,eval_mul,eval_mul]
    norm_num
  have r : X + (1:ℤ[X]) ∣ Q := by
    rw [h,eval_mul] at root
    have e : eval (-1:ℤ) Q = 0 := (mul_eq_zero.mp root).resolve_left (by norm_num)
    rw [← sub_neg_eq_add,← map_one (C : ℤ →+* ℤ[X]),← map_neg,dvd_iff_isRoot,IsRoot.def]
    exact e
  obtain ⟨U,e⟩ := r
  have eq : (X-1:Two[X])^4 * U.map modTwo = ones Two n := by
    rw [← signs_parity signs,h,e]
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_sub,
      map_X,Polynomial.map_one]
    rw [show (X+1:Two[X]) = X-1 by rw [sub_eq_add_neg,show (-1:Two[X])=1 by
          rw [← C_1,← map_neg,show (-1:Two)=1 by decide]]]
    ring
  have fail := (binary_limit (k:=4) (show 0 < n by omega)).mp (eq ▸ dvd_mul_right _ _)
  exact not_le.mpr fail (upper_four hn)

/-- The corrected fourth coordinate, doubled to avoid division. -/
theorem four_block (j : ℤ) :
    (1:ℤ)-1-1+1 = 0 ∧ j-(j+1)-(j+2)+(j+3) = 0 ∧
    j*(j-1)-(j+1)*j-(j+2)*(j+1)+(j+3)*(j+2) = 2*2 :=
  ⟨rfl,by ring,by ring⟩

theorem example_exact {w : ℕ → ℤ} (signs : Obstruction.Signs (4*13^30) w)
    (div : base ∣ Obstruction.polynomial (4*13^30) w) :
    Exactly 2 (Obstruction.polynomial (4*13^30) w) :=
  no_extra (by decide) signs div

end Demo

end
end LocalXII
