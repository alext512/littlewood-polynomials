import SignReserve.Window

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Elementary coefficient height from consecutive integer evaluations.
This bound is only for controlling sizes in the finite construction. -/
theorem interpolate {P : ℤ[X]} {m x : ℕ} {T B : ℤ}
    (deg : P.natDegree ≤ m) (t : 1 ≤ T) (small : (x:ℤ)+m ≤ T) (pos : 0 ≤ B)
    (samples : ∀ a : ℕ, x ≤ a → a ≤ x+m → |P.eval (a:ℤ)| ≤ B) (i : ℕ) :
    |P.coeff i| ≤ B * (8*T)^m := by
  induction m generalizing P x B i with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)
    have val := samples x le_rfl le_rfl
    conv_lhs at val => rw [eq,eval_C]
    rw [eq,coeff_C,pow_zero,mul_one]
    split
    · exact val
    · rw [abs_zero]; exact pos
  | succ m ih =>
    let Q := P /ₘ (X - C (x:ℤ))
    have low : Q.natDegree ≤ m := by
      unfold Q
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
      omega
    have split : C (P.eval (x:ℤ)) + (X - C (x:ℤ)) * Q = P := by
      rw [← modByMonic_X_sub_C_eq_C_eval]
      exact modByMonic_add_div P (monic_X_sub_C _)
    have val := samples x le_rfl (by omega)
    have high (a : ℕ) (u : x+1 ≤ a) (v : a ≤ x+1+m) : |Q.eval (a:ℤ)| ≤ 2*B := by
      have e := congrArg (Polynomial.eval (a:ℤ)) split
      rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at e
      have ge : (1:ℤ) ≤ (a:ℤ)-x := by omega
      calc
        _ ≤ |(a:ℤ)-x| * |Q.eval (a:ℤ)| := le_mul_of_one_le_left (abs_nonneg _) (ge.trans (le_abs_self _))
        _ = |P.eval (a:ℤ)-P.eval (x:ℤ)| := by rw [← abs_mul,← e,add_sub_cancel_left]
        _ ≤ _ := (abs_sub _ _).trans (by have := samples a (by omega) (by omega); omega)
    let H := B * (8*T)^m
    have lim (j) : |Q.coeff j| ≤ 2*H := by
      have a := ih low (x:=x+1) (by omega) (by omega : 0 ≤ 2*B) high j
      rwa [mul_assoc] at a
    have h : B ≤ H := le_mul_of_one_le_right pos (one_le_pow₀ (by omega))
    have h0 := pos.trans h
    have h1 : H ≤ T * H := le_mul_of_one_le_left h0 t
    have c0 : |(C (P.eval (x:ℤ)) : ℤ[X]).coeff i| ≤ H := by
      rw [coeff_C]
      split
      · exact val.trans h
      · exact abs_zero.le.trans h0
    have c1 : |(X * Q).coeff i| ≤ 2*H := by
      cases i with
      | zero => rw [coeff_X_mul_zero,abs_zero]; omega
      | succ j => rw [coeff_X_mul]; exact lim _
    have c2 : |(C (x:ℤ) * Q).coeff i| ≤ T*(2*H) := by
      rw [coeff_C_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg x)]
      exact mul_le_mul (by omega) (lim i) (abs_nonneg _) (by omega)
    conv_lhs => rw [←split,sub_mul,coeff_add,coeff_sub]
    refine (abs_add_le ..).trans ((add_le_add c0 ((abs_sub ..).trans (add_le_add c1 c2))).trans ?_)
    calc
      _ ≤ 8*T*H := by linarith only [h1,h0]
      _ = _ := by unfold H; ring

end
end SignReserve
