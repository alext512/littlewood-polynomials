import Arithmetic.Taylor

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {d D n j : ℕ} {z : ℂ} {P Q : ℂ[X]}

/-- The coefficient of (X-z)^j in the Taylor expansion, without factorials. -/
def jet (z : ℂ) (j : ℕ) (Q : ℂ[X]) : ℂ := eval z (hasseDeriv j Q)

theorem jet_sub (z : ℂ) (j : ℕ) (P Q : ℂ[X]) :
    jet z j (P-Q) = jet z j P - jet z j Q := by
  simp only [jet,_root_.map_sub,eval_sub]

theorem jet_add (z : ℂ) (j : ℕ) (P Q : ℂ[X]) :
    jet z j (P+Q) = jet z j P + jet z j Q := by
  simp only [jet,_root_.map_add,eval_add]

theorem jet_C_mul (z : ℂ) (j : ℕ) (a : ℂ) (P : ℂ[X]) :
    jet z j (C a * P) = a * jet z j P := by
  rw [jet,jet,← taylor_coeff,← taylor_coeff,taylor_mul,taylor_C,coeff_C_mul]

theorem jet_factor (z : ℂ) (j : ℕ) (Q : ℂ[X]) :
    jet z j ((X-C z)^j * Q) = eval z Q := by
  have h : taylor z ((X-C z)^j) = X^j := by
    change taylorAlgHom z ((X-C z)^j) = X^j
    rw [_root_.map_pow,_root_.map_sub,taylorAlgHom_apply,taylor_X,taylorAlgHom_apply,
      taylor_C,add_sub_cancel_right]
  rw [jet,← taylor_coeff,taylor_mul,h]
  simpa only [zero_add,add_zero,taylor_coeff_zero] using coeff_X_pow_mul (taylor z Q) j 0

theorem jet_mul_pow (j : ℕ) (Q : ℂ[X]) (root : eval z P = 0) :
    jet z j (P^j * Q) = eval z (derivative P)^j * eval z Q := by
  obtain ⟨A,rfl⟩ := dvd_iff_isRoot.mpr root
  rw [mul_pow,mul_assoc,jet_factor,eval_mul,eval_pow,derivative_mul,
    _root_.map_sub,derivative_X,derivative_C]
  simp

theorem jet_mul (P Q : ℂ[X]) (low : (X-C z)^j ∣ P) :
    jet z j (P*Q) = jet z j P * eval z Q := by
  obtain ⟨A,rfl⟩ := low
  rw [mul_assoc,jet_factor,jet_factor,eval_mul]

theorem jet_flat (z : ℂ) (j : ℕ) (Q : ℂ[X]) (h : (X-C z)^(j+1) ∣ Q) :
    jet z j Q = 0 :=
  (taylor_dvd_iff z Q).mp h _ (Nat.lt_succ_self _)

theorem jet_raise (z : ℂ) (j : ℕ) (Q : ℂ[X]) (h : (X-C z)^j ∣ Q)
    (zero : jet z j Q = 0) : (X-C z)^(j+1) ∣ Q := by
  obtain ⟨A,rfl⟩ := h
  rw [jet_factor] at zero
  rw [pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr zero)

theorem jet_sum {ι : Type} (z : ℂ) (j : ℕ) (S : Finset ι) (V : ι → ℂ[X]) :
    jet z j (∑ i ∈ S, V i) = ∑ i ∈ S, jet z j (V i) := by
  rw [jet,map_sum,eval_finset_sum]
  rfl

end
end LocalXII
