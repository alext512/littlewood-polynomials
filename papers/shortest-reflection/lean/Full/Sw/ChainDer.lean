import Sw.ChainPower

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

theorem power_der (n : ℕ) :
    (X : ℤ[X]) * derivative (X^n-1) = C (n:ℤ)*X^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← C_1 (R:=ℤ),derivative_sub,derivative_C,sub_zero,derivative_X_pow,Nat.succ_sub_one,pow_succ]
    simp
    ring

theorem point_der (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    (ζ^(p^j)-1)*(ζ*aeval ζ (derivative (phi d))) = d := by
  have eq : (X^(p^j)-1) * phi d = X^d-1 := by rw [e]; exact phi_factor hp _
  have f : aeval ζ (phi d) = 0 := (point (by rw [e]; exact pow_pos hp.pos _) prim).mp (dvd_refl _)
  have st := power_der d
  rw [←eq,derivative_mul] at st
  have g := congrArg (aeval ζ) st
  simp only [map_mul,map_add,map_pow,map_sub,map_one,aeval_X,f,mul_zero,zero_add,prim.pow_eq_one,
    mul_one] at g
  rw [mul_left_comm]
  simpa using g

theorem not_lower (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    ζ^(p^j)-1 ≠ 0 := by
  rw [sub_ne_zero,Ne,prim.pow_eq_one_iff_dvd]
  intro dvd
  exact (not_le_of_gt (show p^j < d by rw [e]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)))
    (Nat.le_of_dvd (pow_pos hp.pos _) dvd)

theorem derivative_formula (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    ζ*aeval ζ (derivative (phi d)) = d/(ζ^(d/p)-1) := by
  rw [show d/p=p^j by rw [e,pow_succ',Nat.mul_div_cancel_left _ hp.pos],
    eq_div_iff (not_lower hp e prim),mul_comm]
  exact point_der hp e prim

end Factors

end
end Shortest.Frequency
