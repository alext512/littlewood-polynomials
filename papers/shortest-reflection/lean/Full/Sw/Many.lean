import Sw.Cycle
import Mathlib.Algebra.Polynomial.Derivative

namespace Shortest
open Polynomial Finset Reflection

variable {d n b r : ℕ} {f : Word}

theorem derivative_row (n : ℕ) (f : Word) (b : ℕ) :
    X * derivative (poly n (weight f b)) = poly n (weight f (b+1)) := by
  simp only [poly, Obstruction.polynomial,map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow,weight,weight,pow_succ,← mul_assoc]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ' X]
    ring

/-- Raising multiplicity over ℤ, by cancellation on the cycle. -/
theorem raise_power {P : ℤ[X]} (hd : 0 < d) {r : ℕ} (hr : 0 < r)
    (h : (X^d-1)^r ∣ P) (h' : (X^d-1)^r ∣ X * derivative P) :
    (X^d-1)^(r+1) ∣ P := by
  obtain ⟨G,hG⟩ := h
  rw [hG,derivative_mul,derivative_pow,derivative_sub,derivative_one,sub_zero,
    derivative_X_pow] at h'
  have e : X * (C (r:ℤ)*(X^d-1)^(r-1)*(C (d:ℤ)*X^(d-1))*G+
      (X^d-1)^r * derivative G) =
      (X^d-1)^(r-1) * (C ((r:ℤ)*d)*X^d*G) + (X^d-1)^r*(X * derivative G) := by
    have H : (X:ℤ[X])^d = X^(d-1)*X := by rw [← pow_succ,Nat.sub_add_cancel hd]
    rw [map_mul]
    conv_rhs =>
      lhs; rhs; lhs; rhs; rw [H]
    ring
  rw [e,dvd_add_left (dvd_mul_right _ _)] at h'
  have hz : (X^d-1 : ℤ[X]) ≠ 0 := by
    intro he
    have H := congrArg (Polynomial.eval (0:ℤ)) he
    simp [hd.ne'] at H
  have hh : X^d-1 ∣ C ((r:ℤ)*d)*X^d*G := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (r-1) hz)).mp
    rwa [← pow_succ,Nat.sub_add_cancel hr]
  have hg := cancel_scalar_wrap hd (mul_ne_zero (by omega) (by omega)) hh
  rw [hG,pow_succ]
  exact mul_dvd_mul (dvd_refl _) hg

theorem many (hd : 0 < d)
    (hz : ∀ t < r, ∀ i < d, row n f (b+t) d i = 0) :
    (X^d-1)^r ∣ poly n (weight f b) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    by_cases hr : r = 0
    · subst r
      rw [pow_one]
      exact (weighted_cycle_iff hd).mpr (hz 0 (by omega))
    apply raise_power hd (Nat.pos_of_ne_zero hr)
    · apply ih
      exact fun t ht => hz t (by omega)
    rw [derivative_row]
    refine ih fun t ht => ?_
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact hz (t+1) (by omega)

theorem power_of_rows (hd : 0 < d)
    (hz : ∀ t < r, ∀ i < d, row n f t d i = 0) :
    (X^d-1)^r ∣ poly n f := by
  have hw : weight f 0 = f := by funext i; simp [weight]
  simpa only [hw] using many (f:=f) (b:=0) (r:=r) hd
    (fun t ht => by rw [zero_add]; exact hz t ht)

theorem lower_cycle {p m k j : ℕ}
    (hp : Nat.Prime p) (hm : ∃ t, m = p^t) (hs : Signs n f) (ho : Vanishes n k f)
    (low : r-1+m+j*((p-1)*m) ≤ k) (high : n^r < p^j) :
    (X^(p*m)-1)^r ∣ poly n f := by
  have hd : 0 < p*m := by
    obtain ⟨t,rfl⟩ := hm
    exact Nat.mul_pos hp.pos (Nat.pow_pos hp.pos)
  apply power_of_rows hd
  intro b hb i _
  by_cases hn : 0 < n
  · exact row_vanish hp hm hs ho (j:=j) (by omega)
      (lt_of_le_of_lt (Nat.pow_le_pow_right hn hb) high) i
  · simp [row,show n = 0 by omega]

end Shortest
