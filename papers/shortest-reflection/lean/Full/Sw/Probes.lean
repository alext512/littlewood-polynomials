import Sw.Blend

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

variable {m D j : ℕ} {F : ℤ[X]} {a b k : ℤ}

theorem dot_one (F : ℤ[X]) : dot F 1 = F.coeff 0 := by
  have v : tint F.coeff 1 = C (F.coeff 0) := by
    ext i
    rw [tint_coeff,coeff_one,coeff_C]
    split <;> simp_all
  change (tint F.coeff 1).eval 1 = _
  rw [v,eval_C]

theorem dot_slots (h : 0 < j) (p : k^2=1) :
    dot (C k*1 + X^j*1) (C k*1 + X^j*1) = 2 := by
  rw [weighted,shift,commute 1 (X^j*1),dot_one,dot_one,
    coeff_X_pow_mul',if_neg (by omega),p]
  simp

theorem Filter.probe (f : Filter m D F) (h : 0 < j) (p : k^2=1) :
    (k*f.kernel.coeff 0)^2 + (k*f.kernel.coeff j+f.kernel.coeff 0)^2 ≤
      f.top^2*2 := by
  have t := (two_sites _ _ h).trans (f.contracts (C k*1 + X^j*1))
  rw [dot_slots h p,mul_one,mul_one,mul_add,mul_comm _ (C k),mul_comm _ (X^j),
    coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),
    add_zero,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self] at t
  exact t

theorem Filter.tight (f : Filter m D F) (h : 0 < j) :
    f.kernel.coeff 0 * |f.kernel.coeff j| ≤ f.top^2 - f.kernel.coeff 0^2 := by
  rcases le_total 0 (f.kernel.coeff j) with p|p
  · rw [abs_of_nonneg p]
    nlinarith [f.probe h (by decide : (1:ℤ)^2=1)]
  rw [abs_of_nonpos p]
  nlinarith [f.probe h (by decide : (-1:ℤ)^2=1)]

theorem account {a u v n : ℤ} (p : 0 < u) (l : 0 ≤ a) (r : a ≤ u)
    (n0 : 2^115 ≤ n) (b : n*(u-a) ≤ 2^114*u) (e : a*|v| ≤ u^2-a^2) :
    0 < a ∧ n * |v| ≤ 2^120 * a := by
  have aa : u ≤ 2*a := by linarith [mul_le_mul_of_nonneg_right n0 (sub_nonneg.mpr r)]
  have pa : 0 < a := by omega
  have t : |v| ≤ 4*(u-a) := by
    apply le_of_mul_le_mul_left _ pa
    have := mul_le_mul_of_nonneg_right (by omega : u+a ≤ 4*a) (sub_nonneg.mpr r)
    linarith
  exact ⟨pa,by linarith [mul_le_mul_of_nonneg_left t (by omega : 0 ≤ n)]⟩

theorem Filter.centre (f : Filter m (2^55) F) {n : ℕ} (a : 2^115 ≤ n)
    (w : n ≤ 2^57*m) (hj : 0 < j) :
    0 < f.kernel.coeff 0 ∧ (n:ℤ)*|f.kernel.coeff j| ≤ 2^120 * f.kernel.coeff 0 := by
  refine account f.positive f.base f.cheap (by exact_mod_cast a) ?_ (f.tight hj)
  have z : (n:ℤ) ≤ 2^57*m := by exact_mod_cast w
  have h := f.gap
  push_cast at h
  linarith [mul_le_mul_of_nonneg_right z (sub_nonneg.mpr f.cheap),f.positive]

end Smooth

end
end Shortest.Frequency
