import Sw.SharpAbsorb
import Sw.LogFixed

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Short
open Symmetry Rays
variable {N k q m n L r x t : ℕ} {u : ℕ → ℤ} {A : ℤ[X]}

variable {d j p : ℕ} {μ : ℕ → ℕ}

theorem paper_80 (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (nd : 5703028 ≤ lg n) (dv : q ∣ 31^4)
    (r : Restriction (2^88) k q n 2851000 μ)
    (hd : d ∈ band (2^88)) (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    (d.totient:ℝ)*μ d ≤ 530000*Real.log p := by
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have kp : (k:ℝ) ≤ 1028812880431 := by exact_mod_cast hi
  rcases Nat.eq_zero_or_pos (μ d) with z|live
  · rw [z,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨b,e⟩ := mem_band.mp hd
  have z := orders_mem.mpr (show 0 < d ∧ d ≤ 2^88 by omega)
  rcases lt_or_ge (base k q d) (μ d) with ex|ex
  · have t := largeSetting lo hi nd dv
    have a := (largeCap lo hi nd dv r).1
    have pay := (spent t r z ex).trans (outer_bill a t.money hd hp eq)
    have dt := Nat.totient_pos.mpr (show 0 < d by omega)
    rw [le_div_iff₀ (by positivity),lg_bin,lg,←mul_div_assoc,le_div_iff₀ log2pos] at pay
    push_cast at pay
    linarith only [pay,mul_le_mul_of_nonneg_left LogTest.precise_two.1.le
      (by positivity : 0 ≤ (d.totient:ℝ) * μ d),show 0 ≤ (d.totient:ℝ)*μ d by positivity,
      mul_le_mul_of_nonneg_right kp lp.le,lp]
  rw [base,if_neg b.ne'] at ex
  split at ex
  next h =>
    have w : p ∣ d := by rw [eq,pow_succ]; exact dvd_mul_left _ _
    have c := hp.dvd_of_dvd_pow (w.trans (h.trans dv))
    have p31 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp c
    have de := Nat.le_of_dvd (by decide : 0 < 31^4) (h.trans dv)
    have m : (d.totient:ℝ)*μ d ≤ 923521 := by
      exact_mod_cast (show d.totient*μ d ≤ 923521 from (Nat.mul_le_mul
        ((Nat.totient_le d).trans de) ex).trans (by decide))
    rw [p31]
    have l := (LogTest.integer (d:=31) (j:=4) (by decide) (by decide)).natural
      (l:=3) (u:=4) (by decide +kernel) (by decide +kernel)
    simp only [Nat.cast_ofNat] at l ⊢
    linarith only [l.1,m]
  omega

end Short

end
end Shortest.Frequency
