import Sw.Area

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d L : ℕ} {μ : ℕ → ℕ} {Y U : ℝ}

theorem est_high (y : 0 ≤ Y)
    (env : ∀ t ∈ band (L/d), ((d*t:ℕ):ℝ)*μ (d*t) ≤ Y) :
    (d:ℝ) * above μ L d ≤ Y*(2*lg L) := by
  unfold above
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ band (L/d), Y * (charge t / t) := by
      refine sum_le_sum fun t ht => ?_
      have pt : 0 < t := Nat.zero_lt_of_lt (mem_band.mp ht).1
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      have b := mul_le_mul_of_nonneg_right (env t ht) (charge_nonneg t)
      rw [Nat.cast_mul] at b
      exact le_trans (le_of_eq (by ring)) b
    _ = Y * (∑ t ∈ band (L/d), charge t / t) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic _).trans
      (mul_le_mul_of_nonneg_left (lg_le (Nat.div_le_self L d)) (by norm_num))) y

theorem est_term {t : ℕ} (p : 0 < d) (h : t ∈ d.divisors.erase 1) :
    (d:ℝ)*((μ (d/t):ℝ)/t.totient * charge t) ≤ 2*((d/t:ℕ):ℝ)*μ (d/t)*charge t := by
  by_cases z : charge t = 0
  · simp [z]
  obtain ⟨l,u⟩ := (mem_divs p).mp h
  have b : (d:ℝ) ≤ 2*((d/t:ℕ):ℝ)*t.totient := by
    exact_mod_cast (show d ≤ 2*(d/t)*t.totient from
      calc d = t*(d/t) := (Nat.mul_div_cancel' u).symm
           _ ≤ 2*t.totient*(d/t) := Nat.mul_le_mul_right _ (charge_tot l z)
           _ = _ := by ring)
  have pt := Nat.totient_pos.mpr (Nat.zero_lt_of_lt l)
  rw [← mul_assoc,← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (charge_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)) (le_of_eq (by ring))

theorem est_low (l : 1 < d)
    (env : ∀ e : ℕ, 1 < e → e ∣ d → e < d → (e:ℝ)*μ e ≤ Y)
    (top : (μ 1:ℝ) ≤ Y + U) :
    (d:ℝ)*below μ d ≤ 2*Y*lg d + 2*U*charge d := by
  have p : 0 < d := by omega
  unfold below
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ d.divisors.erase 1, (2*Y*charge t + if t=d then 2*U*charge d else 0) := by
      refine sum_le_sum fun t ht => le_trans (est_term p ht) ?_
      obtain ⟨a,u⟩ := (mem_divs p).mp ht
      by_cases eq : t = d
      · rw [eq,if_pos rfl,Nat.div_self p,Nat.cast_one,mul_one]
        exact le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left top (show (0:ℝ) ≤ 2 by norm_num))
          (charge_nonneg _)) (le_of_eq (by ring))
      · rw [if_neg eq,add_zero,mul_assoc 2]
        have h := env (d/t) (large_quot u p eq) (Nat.div_dvd_of_dvd u) (Nat.div_lt_self p a)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
          (charge_nonneg _)
    _ = _ := by
      have m := (mem_divs p).mpr ⟨l,dvd_refl d⟩
      rw [sum_add_distrib,← mul_sum,charge_sum p,sum_ite_eq',if_pos m]

end
end Shortest.Frequency
