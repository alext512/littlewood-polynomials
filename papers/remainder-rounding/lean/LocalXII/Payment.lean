import LocalXII.Shield
import LocalXII.Prices

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {m : ℕ → ℕ} {D n s c j : ℕ} {U V : ℝ}

theorem absorb (hs : s ∈ Icc 1 D) (size : m s ≤ D)
    (u : 0 ≤ U) (v : 0 < V) (budget : 6*D^2*V ≤ n)
    (bound : cross m D s ≤ U * V^(m s)) : priceAt m n D s ≤ D*U := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hs
  have hd : 1 ≤ D := pos.trans le
  have hi : (0:ℝ) < n := lt_of_lt_of_le (by positivity) budget
  have maxle : max (1:ℝ) (m s) ≤ D := by exact_mod_cast max_le hd size
  have cap : (s:ℝ) * (6*max (1:ℝ) (m s) / (n:ℝ)) * V ≤ 1 := by
    rw [mul_div_assoc',div_mul_eq_mul_div,div_le_one hi]
    refine le_trans ?_ budget
    calc
      _ ≤ (D:ℝ)*(6*D)*V := by gcongr
      _ = _ := by ring
  change (s:ℝ)^(m s+1) * _ * cross m D s ≤ _
  rw [pow_succ]
  calc
    _ ≤ (s:ℝ)^m s * s * (6 * max (1:ℝ) (m s) / n) ^ m s * (U * V^m s) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (s:ℝ)*U * ((s:ℝ)*(6*max (1:ℝ) (m s) / (n:ℝ))*V)^m s := by
        rw [mul_pow,mul_pow]
        ring
    _ ≤ D*U * 1 := by
      have hh := pow_le_one₀ (by positivity) cap (n:=m s)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast le) u) hh
        (by positivity) (by positivity)
    _ = _ := mul_one _

theorem pay_zero (hs : s ∈ Icc 1 D) (empty : m s = 0)
    (bound : cross m D s ≤ U) (n : ℕ) : priceAt m n D s ≤ D*U := by
  change (s:ℝ)^(m s+1) * (_:ℝ)^m s * cross m D s ≤ _
  rw [empty,zero_add,pow_one,pow_zero,mul_one]
  exact mul_le_mul (by exact_mod_cast (mem_Icc.mp hs).2) bound (F167.cross_pos _ _ _).le
    (by positivity)

theorem cross_flat (hs : s ∈ Icc 1 D) (budget : ∀ t ∈ Icc 1 D, m t * t.totient ≤ c*s.totient) :
    cross m D s ≤ (D:ℝ)^(5*c+1) := by
  have cost := cross_growth (b:=m) (m:=fun _ => 0) (c:=c) hs
    (fun t ht => by simpa using budget t ht)
  simpa [cross,F167.factor] using cost

end Spec

end
end LocalXII
