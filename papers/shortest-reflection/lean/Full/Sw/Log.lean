import Sw.Scale
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

def lg (k : ℕ) := Real.log k / Real.log 2

variable {a b c d N n h g L : ℕ}

theorem log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem lg_pos (d : ℕ) : 0 ≤ lg d := div_nonneg (Real.log_natCast_nonneg _) log2pos.le
theorem lg_zero : lg 0 = 0 := by simp [lg]
theorem lg_one : lg 1 = 0 := by simp [lg]
theorem lg_two : lg 2 = 1 := by simp [lg,log2pos.ne']

theorem lg_mul (p : 0 < a) (q : 0 < b) : lg (a*b) = lg a + lg b := by
  rw [lg,lg,lg,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem lg_pow (a b : ℕ) : lg (a^b) = b * lg a := by
  rw [lg,lg,Nat.cast_pow,Real.log_pow,mul_div_assoc]

theorem lg_bin (n : ℕ) : lg (2^n) = n := by rw [lg_pow,lg_two,mul_one]

theorem lg_le (l : a ≤ b) : lg a ≤ lg b := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · rw [lg_zero]; exact lg_pos _
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by exact_mod_cast l)) log2pos.le

theorem lg_le_iff (p : 0 < a) (q : 0 < b) : lg a ≤ lg b ↔ a ≤ b := by
  rw [lg,lg,div_le_div_iff_of_pos_right log2pos,Real.log_le_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem lg_prod {s : Finset ℕ} {f : ℕ → ℕ} (p : ∀ i ∈ s, 0 < f i) :
    lg (∏ i ∈ s, f i) = ∑ i ∈ s, lg (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,lg_one]
  | @insert i s hi ih =>
    have u : ∀ j ∈ s, 0 < f j := fun j hj => p j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,lg_mul (p _ (mem_insert_self ..)) (prod_pos u),ih u]

theorem pay (le : n ≤ 3*max 1 b*d*h)
    (bound : (h:ℝ)^b ≤ d*((c:ℝ)*(2^b*(2^g)⁻¹))) :
    n^b * 2^g ≤ d*c*(6*max 1 b*d)^b := by
  have cmp : h^b*2^g ≤ d*c*2^b := by
    have h' : (h:ℝ)^b * 2^g ≤ (d:ℝ)*c*2^b := by
      rw [← le_div_iff₀ (by positivity : 0 < (2:ℝ)^g),div_eq_mul_inv]
      simpa only [mul_assoc] using bound
    exact_mod_cast h'
  calc
    _ ≤ (3*max 1 b*d*h)^b*2^g := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
    _ = (3*max 1 b*d)^b*(h^b*2^g) := by rw [mul_pow,mul_assoc]
    _ ≤ (3*max 1 b*d)^b*(d*c*2^b) := Nat.mul_le_mul_left _ cmp
    _ = _ := by rw [show 6*max 1 b*d = 3*max 1 b*d*2 by ring,mul_pow (3*max 1 b*d)]; ring

theorem measure (pd : 0 < d) (pn : 0 < n) (pc : 0 < c)
    (le : n ≤ 3*max 1 b*d*h) (bound : (h:ℝ)^b ≤ d*((c:ℝ)*(2^b*(2^g)⁻¹))) :
    (g:ℝ) + b*(lg n - lg (6*max 1 b*d)) - lg d ≤ lg c := by
  have t := lg_le (pay le bound)
  rw [lg_mul (by positivity) (by positivity),lg_pow,lg_bin,lg_mul (by positivity) (by positivity),
    lg_mul pd pc,lg_pow] at t
  linarith

end
end Shortest.Frequency
