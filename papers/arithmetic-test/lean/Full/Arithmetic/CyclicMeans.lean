import Arithmetic.PlanBounds
import Arithmetic.MotionLower

/-! Uniform means on the complete residue space and on its divisors. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

variable {J L M : ℕ}

section
variable {K : Type} [Field K] {u v : ℕ → K}

theorem mean_congr (h : ∀ i < J, u i = v i) : mean J u = mean J v := by
  rw [mean,mean,sum_congr rfl (fun i hi => h i (mem_range.mp hi))]

theorem mean_const [CharZero K] (hJ : 0 < J) (c : K) : mean J (fun _ => c) = c := by
  have hn : (J:K) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [mean,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ hn]

theorem mean_comm (J L : ℕ) (f : ℕ → ℕ → K) :
    mean J (fun j => mean L (f j)) = mean L (fun i => mean J fun j => f j i) := by
  simp only [mean,← sum_div]
  rw [sum_comm,div_right_comm]

theorem mean_add (J : ℕ) (u v : ℕ → K) :
    mean J (fun i => u i + v i) = mean J u + mean J v := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_sub (J : ℕ) (u v : ℕ → K) :
    mean J (fun i => u i - v i) = mean J u - mean J v := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_mul (J : ℕ) (u : ℕ → K) (c : K) :
    mean J (fun i => u i * c) = mean J u * c := by
  rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

theorem mul_mean (J : ℕ) (c : K) (u : ℕ → K) :
    mean J (fun i => c * u i) = c * mean J u := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_shift (h : Function.Periodic u J) (d : ℕ) :
    mean J (fun j => u (j+d)) = mean J u := by
  rw [mean,mean,period_sum h]

theorem mean_reduce [CharZero K] (h : Function.Periodic u L) (hl : L ∣ J) (hj : 0 < J) :
    mean J u = mean L u := by
  obtain ⟨d,rfl⟩ := hl
  have hd : (d:K) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_left hj).ne'
  rw [mean,mean,mul_comm L,← grid_flat,gridSum]
  have hh (i : ℕ) : ∑ j ∈ range L, u (i*L+j) = ∑ j ∈ range L, u j :=
    sum_congr rfl fun j _ => by rw [add_comm]; exact h.nat_mul i j
  simp only [hh,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,mul_div_mul_left _ _ hd]

end

variable {u v : ℕ → ℝ}

theorem mean_le (h : ∀ i < J, u i ≤ v i) : mean J u ≤ mean J v :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i hi => h i (mem_range.mp hi))) (Nat.cast_nonneg _)

theorem mean_nonneg (h : ∀ i < J, 0 ≤ u i) : 0 ≤ mean J u :=
  div_nonneg (sum_nonneg fun i hi => h i (mem_range.mp hi)) (Nat.cast_nonneg _)

theorem mean_abs (J : ℕ) (u : ℕ → ℝ) : |mean J u| ≤ mean J fun i => |u i| := by
  rw [mean,mean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) J)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_single (hp : 0 < J) (hu : ∀ i < J, 0 ≤ u i) {j : ℕ} (hj : j < J) :
    u j ≤ J * mean J u := by
  rw [mean,mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0)]
  exact single_le_sum (fun i hi => hu _ (mem_range.mp hi)) (mem_range.mpr hj)

end
end Arithmetic.ContinuousTime
