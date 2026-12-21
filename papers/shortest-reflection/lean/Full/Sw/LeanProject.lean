import Sw.LeanRealFlip

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

def project (n r : ℕ) (w : Seq ℝ) (i : ℕ) : ℝ :=
  (w i + (-1:ℝ)^r*w (turn n i))/2

theorem flip_read (eq : C (2:ℤ)*F = A + flipAt (n-1) r A) (hi : i < n) :
    2*F.coeff i = A.coeff i + (-1)^r*A.coeff (turn n i) := by
  have t := congrArg (fun Q : ℤ[X] => Q.coeff i) eq
  dsimp only at t
  rwa [coeff_C_mul,coeff_add,flipAt,coeff_C_mul,coeff_reflect,
    revAt_le (show i ≤ n-1 by omega)] at t

theorem project_aligned (a : Aligned s k n w A)
    (eq : C (2:ℤ)*F = A + flipAt (n-1) r A) :
    Aligned s k n (project n r w) F := by
  intro U h
  trans (1/2:ℝ)*(∑ i ∈ range n, (w i-(A.coeff i:ℝ))*U i) +
      ((-1:ℝ)^r/2)*(∑ i ∈ range n, (w (turn n i)-(A.coeff (turn n i):ℝ))*U i)
  · rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : 2*(F.coeff i:ℝ) = A.coeff i + (-1:ℝ)^r*A.coeff (turn n i) := by
      exact_mod_cast flip_read eq (mem_range.mp hi)
    have eq' : (F.coeff i:ℝ) = ((A.coeff i:ℝ)+(-1:ℝ)^r*A.coeff (turn n i))/2 := by linarith
    rw [project,eq']
    ring
  rw [a U h,flip_zero a h,mul_zero,mul_zero,add_zero]

theorem project_signed (w : Seq ℝ) (r : ℕ) (hi : i < n) :
    project n r w (turn n i) = (-1:ℝ)^r*project n r w i := by
  rw [project,project,turn_turn hi]
  have sg : (-1:ℝ)^r = 1 ∨ (-1:ℝ)^r = -1 := by exact_mod_cast sign_cases r
  rcases sg with e|e <;> rw [e] <;> ring

theorem project_fixed (h : w (turn n i) = (-1:ℝ)^r*w i) :
    project n r w i = w i := by
  rw [project,h]
  have sg : (-1:ℝ)^r = 1 ∨ (-1:ℝ)^r = -1 := by exact_mod_cast sign_cases r
  rcases sg with e|e <;> rw [e] <;> ring

theorem project_peak {L : ℝ} (p : |w i| ≤ L) (q : |w (turn n i)| ≤ L) (r : ℕ) :
    |project n r w i| ≤ L := by
  rw [project,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith

end Refinement

end
end Shortest.Frequency
