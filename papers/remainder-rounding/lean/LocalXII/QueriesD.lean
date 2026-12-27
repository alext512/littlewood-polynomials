import LocalXII.RollD
import LocalXII.AdviceSize

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

open SignReserve
variable {B : Type} [CommRing B]
def loaded (ev : ℝ[X] →+* B) (s b e : ℕ) (f : ℕ → ℝ)
    (a R : ℕ) (c : ℝ) :=
  ev (C (c/R)) * (roll ev s f e a).power *
    (roll ev s f e (min R (b-a))).cells (a%s)

theorem load_exact (ev : ℝ[X] →+* B) (s b e : ℕ) (f : ℕ → ℝ)
    (a R : ℕ) (c : ℝ) (start : a < 2^e) (len : R < 2^e) :
    loaded ev s b e f a R c = ev (part s b f a R c) := by
  rw [loaded,(roll_value ev s f start).1,
    (roll_value ev s f (lt_of_le_of_lt (min_le_left R (b-a)) len)).2,
    part,_root_.map_mul,_root_.map_mul]

def evaluate (ev : ℝ[X] →+* B) (s D n j b : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) :=
  ∑ i ∈ range (j+1), ∑ t ∈ range (D^3+1),
    loaded ev s b (Spec.digits n) (amplitude s j (stride n j) Q)
      (stride n j*i+t) (n/2) (weight s D j g i t)

theorem compressed (ev : ℝ[X] →+* B) (hs : s ∈ Icc 1 D)
    (count : ∑ t ∈ Icc 1 D, g t ≤ D) (long : 100*D^7 ≤ n) (small : j ≤ D)
    (b : ℕ) (Q : ℝ[X]) :
    evaluate ev s D n j b g Q = ev (pack b (smooth s D n j g Q).coeff) := by
  have fit := fits_wave ((mem_Icc.mp hs).1.trans (mem_Icc.mp hs).2) long small
  have bound : 2*n < 2^Spec.digits n := Nat.lt_pow_succ_log_self (by decide) _
  rw [read_exact hs count,evaluate,read,_root_.map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [_root_.map_sum]
  refine sum_congr rfl fun t ht => load_exact _ _ _ _ _ _ _ _ ?_ (by omega)
  have ih : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have th : t ≤ D^3 := Nat.le_of_lt_succ (mem_range.mp ht)
  rw [mul_comm (stride n j)]
  have := Nat.mul_le_mul_right (stride n j) ih
  omega

/-- Scalar ring operations for the two phase tables per interval. Budget
includes all phases, the shared square and the odd final site. -/
def phaseBudget (s D n j : ℕ) :=
  (j+1)*(D^3+1)*(2*(Spec.digits n)*(4*s+2)+3)

theorem phase_bound (hs : s ≤ D) (hj : j ≤ D) (n : ℕ) :
    phaseBudget s D n j ≤ (D+1)*(D^3+1)*(2*(Spec.digits n)*(4*D+2)+3) := by
  unfold phaseBudget
  gcongr

end Compression

end
end LocalXII
