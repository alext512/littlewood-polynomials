import Sw.Triangle

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

variable {d m : ℕ}

theorem remainders (d m : ℕ) :
    X^d-1 ∣ row d m - C (m:ℤ) ∧
    X^d-1 ∣ stairs d m - C (tri m) ∧
    X^d-1 ∣ pack d m - C (vol m) := by
  induction m with
  | zero => simp [pack,tri,stairs,row,vol]
  | succ m ih =>
    have a : X^d-1 ∣ row d (m+1) - C (↑(m+1:ℕ):ℤ) := by
      rw [row,Nat.cast_succ,map_add,map_one]
      convert dvd_add (dvd_mul_right ((X:ℤ[X])^d-1) (row d m)) ih.1 using 1
      ring
    have b : X^d-1 ∣ stairs d (m+1) - C (tri (m+1)) := by
      rw [stairs,tri,map_add]
      convert dvd_add ih.2.1 a using 1
      ring
    refine ⟨a,b,?_⟩
    rw [pack,vol,map_add]
    convert dvd_add ih.2.2 b using 1
    ring

theorem pack_degree (d m : ℕ) : (pack d m).natDegree ≤ m*d := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_step,Nat.succ_mul]
    refine (natDegree_add_le ..).trans (max_le (by rw [natDegree_C]; omega) ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

def blot (d m : ℕ) := C (vol m) - pack d m

theorem divides (d m : ℕ) : X^d-1 ∣ blot d m :=
  dvd_sub_comm.mp (remainders d m).2.2

theorem blot_degree (d m : ℕ) : (blot d m).natDegree ≤ m*d :=
  (natDegree_sub_le ..).trans (max_le (by rw [natDegree_C]; omega) (pack_degree d m))

theorem blot_coeff (p : 0 < d) (m : ℕ) :
    (blot d m).coeff 0 = vol m - tri m := by
  rw [blot,coeff_sub,coeff_C_zero]
  cases m with
  | zero => simp [tri,pack]
  | succ m =>
    rw [pack_step, coeff_add,coeff_C_zero,coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem blot_bound (d m : ℕ) (F : ℤ[X]) :
    dot (blot d m*F) (blot d m*F) ≤ vol m ^ 2 * dot F F := by
  rw [blot,sub_mul,sub_eq_add_neg,weighted,map_neg]
  have z (P : ℤ[X]) : dot (-P) (-P) = dot P P := by
    rw [map_neg,commute _ P,map_neg,neg_neg]
  rw [z]
  linarith [contraction F d m]

/-- A common integer denominator and a loss measured against support cost. -/
structure Filter (m D : ℕ) (F : ℤ[X]) where
  top : ℤ
  kernel : ℤ[X]
  cost : kernel.natDegree ≤ m*D
  clears : F ∣ kernel
  positive : 0 < top
  base : 0 ≤ kernel.coeff 0
  cheap : kernel.coeff 0 ≤ top
  gap : (m:ℤ)*(top-kernel.coeff 0) ≤ 3*D*top
  contracts : ∀ P : ℤ[X], dot (kernel*P) (kernel*P) ≤ top^2 * dot P P

def simple (p : 0 < d) (l : 0 < m) : Filter m d (X^d-1) where
  top := vol m
  kernel := blot d m
  cost := blot_degree _ _
  clears := divides _ _
  positive := by
    obtain ⟨a,b⟩ := volume m
    have h : (0:ℤ) < m := by exact_mod_cast l
    have t : 0 < tri m := by nlinarith
    nlinarith
  base := by
    rw [blot_coeff p]
    have h : (1:ℤ) ≤ m := by exact_mod_cast l
    nlinarith [(volume m).2, tri_pos m]
  cheap := by rw [blot_coeff p]; linarith [tri_pos m]
  gap := by
    rw [blot_coeff p]
    have h : (1:ℤ) ≤ d := by exact_mod_cast p
    nlinarith [(volume m).2,tri_pos m,vol_pos m]
  contracts := blot_bound _ _

end Smooth

end
end Shortest.Frequency
