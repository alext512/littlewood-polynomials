import LocalXII.SpreadKernel

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

open SignReserve

def timed (s : ℕ) (f : ℕ → ℝ) (r m : ℕ) :=
  pack m (fun u => f ((r+u)%s))

def askRow (s b : ℕ) (f : ℕ → ℝ) (Q : ℝ[X]) :=
  pack b (fun t => f (t%s) * Q.coeff t)

def part (s b : ℕ) (f : ℕ → ℝ) (a R : ℕ) (c : ℝ) :=
  C (c/R) * X^a * timed s f (a%s) (min R (b-a))

theorem site {K : Type} [CommRing K] (m : ℕ) (f : ℕ → K) (i : ℕ) :
    (pack m f).coeff i = if i < m then f i else 0 := by
  split
  next h => exact pack_coeff _ h
  next h =>
    rcases Nat.eq_zero_or_pos m with rfl|p
    · simp [pack]
    exact coeff_eq_zero_of_natDegree_lt ((pack_width p f).trans_le (le_of_not_gt h))

theorem mod_add (s a t : ℕ) : (a%s+t)%s = (a+t)%s := by
  rw [Nat.add_mod (a%s),Nat.mod_mod,← Nat.add_mod]

theorem part_exact (s b : ℕ) (f : ℕ → ℝ) (a R : ℕ) (c : ℝ) :
    askRow s b f (interval a R c) = part s b f a R c := by
  ext i
  rw [askRow,site,interval_coeff,part,timed,mul_assoc,coeff_C_mul,
    mul_comm (X^a),coeff_mul_X_pow',site,mod_add]
  by_cases le : a ≤ i
  · rw [Nat.add_sub_of_le le]
    split_ifs <;> first | omega | ring
  · simp [le]

theorem ask_sum (s b : ℕ) (f : ℕ → ℝ) (A : Finset ℕ) (R : ℕ → ℝ[X]) :
    askRow s b f (∑ i ∈ A, R i) = ∑ i ∈ A, askRow s b f (R i) := by
  ext j
  simp only [askRow,site,finset_sum_coeff]
  split <;> simp [*,mul_sum]

def read (s D n j b : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) :=
  ∑ i ∈ range (j+1), ∑ t ∈ range (D^3+1),
    part s b (amplitude s j (stride n j) Q) (stride n j*i+t) (n/2) (weight s D j g i t)

theorem read_exact (hs : s ∈ Icc 1 D) (count : ∑ t ∈ Icc 1 D, g t ≤ D)
    (n j b : ℕ) (Q : ℝ[X]) :
    pack b (smooth s D n j g Q).coeff = read s D n j b g Q := by
  have e : (smooth s D n j g Q).coeff = fun i =>
      amplitude s j (stride n j) Q (i%s) * (kernel s D j (stride n j) (n/2) g).coeff i :=
    funext (exact_rows (mem_Icc.mp hs).1 _ _ _ _ _)
  rw [e]
  change askRow s b _ (kernel _ _ _ _ _ _) = _
  rw [expand_kernel (mem_Icc.mp hs).2 count,ask_sum,read]
  exact sum_congr rfl fun _ _ => by
    rw [ask_sum]
    exact sum_congr rfl fun _ _ => part_exact _ _ _ _ _ _

end Compression

end
end LocalXII
