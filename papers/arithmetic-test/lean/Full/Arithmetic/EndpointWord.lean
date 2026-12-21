import Arithmetic.DualValue

/-! Equality in the dual bound. Every even length is covered, in
particular n congruent to four modulo eight. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

def edgeFactor (n : ℕ) : ℝ := ((n:ℝ)-2)/(2*((n:ℝ)-1))
def edgeWord (n j : ℕ) : ℝ :=
  (-1:ℝ)^j * (if j = 0 ∨ j = n-1 then edgeFactor n else 1)

variable {n j : ℕ}

theorem edge_bounds (hn : 2 ≤ n) : 0 ≤ edgeFactor n ∧ edgeFactor n ≤ 1 := by
  have he : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh := denom hn
  exact ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

theorem edge_bounded (hn : 2 ≤ n) (j : ℕ) : |edgeWord n j| ≤ 1 := by
  rw [edgeWord,abs_mul,abs_neg_one_pow,one_mul]
  split
  · rw [abs_of_nonneg (edge_bounds hn).1]; exact (edge_bounds hn).2
  · simp

theorem flip_y (he : Even n) (hj : j < n) :
    (-1:ℝ)^(n-1-j) = -(-1:ℝ)^j := by
  have hh := (Nat.Even.sub_odd (by omega : 1 ≤ n) he odd_one).neg_one_pow (α := ℝ)
  apply mul_right_cancel₀ (pow_ne_zero j (by norm_num : (-1:ℝ) ≠ 0))
  rw [← pow_add,Nat.sub_add_cancel (by omega),hh,neg_mul,← pow_add,
    (show Even (j+j) from ⟨j,rfl⟩).neg_one_pow]

theorem flip_x (hj : j < n) : abscissa n (n-1-j) = -abscissa n j := by
  rw [abscissa,abscissa,Nat.cast_sub (by omega : j ≤ n-1),Nat.cast_pred (by omega)]
  ring

theorem edge_mirror (he : Even n) (hj : j < n) : edgeWord n (n-1-j) = -edgeWord n j := by
  have h : (n-1-j = 0 ∨ n-1-j = n-1) ↔ (j = 0 ∨ j = n-1) := by omega
  rw [edgeWord,flip_y he hj,if_congr h rfl rfl,neg_mul,edgeWord]

theorem edge_even (he : Even n) {k : ℕ} (hk : Even k) :
    ∑ j ∈ range n, edgeWord n j * abscissa n j ^ k = 0 := by
  let f := fun j => edgeWord n j * abscissa n j ^ k
  have hh : ∑ j ∈ range n, f j = ∑ j ∈ range n, -f j := by
    rw [← sum_range_reflect f n]
    apply sum_congr rfl
    intro j hj
    unfold f
    rw [edge_mirror he (mem_range.mp hj),flip_x (mem_range.mp hj),hk.neg_pow,neg_mul]
  rw [sum_neg_distrib] at hh
  change ∑ j ∈ range n, f j = 0
  linarith

theorem edge_sum (hn : 2 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ range n, edgeWord n j * f j =
      (∑ j ∈ range n, (-1:ℝ)^j * f j) +
        (edgeFactor n-1)*(f 0+(-1:ℝ)^(n-1)*f (n-1)) := by
  have he (j : ℕ) : edgeWord n j * f j =
      (-1:ℝ)^j * f j + (edgeFactor n-1)*
        ((if j = 0 then f 0 else 0) + (if j = n-1 then (-1:ℝ)^(n-1)*f (n-1) else 0)) := by
    by_cases h : j = 0
    · simp [edgeWord,h,show 0 ≠ n-1 by omega]
      ring
    by_cases h' : j = n-1
    · subst j
      simp [edgeWord,h]
      ring
    · simp [edgeWord,h,h']
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  simp [show 0 < n by omega,show n-1 < n by omega]

theorem edge_linear (hn : 2 ≤ n) (he : Even n) :
    ∑ j ∈ range n, edgeWord n j * abscissa n j = 0 := by
  rw [edge_sum hn,even_linear he,
    (Nat.Even.sub_odd (by omega : 1 ≤ n) he odd_one).neg_one_pow,abscissa,abscissa,
    Nat.cast_zero,Nat.cast_pred (by omega),edgeFactor]
  have := denom hn
  field_simp
  ring

theorem edge_low (hn : 2 ≤ n) (he : Even n) : low n (edgeWord n) := by
  rw [centered_iff]
  exact ⟨by simpa using edge_even he (Even.zero (α := ℕ)),edge_linear hn he,edge_even he even_two⟩

theorem edge_alt (hn : 2 ≤ n) : alt n (edgeWord n) = best n := by
  have hh (j : ℕ) : (-1:ℝ)^j*(-1:ℝ)^j = 1 := by
    rw [← pow_add,(show Even (j+j) from ⟨j,rfl⟩).neg_one_pow]
  rw [alt,edge_sum hn]
  simp only [hh,pow_zero,sum_const,card_range,nsmul_one,edgeFactor,best]
  have := denom hn
  field_simp
  ring

end
end Arithmetic.Examples
