import Sw.Dispersion

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

def surplus (n : ℕ) (u : Seq ℝ) (bad : Finset ℕ) :=
  ∑ i ∈ range n \ bad, u i^2

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {k q L n : ℕ} {bad : Finset ℕ}
  {B H : ℝ}

theorem absorb (h : Cut k q L A) (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (width : 4*L ≤ n) (sub : bad ⊆ range n)
    (low : 32*L^3*bad.card ≤ n) :
    energy n u ≤ 2*surplus n u bad := by
  have mass : (0:ℝ) ≤ energy n u := by unfold energy; positivity
  have price : (32:ℝ)*L^3*bad.card ≤ n := by exact_mod_cast low
  have pl : 0 < L := Nat.zero_lt_of_lt h.width
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cut : (n:ℝ)*∑ i ∈ bad, u i^2 ≤ bad.card*(16*(L:ℝ)^3*energy n u) := by
    rw [mul_sum]
    exact (sum_le_sum (s:=bad) (fun i hi =>
      dispersion h p f near (mem_range.mp (sub hi)) width)).trans (by rw [sum_const,nsmul_eq_mul])
  have total : surplus n u bad + (∑ i ∈ bad, u i^2) = energy n u :=
    sum_sdiff sub
  apply le_of_mul_le_mul_left _ pn
  linarith only [cut,mul_le_mul_of_nonneg_right price mass,
    congrArg (fun y : ℝ => (n:ℝ)*y) total]

theorem off_small (h : Cut k q L A) (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (width : 4*L ≤ n) (sub : bad ⊆ range n)
    (low : 32*L^3*bad.card ≤ n) (allowed : surplus n u bad ≤ B)
    (pos : 0 ≤ H) (slack : 32*(L:ℝ)^3*B ≤ n*H^2) :
    ∀ x < n, |u x| ≤ H := by
  intro x hx
  have xh := dispersion h p f near hx width
  have E := absorb h p f near width sub low
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_sq_le_sq _ pos
  rw [sq_abs]
  exact le_of_mul_le_mul_left
    (xh.trans ((mul_le_mul_of_nonneg_left (E.trans (mul_le_mul_of_nonneg_left allowed
      (by norm_num : (0:ℝ) ≤ 2))) (by positivity)).trans (by
        rw [show 16*(L:ℝ)^3*(2*B)=32*L^3*B by ring]; exact slack))) pn

end
end Shortest.Frequency
