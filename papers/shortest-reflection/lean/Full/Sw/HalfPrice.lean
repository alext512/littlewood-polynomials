import Sw.HalfRows

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

theorem variance_bound (sg : σ=1 ∨ σ= -1) (x y u : ℝ) :
    Biased.variance x*u^2 + Biased.variance y*((σ:ℝ)*u)^2 ≤
      2*(Biased.variance ((x+(σ:ℝ)*y)/2)*u^2) := by
  unfold Biased.variance
  rcases sg with rfl|rfl <;> push_cast
  · linarith only [sq_nonneg ((x-y)*u)]
  · linarith only [sq_nonneg ((x+y)*u)]

theorem avg_energy (sg : σ=1 ∨ σ= -1) (w : Biased.Bias (m+m)) (u : Biased.Bias m) :
    Biased.energy w (doubled (σ:ℝ) u) ≤ 2*Biased.energy (avg σ w) u := by
  rw [Biased.energy,Biased.energy,pair_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [doubled_left,doubled_right,avg]
  exact variance_bound sg _ _ _

theorem doubled_near (sg : σ=1 ∨ σ= -1) (h : ∀ i, |u i| ≤ 1/2) :
    ∀ j, |doubled (σ:ℝ) u j| ≤ 1/2 := by
  apply halves
  · intro i
    rw [doubled_left]
    exact h i
  · intro i
    rw [doubled_right,abs_mul,show |(σ:ℝ)|=1 by rcases sg with rfl|rfl <;> norm_num,one_mul]
    exact h i

theorem doubled_frac (sg : σ=1 ∨ σ= -1) (V : Biased.Table (m+m) d)
    (a : Biased.Mode d L) :
    ∀ j, doubled (σ:ℝ) (frac (halfV σ V) a) j = Biased.phaseRow (totalV σ V) a j +
      ((doubled σ (rowRound (halfV σ V) L a) j:ℤ):ℝ) := by
  rw [totalV_wave sg]
  apply halves
  · intro i
    rw [doubled_left,doubled_left,doubled_left]
    rfl
  · intro i
    rw [doubled_right,doubled_right,doubled_right,Int.cast_mul]
    exact mul_add _ _ _

end
end Shortest.Frequency
