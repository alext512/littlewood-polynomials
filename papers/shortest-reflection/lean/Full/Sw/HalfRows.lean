import Sw.Backwards
import Sw.Average

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

def totalV (σ : ℤ) (V : Biased.Table n d) : Biased.Table n d :=
  fun i j => V i j + σ*V i.rev j

def halfV (σ : ℤ) (V : Biased.Table (m+m) d) : Biased.Table m d :=
  fun i => totalV σ V (leftOf i)

theorem mirror_columns {V : Biased.Table n d} (h : Columns k q V)
    (b : Columns k q (backwards V)) (σ : ℤ) :
    Columns k q (totalV σ V) := by
  intro j
  simp only [totalV,Int.cast_add,Int.cast_mul]
  exact (h j).add ((b j).scale _)

theorem totalV_fn (sg : σ=1 ∨ σ= -1) (V : Biased.Table (m+m) d) (j : Fin d) :
    (fun i => (totalV σ V i j:ℝ)) =
      doubled (σ:ℝ) (fun i => (halfV σ V i j:ℝ)) := by
  funext i
  revert i
  apply halves
  · intro i
    rw [doubled_left]
    rfl
  · intro i
    rw [doubled_right]
    simp only [rightOf,totalV,halfV,Fin.rev_rev]
    rcases sg with rfl|rfl <;> push_cast <;> ring

theorem totalV_wave (sg : σ=1 ∨ σ= -1) (V : Biased.Table (m+m) d) (a : Biased.Mode d L) :
    Biased.phaseRow (totalV σ V) a =
      doubled (σ:ℝ) (Biased.phaseRow (halfV σ V) a) := by
  funext i
  revert i
  apply halves
  · intro i
    rw [doubled_left]
    rfl
  · intro i
    rw [doubled_right]
    simp only [Biased.phaseRow]
    rw [mul_left_comm (σ:ℝ),mul_sum _ _ (σ:ℝ)]
    congr 1
    apply sum_congr rfl
    intro j _
    have h := congrFun (totalV_fn sg V j) (rightOf i)
    rw [doubled_right] at h
    rw [h,mul_left_comm]

theorem half_cost (sg : σ=1 ∨ σ= -1) (V : Biased.Table (m+m) d) (j : Fin d) :
    (∑ i, |halfV σ V i j|) ≤ ∑ i, |V i j| := by
  rw [pair_sum]
  apply sum_le_sum
  intro i _
  apply (abs_add_le ..).trans
  rw [abs_mul,show |σ|=1 by rcases sg with rfl|rfl <;> norm_num,one_mul]
  exact le_rfl

end
end Shortest.Frequency
