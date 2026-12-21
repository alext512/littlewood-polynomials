import Sw.OffSites

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Biased
variable {s : Frame} {n m k G r d L : ℕ} {u w : Bias m}
  {x y g : Fin m → ℤ} {V : Table m d} {a : Mode d L}

def reading (V : Table m d) (x : Fin m → ℤ) (i : Fin d) : ℤ := ∑ j, x j * V j i
def raised (V : Table m d) (x : Fin m → ℤ) : Table (m+1) d :=
  Fin.cons (fun i => -reading V x i) V
def headed {α : Type} [One α] (u : Fin m → α) : Fin (m+1) → α := Fin.cons 1 u

@[simp] theorem raised_zero (V : Table m d) (x : Fin m → ℤ) (i : Fin d) :
    raised V x 0 i = -reading V x i := rfl
@[simp] theorem raised_succ (V : Table m d) (x : Fin m → ℤ) (j : Fin m) (i : Fin d) :
    raised V x j.succ i = V j i := by simp [raised]
@[simp] theorem headed_zero {α : Type} [One α] (u : Fin m → α) :
    headed u 0 = 1 := rfl
@[simp] theorem headed_succ {α : Type} [One α] (u : Fin m → α) (j : Fin m) :
    headed u j.succ = u j := by simp [headed]

def Agrees (V : Table m d) (w : Bias m) (x : Fin m → ℤ) : Prop :=
  ∀ i, ∑ j, w j * (V j i:ℝ) = (reading V x i:ℝ)

theorem Agrees.bound (g : Agrees V w x) (h : Biased.bounded w)
    (i : Fin d) : |reading V x i| ≤ ∑ j, |V j i| := by
  have b : |(reading V x i:ℝ)| ≤ ∑ j, |(V j i:ℝ)| := by
    rw [←g i]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h _)
  exact_mod_cast b

theorem Agrees.budget (g : Agrees V w x) (h : Biased.bounded w)
    (le : ∀ i, 2*∑ j, |V j i| < (L:ℤ)) : Biased.budget (raised V x) L := by
  intro i
  rw [Fin.sum_univ_succ,raised_zero,abs_neg]
  simp only [raised_succ]
  exact lt_of_le_of_lt (by rw [two_mul]; exact add_le_add (g.bound h _) le_rfl) (le i)

theorem headed_bounded (h : Biased.bounded w) : Biased.bounded (headed w) := by
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa only [headed_succ] using h j

theorem reading_zero (V : Table m d) (x : Fin m → ℤ) (i : Fin d) :
    reading (raised V x) (headed x) i = 0 := by
  rw [reading,Fin.sum_univ_succ]
  simp only [headed_zero,raised_zero,one_mul,headed_succ,raised_succ]
  exact neg_add_cancel _

theorem phase_zero (h : ∀ i, reading V x i = 0) (a : Mode d L) :
    ∑ j, (x j:ℝ) * phaseRow V a j = 0 := by
  have z (i : Fin d) : ∑ j, (x j:ℝ)*(V j i:ℝ) = 0 := by
    exact_mod_cast h i
  simp_rw [phaseRow, mul_left_comm (↑(x _)) (2 / (L:ℝ)),←mul_sum]
  apply mul_eq_zero_of_right
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = ((a i).val:ℝ) * ∑ j, (x j:ℝ)*(V j i:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [z i,mul_zero]

end
end Shortest.Frequency
