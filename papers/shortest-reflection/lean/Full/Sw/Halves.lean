import Sw.Joint
import Mathlib.Data.Fin.Rev

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

def leftOf (i : Fin m) : Fin (m+m) := Fin.castAdd m i
def rightOf (i : Fin m) : Fin (m+m) := (leftOf i).rev

@[simp] theorem left_val (i : Fin m) : (leftOf i).val = i.val := rfl
@[simp] theorem right_val (i : Fin m) : (rightOf i).val = m+m-1-i.val := by
  simp [rightOf,Fin.rev]
  omega

theorem halves {P : Fin (m+m) → Prop} (l : ∀ i, P (leftOf i))
    (h : ∀ i, P (rightOf i)) : ∀ j, P j := by
  intro j
  by_cases a : j.val < m
  · exact l ⟨j.val,a⟩
  let i : Fin m := ⟨m+m-1-j.val,by omega⟩
  have e : rightOf i = j := by
    ext; rw [right_val]; dsimp only [i]; omega
  exact e ▸ h i

theorem pair_sum {R : Type} [AddCommMonoid R] (f : Fin (m+m) → R) :
    ∑ i, f i = ∑ i : Fin m, (f (leftOf i)+f (rightOf i)) := by
  rw [Fin.sum_univ_add,sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin m)) _ _ ?_
  intro i
  congr 1
  ext
  rw [right_val]
  change m+i.val=m+m-1-(i.rev).val
  simp only [Fin.rev]
  omega

def doubled {R : Type} [Mul R] (c : R) (u : Fin m → R) (i : Fin (m+m)) : R :=
  if h : i.val < m then u ⟨i.val,h⟩ else c*u ⟨m+m-1-i.val,by omega⟩

@[simp] theorem doubled_left {R : Type} [Mul R] (c : R) (u : Fin m → R) (i : Fin m) :
    doubled c u (leftOf i) = u i := by
  simp [doubled,i.isLt]

@[simp] theorem doubled_right {R : Type} [Mul R] (c : R) (u : Fin m → R) (i : Fin m) :
    doubled c u (rightOf i) = c*u i := by
  unfold doubled
  rw [dif_neg (show ¬(rightOf i).val < m by rw [right_val]; omega)]
  congr 2
  ext
  simp only [right_val]
  omega

end
end Shortest.Frequency
