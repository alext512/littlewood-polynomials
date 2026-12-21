import Sw.FoldTarget
import Sw.Compressed

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

theorem reading_half (V : Biased.Table (m+m) d) (σ : ℤ)
    (x : Fin m → ℤ) (i : Fin d) :
    reading V (doubled σ x) i = reading (halfV σ V) x i := by
  rw [reading,pair_sum,reading]
  apply sum_congr rfl
  intro j _
  rw [doubled_left,doubled_right,halfV,totalV,rightOf]
  ring

theorem doubled_signs (sg : σ=1 ∨ σ= -1) (p : ∀ i, y i=1 ∨ y i= -1) :
    Reflection.Signs (m+m) (extendFin (doubled σ y)) := by
  have g : ∀ i, doubled σ y i = 1 ∨ doubled σ y i = -1 := by
    apply halves
    · intro i; rw [doubled_left]; exact p i
    · intro i
      rw [doubled_right]
      rcases sg with rfl|rfl <;> rcases p i with e|e <;> simp [e]
  intro j hj
  rw [extendFin,dif_pos hj]
  exact g _

theorem doubled_signed (sg : σ=1 ∨ σ= -1) (y : Fin m → ℤ) :
    Reflection.Signed (m+m) σ (extendFin (doubled σ y)) := by
  have g : ∀ i : Fin (m+m), doubled σ y i.rev = σ*doubled σ y i := by
    apply halves
    · intro i
      rw [doubled_left]
      exact doubled_right σ y i
    · intro i
      rw [doubled_right,show (rightOf i).rev=leftOf i by simp [rightOf],doubled_left]
      rcases sg with rfl|rfl <;> ring
  intro j hj
  rw [extendFin,dif_pos (Reflection.turn_lt hj),extendFin,dif_pos hj]
  have e : (⟨Reflection.turn (m+m) j,Reflection.turn_lt hj⟩ : Fin (m+m)) =
      (⟨j,hj⟩ : Fin (m+m)).rev := Fin.ext (rev_val (⟨j,hj⟩ : Fin (m+m))).symm
  rw [e,g]

theorem Reached.read_half (a : Reached (halfV σ (joint (m+m) k s.Q)) u x y) :
    (Polynomial.X-1)^k ∣ poly (m+m) (extendFin (doubled σ y))-poly (m+m) (extendFin (doubled σ x)) ∧
    Polynomial.X^s.Q-1 ∣ poly (m+m) (extendFin (doubled σ y))-poly (m+m) (extendFin (doubled σ x)) := by
  refine read_match (k:=k) _ _ s.qpos ?_
  intro i
  rw [section_extend,section_extend,reading_half,reading_half]
  exact a.total i

theorem Reached.forced_pair (a : Reached (halfV σ V) (avg σ w) x y)
    (sg : σ=1 ∨ σ= -1)
    (matchBias : ∀ i, |w i|=1 → w i.rev = σ*w i) :
    ∀ i, |w i|=1 → ((doubled σ y i:ℤ):ℝ)=w i := by
  apply halves
  · intro j h
    have e : avg σ w j = w (leftOf j) := by
      rw [avg,rightOf,matchBias _ h]
      rcases sg with rfl|rfl <;> push_cast <;> ring
    rw [doubled_left,←e]
    exact a.fixed j (by rw [e]; exact h)
  · intro j h
    have b := matchBias _ h
    rw [show (rightOf j).rev=leftOf j by simp [rightOf]] at b
    have e : avg σ w j = σ*w (rightOf j) := by rw [avg,b]; ring
    have z := a.fixed j (by rw [e,abs_mul,h]; rcases sg with rfl|rfl <;> norm_num)
    rw [doubled_right,Int.cast_mul,z,e]
    rcases sg with rfl|rfl <;> push_cast <;> ring

end
end Shortest.Frequency
