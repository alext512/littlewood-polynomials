import SignReserve.Column
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace SignReserve
open Finset
noncomputable section

def interior (S : Finset ℕ) (f : ℕ → ℝ) := S.filter fun i => |f i| < 1

variable {r : ℕ} {S A : Finset ℕ} {f : ℕ → ℝ}

theorem dependence (V : ℕ → ZV r) (sub : A ⊆ S) (big : r < A.card) :
    ∃ c : ℕ → ℝ, (∀ i, c i ≠ 0 → i ∈ A) ∧ (∃ i, c i ≠ 0) ∧
      ∑ i ∈ S, c i • realCol V i = 0 := by
  classical
  have dep : ¬ LinearIndependent ℝ (fun i : ↥A => realCol V i) := by
    intro lin
    have le := lin.fintype_card_le_finrank
    simp only [RV,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_coe] at le
    exact Nat.not_le_of_lt big le
  obtain ⟨v,z,i,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  let c (j : ℕ) := if hj : j ∈ A then v ⟨j,hj⟩ else 0
  have supp (j) (hj : c j ≠ 0) : j ∈ A := by
    by_cases ha : j ∈ A
    · exact ha
    · simp [c,ha] at hj
  refine ⟨c,supp,⟨i,by simpa only [c,dif_pos i.property] using ne⟩,?_⟩
  rw [← sum_subset sub (fun j _ hj => by simp [c,hj])]
  refine Eq.trans ?_ z
  apply sum_bij (fun j hj => (⟨j,hj⟩ : ↥A))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · exact fun j _ => ⟨j,j.property,rfl⟩
  · intro j hj
    simp only [c,dif_pos hj]

def boundaryTime (x y : ℝ) := if 0 < y then (1-x)/y else (-1-x)/y

theorem boundaryTime_spec {x y : ℝ} (hx : |x| < 1) (hy : y ≠ 0) :
    0 < boundaryTime x y ∧ |x + boundaryTime x y*y| = 1 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ boundaryTime x y → |x + t*y| ≤ 1 := by
  obtain ⟨a,b⟩ := abs_lt.mp hx
  unfold boundaryTime
  split
  next pos =>
    refine ⟨div_pos (by linarith) pos,by rw [div_mul_cancel₀ _ hy]; ring_nf; norm_num,?_⟩
    intro t ht le
    have high := (le_div_iff₀ pos).mp le
    exact abs_le.mpr ⟨by linarith [mul_nonneg ht pos.le],by linarith⟩
  next no =>
    have neg : y < 0 := lt_of_le_of_ne (le_of_not_gt no) hy
    refine ⟨div_pos_of_neg_of_neg (by linarith) neg,
      by rw [div_mul_cancel₀ _ hy]; ring_nf; norm_num,?_⟩
    intro t ht le
    have low := (le_div_iff_of_neg neg).mp le
    exact abs_le.mpr ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos ht neg.le]⟩

end
end SignReserve
