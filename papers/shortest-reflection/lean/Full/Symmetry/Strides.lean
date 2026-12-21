import Symmetry.Sampling

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A small sum of squares gives one stride with small values at
all the other sites of a prescribed stencil. -/

variable {n x q D j : ℕ} {u : Seq ℝ}
def room (n x q D : ℕ) (back : Bool) :=
  x < n ∧ (back = true → D*q ≤ x) ∧ (back = false → x + D*q < n)

theorem stride_room (size : 2*(D*q) ≤ n) (hx : x < n) :
    ∃ back, room n x q D back := by
  by_cases h : D*q ≤ x
  · exact ⟨true,hx,fun _ => h,by simp⟩
  · exact ⟨false,hx,by simp,fun _ => by omega⟩

theorem stride_sq {back : Bool} (hr : room n x q D back) (hj : j < D) :
    ∑ i ∈ range q, u (sampleAt back x (i+1) (j+1)) ^ 2 ≤
      ∑ i ∈ range n, u i ^ 2 := by
  let f := fun i => sampleAt back x (i+1) (j+1)
  have ub : ∀ i ∈ range q, (j+1)*(i+1) ≤ D*q :=
    fun i hi => Nat.mul_le_mul hj (mem_range.mp hi)
  have sub : (range q).image f ⊆ range n := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [mem_range]
    obtain ⟨x0,h1,h2⟩ := hr
    have := ub _ ha
    unfold f sampleAt
    cases back <;> simp [Bool.false_eq_true] at * <;> omega
  have inj : Set.InjOn f (range q : Finset ℕ) := by
    intro a ha b hb eq
    have t := ub _ ha
    have v := ub _ hb
    obtain ⟨_,h1,_⟩ := hr
    have c : (j+1)*(a+1) = (j+1)*(b+1) := by
      unfold f sampleAt at eq
      cases back
      · exact Nat.add_left_cancel eq
      · have : D*q ≤ x := h1 rfl
        change x - (j+1)*(a+1) = x - (j+1)*(b+1) at eq
        omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by omega : 0 < j+1) c)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => (u i)^2) sub
    (by intro i _ _; exact sq_nonneg _)
  rw [sum_image inj] at h
  exact h

theorem stride_good {η : ℝ} {back : Bool} (he : 0 ≤ η) (hr : room n x q D back)
    (hs : (D:ℝ)*(∑ i ∈ range n, u i ^ 2) < q*η^2) :
    ∃ b, 0 < b ∧ b ≤ q ∧ ∀ j, 0 < j → j ≤ D → |u (sampleAt back x b j)| ≤ η := by
  let f := fun i j => u (sampleAt back x (i+1) (j+1)) ^ 2
  have h : (∑ i ∈ range q, ∑ j ∈ range D, f i j) < q*η^2 := by
    rw [sum_comm]
    apply lt_of_le_of_lt _ hs
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range D) (fun j hj => stride_sq (u := u) hr (mem_range.mp hj))
  obtain ⟨i,hi,small⟩ : ∃ i ∈ range q, (∑ j ∈ range D, f i j) < η^2 := by
    by_contra! no
    apply not_le.mpr h
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum no
  refine ⟨i+1,by omega,mem_range.mp hi,?_⟩
  rintro (_|j) hj hp
  · omega
  have e := single_le_sum (s := range D) (f := f i)
    (fun z _ => sq_nonneg _) (mem_range.mpr (by omega : j < D))
  have a := e.trans_lt small
  unfold f at a
  exact le_of_sq_le_sq (by rw [sq_abs]; exact a.le) he

end

end Symmetry
