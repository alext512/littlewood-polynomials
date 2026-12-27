import SignReserve.Mixed
import SignReserve.Gram
import SignReserve.Nearest

namespace SignReserve
open Finset
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
    {B : Finset ι} {f : ι → ℝ} {A : ι → κ → ℤ} {y : κ → ℤ}

def cold (B : Finset ι) (f : ι → ℝ) := univ \ movable B f

def lock (A : ι → κ → ℤ) (C : Finset ι) (i : ι) : κ ⊕ ↥C → ℤ
  | .inl j => A i j
  | .inr j => if i = j.val then 1 else 0

def frozen (B C : Finset ι) (f : ι → ℝ) (y : κ → ℤ) : κ ⊕ ↥C → ℤ
  | .inl j => y j
  | .inr j => if j.val ∈ B then near (f j.val) else 0

def Mixed (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ) (f : ι → ℝ) :=
  Within B f ∧ ∀ j, productRow A f j = y j

theorem locked (h : Mixed B A y f) (j : κ ⊕ ↥(cold B f)) :
    productRow (lock A (cold B f)) f j = frozen B (cold B f) f y j := by
  cases j with
  | inl j => exact h.2 j
  | inr j =>
    have off := (mem_sdiff.mp j.property).2
    have e : productRow (lock A (cold B f)) f (Sum.inr j) = f j.val := by
      simp [productRow,lock,mul_ite]
    rw [e,frozen]
    by_cases hj : j.val ∈ B
    · have a : ¬|f j.val| < 1 := by simpa only [movable_iff,if_pos hj] using off
      have z := near_diff (h.1 j.val hj)
      rw [if_neg a,abs_nonpos_iff,sub_eq_zero] at z
      rwa [if_pos hj]
    · have z : f j.val = 0 := by simpa [movable_iff,hj] using off
      rw [if_neg hj,z,Int.cast_zero]

theorem fewer_if_dependent (h : Mixed B A y f) (dep : ¬Independent (lock A (cold B f))) :
    ∃ z, Mixed B A y z ∧ (movable B z).card < (movable B f).card := by
  unfold Independent at dep
  push_neg at dep
  obtain ⟨c,eq,hc⟩ := dep
  have supp (i) (nz : c i ≠ 0) : i ∈ movable B f := by
    by_contra no
    have a : i ∈ cold B f := mem_sdiff.mpr ⟨mem_univ _,no⟩
    have e := eq (Sum.inr ⟨i,a⟩)
    exact nz (by simpa [productRow,lock,mul_ite] using e)
  obtain ⟨t,ok,lt⟩ := fewer h.1 supp hc
  refine ⟨_,⟨ok,fun j => ?_⟩,lt⟩
  have z : productRow A c j = 0 := eq (Sum.inl j)
  calc
    _ = productRow A f j + t * productRow A c j := by
      simp only [productRow,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
    _ = _ := by rw [h.2,z,mul_zero,add_zero]

theorem freeze (feas : ∃ f, Mixed B A y f) :
    ∃ f, Mixed B A y f ∧ Independent (lock A (cold B f)) := by
  classical
  have ex : ∃ k : ℕ, ∃ f, Mixed B A y f ∧ (movable B f).card = k :=
    ⟨_,feas.choose,feas.choose_spec,rfl⟩
  obtain ⟨f,h,e⟩ := Nat.find_spec ex
  refine ⟨f,h,?_⟩
  by_contra dep
  obtain ⟨z,hz,drop⟩ := fewer_if_dependent h dep
  exact Nat.not_le_of_lt (drop.trans_eq e) (Nat.find_min' ex ⟨z,hz,rfl⟩)

theorem locked_count [Fintype κ] (ind : Independent (lock A (cold B f))) :
    (movable B f).card ≤ Fintype.card κ := by
  have t := ind.card
  rw [Fintype.card_sum,Fintype.card_coe,cold,card_sdiff (subset_univ _),card_univ] at t
  have sm := card_le_univ (movable B f)
  omega

end
end SignReserve
