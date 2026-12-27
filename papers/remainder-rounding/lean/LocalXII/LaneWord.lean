import LocalXII.LaneMass

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
attribute [local irreducible] Finset.univ
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

variable {P : Batch → ℕ}

def word (P : Batch → ℕ) (F : Finset ℕ) (j : ℕ) :=
  if j ∈ reserve P then paint F (Function.invFun (idx P) j)
  else if j ∈ F then -pattern j else pattern j

theorem signs (P : Batch → ℕ) (F : Finset ℕ) :
    Obstruction.Signs height (word P F) := by
  intro j _
  have one : |word P F j| = 1 := by
    unfold word
    split_ifs
    · exact paint_abs _ _
    · rw [abs_neg,pat_abs]
    · exact pat_abs _
  rcases le_total 0 (word P F j) with p|p
  · exact .inl ((abs_of_nonneg p).symm.trans one)
  · rw [abs_of_nonpos p] at one
    exact .inr (by omega)

theorem at_wire (p : Layout P) (F : Finset ℕ) (u : Wire) :
    word P F (idx P u) = paint F u := by
  have mem : idx P u ∈ reserve P := mem_image.mpr ⟨u,mem_univ u,rfl⟩
  rw [word,if_pos mem,Function.leftInverse_invFun p.unique]

theorem on_outside (P : Batch → ℕ) (F : Finset ℕ) {j : ℕ} (hj : j ∉ reserve P) :
    word P F j = if j ∈ F then -pattern j else pattern j := if_neg hj

theorem image_sum {ι : Type} [Fintype ι] {g : ι → ℕ} (p : Function.Injective g)
    (u : ℕ → ℤ) (w : ι → ℤ) (eq : ∀ i, u (g i) = w i) (z : ℤ → ℤ) :
    (∑ j ∈ univ.image g, u j * z j) = ∑ i, w i * z (g i) := by
  rw [sum_image p.injOn]
  simp_rw [eq]

theorem wire_sum (p : Layout P) (h : Lane z) (f : F ⊆ range height) (sm : F.card ≤ 3) :
    (∑ j ∈ reserve P, word P F j * z j) = 2*(∑ j ∈ F, pattern j * z j) := by
  exact (image_sum p.unique _ _ (at_wire p F) z).trans (painted p h f sm)

theorem adjust (p : Layout P) (f : F ⊆ range height) (out : Disjoint F (reserve P))
    (h : Lane z) :
    ∑ j ∈ range height \ reserve P, word P F j * z j =
      -(2*(∑ j ∈ F, pattern j * z j)) := by
  let V := range height \ reserve P
  have zero : ∑ j ∈ V, pattern j * z j = 0 := by
    have e := sum_sdiff (f:=fun i => pattern i*z i) p.reserved.1
    rw [at_reserve p h,add_zero] at e
    exact e.trans (basic h _)
  have incl : F ⊆ V := fun i hi => mem_sdiff.mpr ⟨f hi,disjoint_left.mp out hi⟩
  have eq : ∑ j ∈ V, word P F j * z j =
      ∑ j ∈ V, (pattern j*z j - (if j ∈ F then 2*(pattern j*z j) else 0)) := by
    apply sum_congr rfl
    intro i hi
    rw [on_outside P F (mem_sdiff.mp hi).2]
    split <;> ring
  have hit : V.filter (· ∈ F) = F := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨incl e,e⟩⟩
  rw [eq,sum_sub_distrib,zero,← sum_filter,hit,← mul_sum,zero_sub]

theorem corrected (p : Layout P) (f : F ⊆ range height) (sm : F.card ≤ 3)
    (out : Disjoint F (reserve P)) (h : Lane z) :
    ∑ j ∈ range height, word P F j * z j = 0 := by
  rw [← sum_sdiff p.reserved.1,adjust p f out h,wire_sum p h f sm,neg_add_cancel]

end Tracks

end Demo

end
end LocalXII
