import SignReserve.Minor

namespace SignReserve
open Finset
noncomputable section

/-- A common denominator and numerators of controlled height. This uses
unreduced integers and works even when the determinant is negative. -/
def Short {ι : Type} (b : ℕ) (f : ι → ℝ) :=
  ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ 2^b ∧
    ∀ i, ∃ z : ℤ, |z| ≤ 2^b ∧ (z:ℝ) = f i * D

variable {ι κ : Type} {b c : ℕ} {f : ι → ℝ}

theorem Short.weaken (h : Short b f) (bc : b ≤ c) : Short c f := by
  obtain ⟨D,nz,low,js⟩ := h
  have pow := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) bc
  exact ⟨D,nz,low.trans pow,fun i => (js i).imp fun _ h => ⟨h.1.trans pow,h.2⟩⟩

theorem Short.reindex (h : Short b f) (p : κ → ι) : Short b (fun i => f (p i)) := by
  obtain ⟨D,nz,low,js⟩ := h
  exact ⟨D,nz,low,fun i => js (p i)⟩

theorem Short.bound (h : Short b f) (i : ι) : |f i| ≤ 2^b := by
  obtain ⟨D,nz,_,js⟩ := h
  obtain ⟨z,cap,eq⟩ := js i
  have hpos : 0 < |D| := abs_pos.mpr nz
  have lb : 1 ≤ |(D:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |D| by omega)
  calc
    _ ≤ |f i| * |(D:ℝ)| := le_mul_of_one_le_right (abs_nonneg _) lb
    _ = |(z:ℝ)| := by rw [← abs_mul,←eq]
    _ ≤ _ := by exact_mod_cast cap

variable [Fintype ι] [DecidableEq ι]

theorem square_det {A : Matrix ι ι ℝ} (ind : LinearIndependent ℝ (fun i => A i)) :
    A.det ≠ 0 := by
  classical
  let base := basisOfPiSpaceOfLinearIndependent ind
  let I : Matrix ι ι ℝ := 1
  let z := Matrix.of (fun i j => base.repr (I i) j)
  have hz (i) : ∑ k, z i k • A k = I i := by
    simpa only [z,Matrix.of_apply,base,coe_basisOfPiSpaceOfLinearIndependent] using
      base.sum_repr (I i)
  have eq : z * A = 1 := by
    ext i j
    change (z * A) i j = I i j
    rw [Matrix.mul_apply,← hz i,sum_apply]
    rfl
  have one := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_one] at one
  exact right_ne_zero_of_mul_eq_one one

def realMatrix (A : Matrix ι ι ℤ) := A.map (fun x => (x:ℝ))

theorem int_minor_bound (A : Matrix ι ι ℤ) (cap : ∀ i j, |A i j| ≤ 2^b) :
    |A.det| ≤ 2^minorBits (Fintype.card ι) b := by
  have u : ∀ i j, |realMatrix A i j| ≤ 2^b := by
    intro i j
    change |(A i j:ℝ)| ≤ _
    exact_mod_cast cap i j
  have h := minor_bound (realMatrix A) u
  unfold realMatrix at h
  rw [← Int.cast_det] at h
  exact_mod_cast h

theorem square_short (A : Matrix ι ι ℤ) (y : ι → ℤ)
    (ind : LinearIndependent ℝ (fun i => realMatrix A i))
    (eq : ∀ j, ∑ i, f i * (A i j:ℝ) = y j)
    (ha : ∀ i j, |A i j| ≤ 2^b) (hy : ∀ i, |y i| ≤ 2^b) :
    Short (minorBits (Fintype.card ι) b) f := by
  have det := square_det (A:=realMatrix A) ind
  unfold realMatrix at det
  rw [← Int.cast_det] at det
  refine ⟨A.det,by exact_mod_cast det,int_minor_bound A ha,fun i => ?_⟩
  refine ⟨(A.updateRow i y).det,int_minor_bound _ ?_,?_⟩
  · intro j k
    by_cases h : j = i
    · subst j; simpa using hy k
    · simpa [Matrix.updateRow,h,Function.update_of_ne h] using ha j k
  · have e : (A.updateRow i y).map (fun x => (x:ℝ)) =
        (realMatrix A).updateRow i (∑ j, f j • (realMatrix A) j) := by
      ext k j
      by_cases h : k = i
      · subst k
        simp only [Matrix.map_apply,Matrix.updateRow_self,sum_apply,Pi.smul_apply,smul_eq_mul]
        exact (eq j).symm
      · simp [realMatrix,Matrix.updateRow,h,Function.update_of_ne h]
    rw [Int.cast_det,Int.cast_det,e]
    exact (realMatrix A).det_updateRow_sum i f

end
end SignReserve
