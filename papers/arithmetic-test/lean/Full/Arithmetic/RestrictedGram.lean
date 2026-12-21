import Arithmetic.GramSolve

/-! Every subcollection of the full Gram matrix has the same
entrywise error bound and inverse estimates. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

variable {m k b : ℕ} {s : Finset ℕ}

theorem SmallError.restrict {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {e : ℝ} (h : SmallError A e) (f : κ → ι) (hf : Function.Injective f) :
    SmallError (A.submatrix f f) e := by
  refine ⟨h.nonneg,?_,?_⟩
  · intro i j
    rw [Matrix.sub_apply,← Matrix.submatrix_one f hf, Matrix.submatrix_apply,
      Matrix.submatrix_apply,← Matrix.sub_apply]
    exact h.error _ _
  · exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fintype.card_le_of_injective f hf)) h.nonneg).trans h.small

def includeWave (hs : Roster m k s) (i : Grid.Wave m k k s) : Index m k :=
  ⟨⟨i.1.val,insert_subset_insert 1 hs.sub i.1.property⟩,
    ⟨i.2.1.val,by
      have hh := i.2.1.isLt
      change i.2.1.val < Grid.depth m k (k+1) i.1.val
      unfold Grid.depth at hh ⊢
      split_ifs at hh ⊢ <;> omega⟩,i.2.2⟩

theorem includeWave_inj (hs : Roster m k s) : Function.Injective (includeWave hs) := by
  rintro ⟨d,r,z⟩ ⟨e,t,w⟩ hi
  have he : d = e := Subtype.ext (congrArg (fun i : Index m k => i.1.val) hi)
  subst e
  have ht : r = t := Fin.ext (congrArg level hi)
  have hw : z = w := Subtype.ext (congrArg root hi)
  rw [ht,hw]

def shorterGram (hs : Roster m k s) (b : ℕ) : Matrix (Grid.Wave m k k s) (Grid.Wave m k k s) ℂ :=
  (gram m k b 1).submatrix (includeWave hs) (includeWave hs)

theorem shorter_inverse (hm : Regular m) (hm' : 32768 ≤ m) (hs : Roster m k s)
    (hb : m^36 ≤ b) :
    (∀ i j, ‖(shorterGram hs b - 1) i j‖ ≤ 384 * (2*scale m)^30 / b) ∧
    IsUnit (shorterGram hs b) ∧
    ‖((shorterGram hs b)⁻¹).mulVecLin.toContinuousLinearMap‖ ≤ 2 ∧
    ∀ x, ∑ i, ‖(((shorterGram hs b)⁻¹).mulVec x) i‖^2 ≤ 4 * ∑ i, ‖x i‖^2 := by
  have h := (gram_small hm hm' hs.pos hs.bound hb le_rfl).restrict _ (includeWave_inj hs)
  refine ⟨?_,h.unit,h.opNorm,h.euclidean⟩
  intro i j
  refine (h.error i j).trans (div_le_div_of_nonneg_right
    ((gramCost_le (by omega : 1 ≤ m)).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [scale_half m] : (m:ℝ) ≤ 2*scale m) _) (by norm_num)

end
end Arithmetic.Legendre
