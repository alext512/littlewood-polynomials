import Arithmetic.Paper
import Symmetry.Density

/-! Reflection flags in §3. Transfer the independent lower bound of the
companion paper to the present convention for polynomial requests. -/
namespace Arithmetic.Paper
open Finset Filter Polynomial
open scoped Classical
noncomputable section

def Contrast (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ Even k ∧ IsGreatest {j | Request n j false} k ∧
    ExactRequest n k false ∧ ¬ Request n k true

def contrasts (Y : ℝ) := (Icc 1 ⌊Y⌋₊).filter Contrast

variable {n k : ℕ}

theorem contrast_of_failure (h : Symmetry.Failure n k) : Contrast n := by
  obtain ⟨u,hu,ho⟩ := h.maximum.1
  let P := Obstruction.polynomial n u
  have hd : P.natDegree = n-1 := (signs_degree h.length hu).2
  have hp : Littlewood n P := by
    refine ⟨by have := h.length; omega,?_⟩
    intro i hi
    have he : P.coeff i = u i := word_coeff u hi
    rw [he]
    exact hu i hi
  have he : rootMultiplicity 1 P = k :=
    (multiplicity_eq_iff h.length hu).mpr (h.forced _ hu ho).1
  refine ⟨k,h.order,Nat.even_iff.mpr h.even,⟨⟨P,hp,he.ge,by simp [Meets]⟩,?_⟩,
    ⟨P,hp,he,by simp [Meets]⟩,?_⟩
  · intro j hj
    obtain ⟨f,hf,_⟩ := (atLeast_polynomial h.length).mpr hj
    exact h.maximum.2 ⟨_,signs_signs f,hf⟩
  · intro hj
    obtain ⟨f,hf,hr⟩ := (atLeast_polynomial h.length).mpr hj
    exact h.excluded ⟨_,signs_signs f,hf,hr rfl⟩

theorem contrast_nat :
    ∃ C X₀ : ℕ, 0 < C ∧ ∀ X ≥ X₀,
      X ≤ C * ell X * ((Icc 1 X).filter Contrast).card := by
  obtain ⟨C,X₀,hc,H⟩ := Symmetry.FrequencyLower.frequent_failures
  refine ⟨C,X₀,hc,?_⟩
  intro X hx
  obtain ⟨E,he,hE⟩ := H X hx
  apply he.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨hle,s,h,_⟩ := hE n hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.length,hle⟩,contrast_of_failure h⟩

theorem contrast_density :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * Y / Real.log Y ≤ ((contrasts Y).card:ℝ) := by
  obtain ⟨C,X₀,hc,H⟩ := contrast_nat
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (2*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (X₀:ℝ),eventually_ge_atTop (2:ℝ)] with Y h₀ h₂
  let X := ⌊Y⌋₊
  have hx : X₀ ≤ X := Nat.le_floor h₀
  have hh : 2 ≤ X := Nat.le_floor (by norm_num; exact h₂)
  have hy : Y ≤ 2*(X:ℝ) := by
    have h' : (2:ℝ) ≤ X := by exact_mod_cast hh
    have hu : Y < X+1 := Nat.lt_floor_add_one Y
    linarith
  have hx' := (block_log (show 0 < X by omega)).1
  have hu : (X:ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hl := Real.log_le_log (by exact_mod_cast block_pos (ell X))
    ((Nat.cast_le.mpr hx').trans hu)
  change scale (ell X) ≤ Real.log Y at hl
  rw [scale_eq] at hl
  have hb : (X:ℝ) ≤ C * (ell X:ℝ) * ((contrasts Y).card:ℝ) := by
    unfold contrasts
    exact_mod_cast H X hx
  rw [div_le_iff₀ (Real.log_pos (by linarith : 1 < Y)),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < 2*(C:ℝ))]
  calc
    _ ≤ Real.log 2 * (2*(C * (ell X:ℝ) * ((contrasts Y).card:ℝ))) :=
      mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) ht.le
    _ = ((contrasts Y).card:ℝ) * ((ell X:ℝ)*Real.log 2) * (2*C) := by ring
    _ ≤ _ := by gcongr

end
end Arithmetic.Paper
