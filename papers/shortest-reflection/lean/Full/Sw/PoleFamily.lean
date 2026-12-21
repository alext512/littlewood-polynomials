import Sw.PoleLaw

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

abbrev Family := ℕ → ℂ → ℕ → ℂ

def expansion (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) : Seq ℂ :=
  ∑ e ∈ s, ∑ w ∈ primitiveRoots e ℂ, ∑ i ∈ range (μ e), c e w i • wave w i

theorem single (hd : d ∈ s) (pd : 0 < d) (prim : IsPrimitiveRoot z d) (hi : i < μ d) :
    ∃ c : Family, expansion s μ c = wave z i := by
  classical
  refine ⟨fun e w j => if e=d then if w=z then if j=i then 1 else 0 else 0 else 0,?_⟩
  have g : z ∈ primitiveRoots d ℂ := (mem_primitiveRoots pd).mpr prim
  rw [expansion,sum_eq_single_of_mem d hd]
  · rw [sum_eq_single_of_mem z g]
    · simp [ite_smul,hi]
    intro w _ ne
    simp [ne]
  intro e _ ne
  simp [ne]

theorem expanded (pos : ∀ i ∈ s, 0 < i) (h : act (fieldP s μ) u = 0) :
    ∃ c : Family, expansion s μ c = u := by
  have a := resolves_allTerms pos h
  clear h
  induction a using Submodule.span_induction with
  | zero => exact ⟨fun _ _ _ => 0,by simp [expansion]⟩
  | mem v hv =>
    obtain ⟨d,hd,z,hz,i,hi,rfl⟩ := hv
    exact single hd (pos d hd) hz hi
  | add v w _ _ ev ew =>
    obtain ⟨c,rfl⟩ := ev
    obtain ⟨r,rfl⟩ := ew
    exact ⟨fun e z i => c e z i+r e z i,by simp only [expansion,add_smul,sum_add_distrib]⟩
  | smul a v _ ev =>
    obtain ⟨c,rfl⟩ := ev
    exact ⟨fun e z i => a*c e z i,by simp only [expansion,mul_smul,Finset.smul_sum]⟩

end Poles

end
end Shortest.Frequency
