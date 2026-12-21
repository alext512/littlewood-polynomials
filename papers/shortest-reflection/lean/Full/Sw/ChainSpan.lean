import Sw.Spectrum
import Sw.NeighborDual

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Spectrum
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {u : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z : ℂ} {P Q : ℂ[X]} {A B : ℤ[X]}

/-- Primitive frequencies without a preselected list of prime powers. -/
def allTerms (T : Finset ℕ) (μ : ℕ → ℕ) : Set (Seq ℂ) :=
  {u | ∃ d ∈ T, ∃ z, IsPrimitiveRoot z d ∧ ∃ i < μ d, u = wave z i}

theorem resolves_allTerms (pos : ∀ d ∈ s, 0 < d)
    (h : act (fieldP s μ) u = 0) :
    u ∈ Submodule.span ℂ (allTerms s μ) := by
  rw [←agrees] at h
  simp only [fieldP,Polynomial.map_prod,Polynomial.map_pow,phi,map_cyclotomic] at h
  refine resolves_all _ _ ?_ ?_ u h
  · intro d hd
    apply resolves_phi (pos d hd)
    intro z hz i hi
    exact Submodule.subset_span (s:=allTerms s μ) ⟨d,hd,z,hz,i,hi,rfl⟩
  · intro d hd e he z
    exact phi_coprime (pos d hd) (pos e he) z _ _

theorem spectrum (h : act (fieldP (orders L) μ) u = 0) :
    u ∈ Submodule.span ℂ (allTerms (orders L) μ) :=
  resolves_allTerms (fun _ hd => (orders_mem.mp hd).1) h

end Spectrum

end
end Shortest.Frequency
