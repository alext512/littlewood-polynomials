import LocalXII.NetPairs

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {z w : ℂ}
open Arithmetic
abbrev Root (G : ℤ[X]) := ↥(roster G)
abbrev Mode (G : ℤ[X]) := Σ z : Root G, Fin (times G z)
abbrev Coeffs (G : ℤ[X]) := (z : Root G) → Fin (times G z) → ℂ

def test (G : ℤ[X]) (t : Mode G) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := pair p t.1.val t.2.val
  map_add' p r := by unfold pair; rw [drive_add]; rfl
  map_smul' c p := by unfold pair; rw [← C_mul',drive_mul,drive_C]; rfl

theorem expand_form (g : GcdOf L d G) (h : Signed L d)
    (f : ℂ[X] →ₗ[ℂ] ℂ) (kill : ∀ p, SignReserve.lifts ℂ G ∣ p → f p = 0) :
    ∃ c : Coeffs G, ∀ p : ℂ[X], f p =
      ∑ z : Root G, ∑ i : Fin (times G z), c z i * pair p z i := by
  have he : ⨅ t, LinearMap.ker (test G t) ≤ LinearMap.ker f := by
    intro p hp
    apply LinearMap.mem_ker.mpr
    apply kill
    apply from_pairs g h
    intro z hz i hi
    let t : Mode G := ⟨⟨z,hz⟩,⟨i,hi⟩⟩
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp t)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_span_of_iInf_ker_le_ker he)
  refine ⟨fun z i => c ⟨z,i⟩,fun p => ?_⟩
  have e := LinearMap.congr_fun hc p
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at e
  rw [Fintype.sum_sigma] at e
  exact e.symm

end Sampling

end
end LocalXII
