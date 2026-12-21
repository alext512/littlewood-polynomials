import Sw.ChainAssocDer

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

abbrev ringAt (ζ : ℂ) := Algebra.adjoin ℤ ({ζ}:Set ℂ)

def atRoot (ζ : ℂ) : ℤ[X] →ₐ[ℤ] ringAt ζ :=
  (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).codRestrict (ringAt ζ) (by
    intro P
    rw [ringAt,Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨P,rfl⟩)

theorem atRoot_val (ζ : ℂ) (A : ℤ[X]) :
    ((atRoot ζ A : ringAt ζ) : ℂ) = aeval ζ A := rfl

theorem atRoot_surjective (ζ : ℂ) : Function.Surjective (atRoot ζ) := by
  rintro ⟨x,h⟩
  rw [ringAt,Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨P,rfl⟩ := h
  exact ⟨P,rfl⟩

theorem root_iff (pd : 0 < d) (prim : IsPrimitiveRoot ζ d) :
    atRoot ζ A = atRoot ζ B ↔ phi d ∣ A-B := by
  rw [point pd prim,map_sub,sub_eq_zero]
  exact Subtype.ext_iff

theorem divides_iff (pd : 0 < d) (prim : IsPrimitiveRoot ζ d) :
    atRoot ζ A ∣ atRoot ζ B ↔ LocalDiv d A B := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨P,rfl⟩ := atRoot_surjective ζ x
    exact ⟨P,(root_iff pd prim).mp (by rw [h,map_mul])⟩
  rintro ⟨P,g⟩
  exact ⟨atRoot ζ P,by rw [←map_mul]; exact (root_iff pd prim).mpr g⟩

theorem Same.associated (pd : 0 < d) (prim : IsPrimitiveRoot ζ d)
    (h : Same d A B) : Associated (atRoot ζ A) (atRoot ζ B) :=
  associated_of_dvd_dvd ((divides_iff pd prim).mpr h.1) ((divides_iff pd prim).mpr h.2)

end Factors

end
end Shortest.Frequency
