import LocalXII.MultiplicityC

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Orbit
open SignReserve
variable {L G : ℤ[X]} {n d D k s t j : ℕ} {z : ℂ}

theorem supported (h : Signed L d) (c : GcdOf L d G) :
    Supported (LocalXII.spectrum G) d := by
  intro t big
  by_contra he
  let z := Complex.exp (2 * Real.pi * Complex.I / t)
  have ht := h.pos.trans big
  have hz : IsPrimitiveRoot z t := Complex.isPrimitiveRoot_exp t ht.ne'
  have ps : 0 < (lifts ℂ G).rootMultiplicity z :=
    (Nat.pos_of_ne_zero he).trans_eq (value c.monic ht hz).symm
  have root : (lifts ℂ G).IsRoot z := (rootMultiplicity_pos (lifts_ne ℂ c.monic.ne_zero)).mp ps
  have le := (c.root h root).2.2
  exact not_le.mpr big (hz.eq_orderOf.le.trans le)

theorem decreasing (h : Signed L d) (c : GcdOf L d G) :
    Decreasing (LocalXII.spectrum G) := by
  intro s t ht dv
  have hs := Nat.pos_of_dvd_of_pos dv ht
  let z := Complex.exp (2 * Real.pi * Complex.I / t)
  have hz : IsPrimitiveRoot z t := Complex.isPrimitiveRoot_exp t ht.ne'
  obtain ⟨j,hj⟩ := dv
  have pj : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ ht : 0 < s*j)
  have hjs := hz.pow ht (hj.trans (mul_comm s j))
  rw [← value c.monic ht hz,← value c.monic hs hjs]
  exact power_stable h c (hz.ne_zero ht.ne') pj

theorem on_divisors (h : Signed L d) (c : GcdOf L d G) (p : 0 < s)
    (hz : IsPrimitiveRoot z s) :
    IsLeast {x | ∃ j : ℕ, 0 < j ∧ x = (lifts ℂ L).rootMultiplicity (z^j)}
      (LocalXII.spectrum G s) := by
  rw [← value c.monic p hz]
  exact minimum h c (hz.ne_zero p.ne')

theorem all_orders (h : Signed L d) (c : GcdOf L d G) :
    F167.base (LocalXII.spectrum G) = G :=
  (supported h c).finite_product.trans (spectrum_eq h c le_rfl)

end Orbit

end
end LocalXII
