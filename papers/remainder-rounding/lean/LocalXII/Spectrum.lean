import LocalXII.Layers
import SignReserve.Dilation

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
variable {L G : ℤ[X]} {d D s k : ℕ} {z : ℂ}

/-- For integer coefficients, multiplicity at one primitive root gives
the full cyclotomic power. -/
theorem one_primitive (pos : 0 < s) (hz : IsPrimitiveRoot z s)
    (div : (X-C z)^k ∣ G.map toC) : cyclotomic s ℤ ^ k ∣ G := by
  apply (cyclo_dvd_pow pos G).mpr
  intro w hw i low
  apply (cyclo_dvd_iff pos hw _).mp
  apply (cyclo_dvd_iff pos hz _).mpr
  have he := (taylor_dvd_iff z (G.map toC)).mp div i low
  rw [hasse_map,eval_map] at he
  exact he

def spectrum (G : ℤ[X]) := raised (G.map toC) (fun _ => 0)

theorem spectrum_dvd (G : ℤ[X]) (D : ℕ) : layers D (spectrum G) ∣ G := by
  apply cyclo_prod_dvd
  intro s hs
  by_cases zero : spectrum G s = 0
  · rw [zero,pow_zero]; exact one_dvd _
  have pos := (mem_Icc.mp hs).1
  obtain ⟨z,hz,eq⟩ := raised_at (f:=fun _ => 0) (M:=G.map toC) pos (Nat.pos_of_ne_zero zero)
  apply one_primitive pos hz
  rw [spectrum,eq]
  exact (G.map toC).pow_rootMultiplicity_dvd z

theorem spectrum_eq (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) :
    layers D (spectrum G) = G := by
  have lim : Limited (G.map toC) D := by
    refine ⟨(c.monic.map _).ne_zero,natDegree_map_le.trans ((c.rank h).2.trans dd),
      fun z root => ?_⟩
    have e := c.root h (K:=ℂ) (z:=z) root
    exact mem_Icc.mpr ⟨e.2.1,e.2.2.trans dd⟩
  have dvd : G ∣ layers D (spectrum G) :=
    (Polynomial.map_dvd_map toC Int.cast_injective c.monic).mp (lim.dvd_raised _)
  exact eq_of_monic_of_dvd_of_natDegree_le c.monic (layers_monic _ _)
    dvd (natDegree_le_of_dvd (spectrum_dvd _ _) c.monic.ne_zero)

theorem within_spectrum (mon : G.Monic) (hs : 0 < s) (div : cyclotomic s ℤ ^ k ∣ G) :
    k ≤ spectrum G s := by
  let z := Complex.exp (2 * Real.pi * Complex.I / s)
  have hz : IsPrimitiveRoot z s := Complex.isPrimitiveRoot_exp s hs.ne'
  have dd := Polynomial.map_dvd toC div
  rw [Polynomial.map_pow,map_cyclotomic] at dd
  have leg := (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (hz.isRoot_cyclotomic hs)) k).trans dd
  have le := (le_rootMultiplicity_iff (mon.map toC).ne_zero).mpr leg
  exact le.trans ((le_sup (f:=fun w => rootMultiplicity w (G.map toC))
    ((mem_primitiveRoots hs).mpr hz)).trans (le_max_right _ _))

theorem decreasing_retained {m : ℕ → ℕ} (mono : Decreasing m)
    (div : layers D m ∣ L) (c : GcdOf L d G) : layers D m ∣ G := by
  apply c.greatest
  exact fun i _ => (layers_expand mono D (i+1)).trans (_root_.map_dvd (expand ℤ (i+1)) div)

end
end LocalXII
