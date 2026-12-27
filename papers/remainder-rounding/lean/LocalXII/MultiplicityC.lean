import LocalXII.Spectrum

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Orbit
open SignReserve
variable {L G : ℤ[X]} {n d D k s t j : ℕ} {z : ℂ}

theorem power_le (h : Signed L d) (c : GcdOf L d G) (hz : z ≠ 0) (p : 0 < j) :
    (lifts ℂ G).rootMultiplicity z ≤ (lifts ℂ L).rootMultiplicity (z^j) := by
  have ne := lifts_ne ℂ h.ne
  rw [← expand_mult hz p ne]
  exact mult_of_dvd ((expand_ne_zero p).mpr ne) (c.all_closed h p) z

theorem on_powers (h : Signed L d) (c : GcdOf L d G) (hz : z ≠ 0) :
    k ≤ (lifts ℂ G).rootMultiplicity z ↔
      ∀ j : ℕ, 0 < j → k ≤ (lifts ℂ L).rootMultiplicity (z^j) := by
  constructor
  · intro l j p
    exact l.trans (power_le h c hz p)
  intro all
  have ne := lifts_ne ℂ h.ne
  apply (le_rootMultiplicity_iff (lifts_ne ℂ c.monic.ne_zero)).mpr
  obtain ⟨A,eq⟩ := c.bezout h ℂ
  rw [eq]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  have p := Nat.succ_pos i
  apply (le_rootMultiplicity_iff ((expand_ne_zero p).mpr ne)).mp
  rw [expand_mult hz p ne]
  exact all _ p

theorem minimum (h : Signed L d) (c : GcdOf L d G) (hz : z ≠ 0) :
    IsLeast {x | ∃ j : ℕ, 0 < j ∧ x = (lifts ℂ L).rootMultiplicity (z^j)}
      ((lifts ℂ G).rootMultiplicity z) := by
  constructor
  · by_contra miss
    have le : (lifts ℂ G).rootMultiplicity z + 1 ≤ (lifts ℂ G).rootMultiplicity z := by
      apply (on_powers h c hz).mpr
      intro j p
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (power_le h c hz p)
        (fun e => miss ⟨j,p,e⟩))
    omega
  · rintro a ⟨j,p,rfl⟩
    exact power_le h c hz p

theorem divides_all (mon : G.Monic) (hs : 0 < s) :
    k ≤ LocalXII.spectrum G s ↔ cyclotomic s ℤ ^ k ∣ G := by
  refine ⟨fun le => ?_,within_spectrum mon hs⟩
  exact (pow_dvd_pow _ le).trans
    ((dvd_prod_of_mem (fun t => cyclotomic t ℤ ^ LocalXII.spectrum G t)
      (mem_Icc.mpr ⟨hs,le_rfl⟩ : s ∈ Icc 1 s)).trans (spectrum_dvd G s))

theorem value (mon : G.Monic) (hs : 0 < s) (hz : IsPrimitiveRoot z s) :
    (lifts ℂ G).rootMultiplicity z = LocalXII.spectrum G s := by
  apply le_antisymm
  · exact within_spectrum mon hs (one_primitive hs hz ((lifts ℂ G).pow_rootMultiplicity_dvd z))
  · have u := Polynomial.map_dvd toC ((divides_all mon hs).mp le_rfl)
    rw [Polynomial.map_pow,map_cyclotomic] at u
    exact (le_rootMultiplicity_iff (lifts_ne ℂ mon.ne_zero)).mpr
      ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (hz.isRoot_cyclotomic hs)) _).trans u)

theorem power_stable (h : Signed L d) (c : GcdOf L d G) (hz : z ≠ 0) (p : 0 < j) :
    (lifts ℂ G).rootMultiplicity z ≤ (lifts ℂ G).rootMultiplicity (z^j) := by
  rw [← expand_mult hz p (lifts_ne ℂ c.monic.ne_zero)]
  exact mult_of_dvd ((expand_ne_zero p).mpr (lifts_ne ℂ c.monic.ne_zero))
    (c.stable h ℂ p) z

end Orbit

end
end LocalXII
