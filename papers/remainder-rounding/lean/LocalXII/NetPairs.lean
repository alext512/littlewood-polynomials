import LocalXII.NetRoots
import Arithmetic.Oscillating
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {z w : ℂ}
open Arithmetic
def times (G : ℤ[X]) (z : ℂ) := (SignReserve.lifts ℂ G).roots.count z

theorem times_size (G : ℤ[X]) (z : ℂ) : times G z ≤ G.natDegree := by
  refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans ?_)
  exact (lift_degree _ _).le

theorem split (mon : G.Monic) :
    SignReserve.lifts ℂ G = ∏ z ∈ roster G, (X-C z)^times G z := by
  have e := eq_prod_roots_of_splits (IsAlgClosed.splits (SignReserve.lifts ℂ G))
  rw [map_id, (show (SignReserve.lifts ℂ G).Monic from mon.map _).leadingCoeff,
    map_one,map_one,one_mul,Finset.prod_multiset_map_count] at e
  exact e

theorem from_pairs (g : GcdOf L d G) (h : Signed L d)
    (zero : ∀ z ∈ roster G, ∀ i < times G z, pair p z i = 0) :
    SignReserve.lifts ℂ G ∣ p := by
  rw [split g.monic]
  apply prod_dvd_of_coprime
  · intro z _ w _ ne
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
  · intro z hz
    exact (pair_dvd (roster_root g h hz).1 _ _).mpr (zero z hz)

end Sampling

end
end LocalXII
