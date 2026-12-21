import Sw.OrbitBase
import Sw.ChainQuotient
import Mathlib.RingTheory.Multiplicity

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

open Conjugates
def order (ζ : ℂ) (z : ringAt ζ) := emultiplicity (uniform ζ) z

theorem finite (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d)
    {z : ringAt ζ} (ne : z ≠ 0) : order ζ z < ⊤ := by
  obtain ⟨A,rfl⟩ := atRoot_surjective ζ z
  have pd : 0 < d := by rw [e]; exact pow_pos hp.pos _
  have live : ¬ phi d ∣ A := by
    rw [point pd prim]
    exact fun h => ne (Subtype.ext h)
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt (size d A) (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  rw [order,emultiplicity_lt_top,FiniteMultiplicity.def]
  refine ⟨n,fun h => ?_⟩
  have a : uniform ζ ^ n ∣ atRoot ζ A := (pow_dvd_pow _ (Nat.le_succ n)).trans h
  rw [uniform,←map_pow,divides_iff pd prim] at a
  have t := monotone pd a live
  rw [pow_size,priced hp e] at t
  exact not_le_of_gt l t

theorem additive (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d)
    (x y : ringAt ζ) : order ζ (x*y) = order ζ x + order ζ y :=
  emultiplicity_mul (prime hp e prim)

theorem at_zero (ζ : ℂ) : order ζ 0 = ⊤ := emultiplicity_zero _

theorem exact_base (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d)
    {z : ringAt ζ} (h : Associated z ((uniform ζ)^k)) : order ζ z = k := by
  rw [order,emultiplicity_eq_of_associated_right h,emultiplicity_pow_self_of_prime (prime hp e prim)]

end Factors

end
end Shortest.Frequency
