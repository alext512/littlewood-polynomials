import Sw.FiberSigns
import Sw.Mean

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Reflection Real

theorem paper_growth (hp : Nat.Prime p) (e : d=p^(j+1)) (s : Signs n u) (nd : ¬d ∣ n)
    (ord : Vanishes n k u) :
    (∀ ζ : ℂ, IsPrimitiveRoot ζ d → aeval ζ (poly n u) ≠ 0) ∧
    exp ((k:ℝ)*log p/d.totient) ≤
      (∏ ζ ∈ primitiveRoots d ℂ, ‖aeval ζ (poly n u)‖) ^ ((d.totient:ℝ)⁻¹) := by
  have pd : 0 < d := by rw [e]; exact pow_pos hp.pos _
  have g := signs_live hp e s nd
  refine ⟨fun ζ h => mt (point pd h).mpr g,?_⟩
  have m := norm_reserve hp e g (order_iff.mp ord)
  unfold Conjugates.size Edge.value at m
  rw [Complex.norm_prod] at m
  have pos := hp.pos
  have h := Real.rpow_le_rpow (by positivity) m (inv_nonneg.mpr (Nat.cast_nonneg d.totient))
  rw [Real.rpow_def_of_pos (by positivity : 0 < (p:ℝ)^k),log_pow,←div_eq_mul_inv] at h
  exact h

end Fibers

end
end Shortest.Frequency
