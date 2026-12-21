import Sw.ChainUnits

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

def uniform (ζ : ℂ) : ringAt ζ := atRoot ζ (1-X)

theorem uniform_val (ζ : ℂ) : ((uniform ζ : ringAt ζ) : ℂ) = 1-ζ := by
  rw [uniform,atRoot_val,map_sub,map_one,aeval_X]

theorem signed_base (d : ℕ) : Same d (X-1) (1-X) := by
  constructor <;> apply LocalDiv.of_dvd <;> exact ⟨-1,by ring⟩

theorem Same.uniform_pow (pd : 0 < d) (prim : IsPrimitiveRoot ζ d)
    (h : Same d A ((X-1)^k)) : Associated (atRoot ζ A) ((uniform ζ)^k) := by
  rw [uniform,←map_pow]
  exact (h.trans ((signed_base _).power k)).associated pd prim

theorem paper_8 (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    Associated (p:ringAt ζ) ((uniform ζ)^d.totient) ∧
    (∀ i < j, Associated (atRoot ζ (phi (p^(i+1)))) ((uniform ζ)^(p^(i+1)).totient)) ∧
    (∀ i, j < i → atRoot ζ (phi (p^(i+1))) = (p:ringAt ζ)) ∧
    ζ*aeval ζ (derivative (phi d)) = d/(ζ^(d/p)-1) ∧
    Associated (atRoot ζ (X*derivative (phi d))) ((uniform ζ)^(d.totient*(j+1)-p^j)) := by
  have pd : 0 < d := by rw [e]; exact pow_pos hp.pos _
  have x : atRoot ζ (C (p:ℤ)) = (p:ringAt ζ) := by
    apply Subtype.ext
    rw [atRoot_val]
    simp
  refine ⟨x ▸ (same_prime hp e).uniform_pow pd prim,
    fun i hi => (same_down hp e hi).uniform_pow pd prim,?_,derivative_formula hp e prim,
    (derivative_power hp e).uniform_pow pd prim⟩
  intro i hi
  apply Subtype.ext
  rw [atRoot_val,upper_eval hp prim e hi]
  simp

end Factors

end
end Shortest.Frequency
