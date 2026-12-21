import Sw.HeightForm
import Sw.ChainJet

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

/-- Association at the specified cyclotomic factor over the integers. -/
def Same (d : ℕ) (A B : ℤ[X]) : Prop := LocalDiv d A B ∧ LocalDiv d B A

theorem Same.refl (d : ℕ) (A : ℤ[X]) : Same d A A := ⟨.refl _ _,.refl _ _⟩

theorem Same.symm (h : Same d A B) : Same d B A := ⟨h.2,h.1⟩

theorem Same.trans (h : Same d A B) (v : Same d B F) : Same d A F :=
  ⟨h.1.trans v.1,v.2.trans h.2⟩

theorem Same.mul (h : Same d A B) (v : Same d F G) : Same d (A*F) (B*G) :=
  ⟨h.1.mul v.1,h.2.mul v.2⟩

theorem Same.power (h : Same d A B) (k : ℕ) : Same d (A^k) (B^k) :=
  ⟨h.1.pow k,h.2.pow k⟩

theorem Same.remove (h : Same d (F*A) (F*B)) (pd : 0 < d) (live : ¬ phi d ∣ F) :
    Same d A B :=
  ⟨h.1.cancel pd live,h.2.cancel pd live⟩

theorem Same.of_eval (pd : 0 < d) (prim : IsPrimitiveRoot ζ d)
    (e : aeval ζ A = aeval ζ B) : Same d A B := by
  constructor <;> refine ⟨1,?_⟩ <;> rw [point pd prim,mul_one,map_sub,sub_eq_zero] <;> first | exact e | exact e.symm

theorem same_prime (hp : Nat.Prime p) (e : d=p^(j+1)) :
    Same d (C (p:ℤ)) ((X-1)^d.totient) :=
  ⟨phi_up hp e,phi_down hp e⟩

theorem same_down (hp : Nat.Prime p) (e : d=p^(j+1)) (l : i < j) :
    Same d (phi (p^(i+1))) ((X-1)^(p^(i+1)).totient) :=
  ⟨lower_phi_inv hp e l,lower_phi hp e l⟩

end Factors

end
end Shortest.Frequency
