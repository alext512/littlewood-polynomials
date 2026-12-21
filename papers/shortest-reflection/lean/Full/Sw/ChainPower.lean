import Sw.ChainAssoc

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

theorem same_power (hp : Nat.Prime p) (e : d=p^(j+1)) (l : i ≤ j) :
    Same d (X^(p^i)-1) ((X-1)^(p^i)) := by
  refine ⟨?_,lower_delta hp e l⟩
  have t : d=p*(p^j) := by rw [e,pow_succ']
  have a : LocalDiv d (X^(p^i)-1) (C (p:ℤ)) := by
    rw [t]
    apply LocalDiv.trans _ (difference_cost hp rfl)
    exact .of_dvd _ (delta_dvd (pow_dvd_pow _ l))
  have b := (LocalDiv.refl d (X^(p^i)-1)).sub (a.right (delta_mod hp i))
  rwa [sub_sub_cancel] at b

theorem upper_eval (hp : Nat.Prime p) (prim : IsPrimitiveRoot ζ d)
    (e : d=p^(j+1)) (l : j < i) :
    aeval ζ (phi (p^(i+1))) = (p:ℂ) := by
  have eq := (prim.pow_eq_one_iff_dvd (p^i)).mpr (by rw [e]; exact pow_dvd_pow _ l)
  rw [phi_layer hp,layer,map_sum]
  simp [map_pow,aeval_X,pow_mul,eq]

theorem same_up (hp : Nat.Prime p) (e : d=p^(j+1)) (l : j < i) :
    Same d (phi (p^(i+1))) (C (p:ℤ)) := by
  have pd : 0 < d := by rw [e]; exact pow_pos hp.pos _
  have z := Complex.isPrimitiveRoot_exp d pd.ne'
  exact .of_eval pd z (by rw [upper_eval hp z e l,aeval_C]; simp)

end Factors

end
end Shortest.Frequency
