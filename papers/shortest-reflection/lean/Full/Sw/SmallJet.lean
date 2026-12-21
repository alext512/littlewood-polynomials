import Sw.SmallVal

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

def J : ℤ[X] := (1-X^l)*layer l 1

theorem layer_reduction :
    reduce 3 (layer l 1) = reduce 3 ((X-1)^(l-1)) := by
  have hn : reduce 3 (X-1) ≠ 0 := by
    simpa [reduce] using (X_sub_C_ne_zero (1:ZMod 3))
  apply mul_left_cancel₀ hn
  rw [←map_mul,←map_mul,←pow_succ',
      show l-1+1=3^6 by rfl,red_cycle (by decide : Nat.Prime 3)]
  have g : (X-1)*layer l 1 = X^l-1 := by simpa using layer_identity l 1
  rw [g]
  simp [reduce,l]

theorem reduced_jet : C (3:ℤ) ∣ -J-(X-1)^1457 := by
  change C ((3:ℕ):ℤ) ∣ -J-(X-1)^1457
  rw [←red_zero 3,map_sub,sub_eq_zero,J,←neg_mul,neg_sub,map_mul,layer_reduction]
  have z : reduce 3 (X^l-1) = reduce 3 ((X-1)^l) := by
    rw [show l=3^6 by rfl,red_cycle (by decide : Nat.Prime 3)]
    simp [reduce]
  rw [z,←map_mul,←pow_add]
  rfl

theorem jet : LocalDiv m R (C C₀ * J) := by
  have a := factor_lift (by decide : Nat.Prime 3) (show m=3^(6+1) by rfl)
    (show 1457 ≤ m.totient by rw [ter]; decide) reduced_jet
  exact normalized.1.trans ((LocalDiv.refl _ _).mul (a.right (by simp)))

def RH : ℤ[X] := R*phi q

theorem can_move (z : ℤ) (T : ℤ[X]) :
    LocalDiv m RH (C C₀ * (C (3*z)*J + C 9*T)) := by
  have a : LocalDiv m (phi q) (C (3:ℤ)) :=
    upper_phi (by decide : Nat.Prime 3) (show m=3^(6+1) by rfl) (by decide : 6 < 7)
  have f := (jet.mul a).right (dvd_mul_right _ (C z))
  have g := (coins.mul a).right (dvd_mul_right _ T)
  have u := f.add g
  rw [map_mul]
  have rearr (b c j t : ℤ[X]) :
      b*(C 3*c*j+C (9:ℤ)*t) = b*j*C 3*c + b*C 3*C 3*t := by
    norm_num
    ring
  rw [rearr]
  exact u

end Little

end
end Shortest.Frequency
