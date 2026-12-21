import Sw.ChainOrder

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

theorem slide (h : i+m < d) (A : ℤ[X]) :
    slot d (i+m) (A*X^m) = slot d i A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc,next_slot (i:=i+m) (q:=d) (by omega),ih (by omega)]

theorem move (hp : Nat.Prime p) (e : m=p^j) (eq : d=p*m) (hi : i+m < d)
    (div : phi d ∣ A) : slot d i A = slot d (i+m) A := by
  have g : (X^d-1:ℤ[X]) = (X^m-1)*phi d := by
    rw [eq,e,←pow_succ',phi_factor hp]
  have z : X^d-1 ∣ A*(X^m-1) := by
    rw [g,mul_comm A]
    exact mul_dvd_mul_left _ div
  have y := (cycle_iff (Nat.zero_lt_of_lt hi)).mp z _ hi
  rwa [mul_sub,mul_one,map_sub,slide hi,sub_eq_zero] at y

theorem node (_hp : 0 < m) (ha : a < m) (hi : i < p) : m*i+a < p*m := by
  have g := Nat.mul_le_mul_left m (show i+1 ≤ p from hi)
  rw [Nat.mul_succ,mul_comm m p] at g
  omega

theorem constant (hp : Nat.Prime p) (e : m=p^j) (ha : a < m) (hi : i < p)
    (div : phi (p*m) ∣ A) :
    slot (p*m) (m*i+a) A = slot (p*m) a A := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := node (Nat.zero_lt_of_lt ha) ha hi
    rw [Nat.mul_succ,Nat.add_right_comm] at h ⊢
    rw [←move hp e rfl h div]
    exact ih (by omega)

end Fibers

end
end Shortest.Frequency
