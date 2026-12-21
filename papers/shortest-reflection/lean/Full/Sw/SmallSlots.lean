import Sw.SmallJet

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays

def fst (F : ℤ[X]) (i : ℕ) := slot m i F - slot m (i+2*l) F
def snd (F : ℤ[X]) (i : ℕ) := slot m (i+l) F - slot m (i+2*l) F

theorem shift (hi : i < m) (F : ℤ[X]) :
    slot m i ((X^l-1)*F) = slot m ((i+2*l)%m) F - slot m i F := by
  rw [mul_comm, mul_sub,map_sub,mul_one]
  refine congrArg (fun a : ℤ => a - slot m i F) ?_
  induction F using Polynomial.induction_on' with
  | add a b ha hb => rw [add_mul,map_add,map_add,ha,hb]
  | monomial n a =>
    rw [monomial_mul_X_pow,read_one,read_one]
    simp only [show (n+l)%m = i ↔ n%m=(i+2*l)%m by unfold l m at *; omega]

theorem primitive :
    phi m ∣ F ↔ ∀ i < l, fst F i=0 ∧ snd F i=0 := by
  have ne : (X^l-1:ℤ[X]) ≠ 0 := by
    intro e
    simpa [l] using congrArg (Polynomial.eval (0:ℤ)) e
  have eq : (X^l-1)*phi m = X^m-1 := phi_factor (by decide : Nat.Prime 3) 6
  rw [← mul_dvd_mul_iff_left ne,eq,cycle_iff (by decide : 0 < m)]
  constructor
  · intro h i hi
    have a := h i (by unfold l m at *; omega)
    have b := h (i+l) (by unfold l m at *; omega)
    rw [shift (by unfold l m at *; omega),Nat.mod_eq_of_lt (by unfold l m at *; omega)] at a
    rw [shift (by unfold l m at *; omega),show (i+l+2*l)%m=i by unfold l m at *; omega] at b
    unfold fst snd
    omega
  intro h i hi
  rw [shift hi]
  have z := h (i%l) (Nat.mod_lt i (by decide))
  unfold fst snd at z
  rcases lt_or_ge i l with a|a
  · rw [Nat.mod_eq_of_lt a] at z
    rw [Nat.mod_eq_of_lt (by unfold m l at *; omega)]
    omega
  rcases lt_or_ge i (2*l) with b|b
  · rw [show i%l+l=i by unfold l m at *; omega] at z
    rw [show (i+2*l)%m=i%l by unfold l m at *; omega]
    omega
  rw [show i%l+2*l=i by unfold l m at *; omega] at z
  rw [show (i+2*l)%m=i%l+l by unfold l m at *; omega]
  omega

theorem same :
    phi m ∣ F-G ↔ ∀ i < l, fst F i=fst G i ∧ snd F i=snd G i := by
  rw [primitive]
  simp only [fst,snd,map_sub]
  exact ⟨fun h i hi => by specialize h i hi; omega,fun h i hi => by specialize h i hi; omega⟩

end Little

end
end Shortest.Frequency
