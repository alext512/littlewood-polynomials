import Sw.FlipSlot
import Sw.MainCycle

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

open Sieve
set_option exponentiation.threshold 6000000

def atFour (r : ℕ) : Word :=
  if (-1:ℤ)^r=1 then Block14.plus else Block14.minus

theorem atFour_pass (r : ℕ) :
    Block14.Pass 6 5 (atFour r) ∧ Block14.Reflects 6 ((-1)^r) (atFour r) := by
  unfold atFour
  rcases Reflection.sign_cases r with h|h
  · rw [h,if_pos rfl]
    exact Block14.four_plus
  · rw [h,if_neg (by decide : (-1:ℤ) ≠ 1)]
    exact Block14.four_minus

def fourList (r : ℕ) : Word := tiles 29791 (rot 6 (atFour r))
def fourLead (r : ℕ) := C ((frame31.P:ℤ)^1151147)*poly frame31.Q (fourList r)

theorem four_position {B : ℕ} (a : Window B) :
    (4*B)%1847042 = 29791*56 := by
  have := a.position
  omega

theorem four_bound (r i : ℕ) : |fourList r i| ≤ 5 :=
  ((atFour_pass r).1.1.1 ((i/29791+6)%31) (by omega)).1

theorem four_input (r : ℕ) : Input 31 29791 14 29790 (fourList r) := by
  apply uniform_input (by decide) (a:=2) rfl (by decide)
  · rw [rot_sum]
    exact (atFour_pass r).1.2
  · exact Low.rotate (atFour_pass r).1.1.2 6 (by decide)

theorem four_parity (r : ℕ) (e : n%1847042 = 29791*56) :
    ∀ i < 923521, fourList r i%2 = (Rays.size n 923521 i:ℤ)%2 := by
  apply uniform_parity e
  intro i hi
  change atFour r ((i+6)%31)%2 = _
  rw [((atFour_pass r).1.1.1 _ (by omega)).2]
  unfold raw
  split_ifs <;> omega

theorem four_flip (r : ℕ) (e : n%1847042 = 29791*56) :
    ∀ i < 923521, fourList r ((n-1-i)%923521) = (-1:ℤ)^r * fourList r i := by
  intro i hi
  have g : ((n-1-i)%923521/29791+6)%31 = Block14.mate 6 ((i/29791+6)%31) := by
    unfold Block14.mate
    omega
  unfold fourList tiles rot
  rw [g]
  exact (atFour_pass r).2 _ (by omega)


theorem four_apply (u : r ≤ 1028812403774)
    (ok : Allowed frame31 n r) (res : n%1847042 = 29791*56) :
    Admitted frame31 n r (fourLead r) := by
  have b : Input frame31.P (frame31.P^frame31.m) 14 29790 (fourList r) :=
    four_input r
  have c : ∀ i < frame31.Q, fourList r i%2 = (Rays.size n frame31.Q i:ℤ)%2 :=
    four_parity r res
  exact Input.admit (s:=frame31) (a:=1151147) b
    (by decide) (by decide) (by decide) c (leading_cost _ u) ok

theorem four_admitted (p : 0 < r) (u : r ≤ 1028812403774) :
    Admitted frame31 (4*large) r (fourLead r) :=
  four_apply u (allow31 p (u.trans (by decide)) (dvd_mul_left large 4)
    (Nat.mul_pos (by decide) large_window.positive)) (four_position large_window)

end
end Shortest.Frequency
