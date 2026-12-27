import LocalXII.ExampleOrder
import LocalXII.ExampleCol

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

def cell (j p : ℤ) := (j + p - j%2*p)/(2*p)

def snap (j p : ℤ) := j%2*p + 2*p*cell j p

theorem snap_one (j : ℤ) : snap j 1 = j := by
  unfold snap cell
  omega

theorem near (j : ℤ) (hp : 0 < p) : -p < snap j p - j ∧ snap j p - j ≤ p := by
  have e := Int.ediv_add_emod (j+p-j%2*p) (2*p)
  have f := Int.emod_nonneg (j+p-j%2*p) (by omega : 2*p ≠ 0)
  have g := Int.emod_lt_of_pos (j+p-j%2*p) (by omega : 0 < 2*p)
  unfold snap cell
  omega

def digit (j p : ℤ) := (snap j p - snap j (13*p)) / (2*p)

theorem jump (j : ℤ) (hp : 0 < p) :
    snap j p - snap j (13*p) = 2*p*digit j p ∧ |digit j p| ≤ 6 := by
  have f : 2*p ∣ snap j p - snap j (13*p) := by
    refine ⟨cell j p - 6*(j%2) - 13*cell j (13*p),?_⟩
    unfold snap
    ring
  have eq := (Int.mul_ediv_cancel' f).symm
  change _ = 2*p * digit j p at eq
  have h := near j hp
  have g := near j (show 0 < 13*p by omega)
  refine ⟨eq,?_⟩
  rw [abs_le]
  constructor
  · by_contra! e
    have le := mul_le_mul_of_nonneg_left (show digit j p ≤ -7 by omega) hp.le
    linarith
  · by_contra! e
    have le := mul_le_mul_of_nonneg_left (show 7 ≤ digit j p by omega) hp.le
    linarith

theorem narrow (hp : 0 < p) (lo : 0 ≤ j) (hi : j < 4*p) :
    0 ≤ cell j p ∧ cell j p ≤ 2 := by
  have s := near j hp
  have low := mul_nonneg (show 0 ≤ j%2 by omega) hp.le
  have high := mul_le_of_le_one_left hp.le (show j%2 ≤ 1 by omega)
  unfold snap at s
  constructor
  · by_contra! f
    have r := mul_le_mul_of_nonneg_left (show cell j p ≤ -1 by omega) hp.le
    linarith
  · by_contra! f
    have r := mul_le_mul_of_nonneg_left (show 3 ≤ cell j p by omega) hp.le
    linarith

end Tracks

end Demo

end
end LocalXII
