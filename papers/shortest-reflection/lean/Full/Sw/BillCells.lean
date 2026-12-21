import Sw.InsidePay

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


def ceiling (p i r t : ℕ) :=
  up r (p^i*(p-1)) + i*t + (i+1)*(t-1)

def upper (t : ℕ) : ℕ := if t ≤ 31 then (t-1).factorial else t^(t-1)

theorem upper_spec (t : ℕ) : (t-1).factorial ≤ upper t := by
  unfold upper
  split
  · exact le_rfl
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

def cell (p i r t u e x y l : ℕ) : Prop :=
  ceiling p i r t + e = t*u ∧
  l*(4*p^(i+1)*4^(t-1)*upper t)*y^t < x^t*p^e

instance : Decidable (cell p i r t u e x y l) := by unfold cell; infer_instance

def first (i e l : ℕ) := cell 3 i 168781723 (3^(7-i)) 38601 e 167 100 l
def second (i e : ℕ) := cell 31 i 1028812403774 (31^(3-i)) 1151151 e 1 1 100000000
def third (i e : ℕ) := cell 31 i 1028812880430 (31^(3-i)) 1151151 e 4 1 100000000

theorem six_cells :
    first 0 27339 1000000000 ∧ first 1 7656 1000000000 ∧ first 2 2068 1000000000 ∧
    first 3 530 1000000000 ∧ first 4 126 1000000000 ∧ first 5 28 299 := by
  unfold first
  decide +kernel

theorem low_cells :
    second 0 162858 ∧ second 1 3333 ∧ second 2 48 := by
  unfold second
  decide +kernel

theorem high_cells :
    third 0 146970 ∧ third 1 2820 ∧ third 2 31 := by
  unfold third
  decide +kernel

end Price

end
end Shortest.Frequency
