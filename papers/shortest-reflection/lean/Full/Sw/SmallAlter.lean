import Sw.SmallThue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

open Reflection
variable {n d r k i : ℕ} {u f g : Word} {F : ℤ[X]} {a : ℤ}

def part (d : ℕ) (u : Word) (i : ℕ) : ℤ := if i < d then u i else 0
def tip (r : ℕ) : ℤ := if Odd r then -1 else 0
def alter (n d r : ℕ) (u f : Word) (i : ℕ) :=
  f i - 2*(part d u i + tip r * part d u (turn n i))

theorem prefix_sum (h : d ≤ n) (u : Word) (i : ℕ) :
    ∑ j ∈ range n, part d u j * (j:ℤ)^i = moment d u i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add,moment]
  have z : ∑ j ∈ range k, part d u (d+j) * (↑(d+j:ℕ):ℤ)^i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [part,if_neg (by omega : ¬d+j<d),zero_mul]
  rw [z,add_zero]
  exact sum_congr rfl fun j hj => by rw [part,if_pos (mem_range.mp hj)]

theorem suffix_sum (h : d ≤ n) (u : Word) (i : ℕ) :
    ∑ j ∈ range n, part d u (turn n j) * (j:ℤ)^i = moved d u ((n:ℤ)-1) i := by
  rw [←sum_range_reflect]
  trans ∑ j ∈ range n, part d u j * ((n:ℤ)-1-j)^i
  · refine sum_congr rfl fun j hj => ?_
    change part d u (turn n (turn n j))*(turn n j:ℤ)^i = _
    rw [turn_turn (mem_range.mp hj),cast_turn (mem_range.mp hj)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add,moved]
  have z : ∑ j ∈ range k, part d u (d+j) * ((↑(d+k:ℕ):ℤ)-1-↑(d+j:ℕ))^i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [part,if_neg (by omega : ¬d+j<d),zero_mul]
  rw [z,add_zero]
  exact sum_congr rfl fun j hj => by rw [part,if_pos (mem_range.mp hj)]

theorem altered_value (h : d ≤ n) (o : Vanishes n (r+1) f) (z : Vanishes d r u)
    (hi : i ≤ r) :
    moment n (alter n d r u f) i = -2*((1+tip r*(-1)^i)*moment d u i) := by
  have b : moment n (alter n d r u f) i =
      moment n f i - 2*(moment d u i + tip r*moved d u ((n:ℤ)-1) i) := by
    rw [←prefix_sum h u,←suffix_sum h u]
    unfold moment alter
    simp_rw [sub_mul,mul_assoc,add_mul,mul_assoc]
    rw [sum_sub_distrib,←mul_sum,sum_add_distrib,←mul_sum]
  rw [b,o i (by omega),z.move hi]
  ring

theorem altered_exact (h : d ≤ n) (o : Vanishes n (r+1) f) (z : Exact d r u) :
    Exact n r (alter n d r u f) := by
  constructor
  · intro j hj
    rw [altered_value h o z.1 hj.le,z.1 _ hj,mul_zero,mul_zero]
  rw [altered_value h o z.1 le_rfl]
  refine mul_ne_zero (by decide) (mul_ne_zero ?_ z.2)
  by_cases a : Odd r
  · rw [tip,if_pos a,a.neg_one_pow]; decide
  rw [tip,if_neg a,zero_mul,add_zero]
  decide

end Little

end
end Shortest.Frequency
