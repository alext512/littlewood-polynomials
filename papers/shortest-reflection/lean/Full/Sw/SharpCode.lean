import Sw.Trim
import Sw.Cycle

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Short
open Symmetry Rays
variable {N k q m n L r x t : ℕ} {u : ℕ → ℤ} {A : ℤ[X]}

/-- Width of an encoded list, in bits. -/
def bits (m k q : ℕ) := m*k*(k+1)/2 + m*q

abbrev Words (m k q : ℕ) :=
  ((i : Fin k) → Fin (2^(m*(i.val+1)))) × (Fin q → Fin (2^m))

theorem sum_count (m k : ℕ) :
    ∑ i : Fin k, m*(i.val+1) = m*k*(k+1)/2 := by
  have a : ∑ i : Fin k, m*(i.val+1) = ∑ i ∈ range k, m*(i+1) :=
    Fin.sum_univ_eq_sum_range (fun i => m*(i+1)) k
  rw [a]
  clear a
  have z : (∑ i ∈ range k, m*(i+1))*2 = m*k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_mul,ih]
      ring
  exact (by rw [←z,Nat.mul_div_cancel _ (by decide : 0 < 2)])

theorem words_count (m k q : ℕ) : Fintype.card (Words m k q) = 2^bits m k q := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum,sum_count,bits,pow_add,pow_mul 2 m q]

def block (u : Colour N) (q t : ℕ) :=
  ∑ i ∈ range N, if i % q = t then bit u i else 0

theorem block_le (u : Colour N) (q t : ℕ) : block u q t ≤ N := by
  have b : block u q t ≤ ∑ _ ∈ range N, 1 := by
    refine sum_le_sum fun i _ => ?_
    split
    · exact bit_small u i
    exact Nat.zero_le _
  simpa using b

def encode (k q : ℕ) (p : 0 < N) (b : N < 2^m) (u : Colour N) : Words m k q :=
  ⟨fun i => ⟨readRow u i,lt_of_le_of_lt (read_bound u p (k:=i.val+1) ⟨i.val,by omega⟩)
    (by rw [pow_mul]; exact Nat.pow_lt_pow_left b (by omega))⟩,
   fun i => ⟨block u q i,lt_of_le_of_lt (block_le u _ _) b⟩⟩

end Short

end
end Shortest.Frequency
