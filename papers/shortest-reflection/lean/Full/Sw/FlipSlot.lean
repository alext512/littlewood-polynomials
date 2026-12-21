import Sw.EvenOpen

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

open Rays

theorem flip_index (hi : i < q) (hj : a ≤ n) (le : q ≤ n+1) :
    (n-a)%q=i ↔ a%q=(n-i)%q := by
  have bi : i ≤ n := by omega
  conv_lhs => rhs; rw [← Nat.mod_eq_of_lt hi]
  have x : n-a ≡ i [MOD q] ↔ a ≡ n-i [MOD q] := by
    constructor
    · intro g
      apply Nat.ModEq.add_left_cancel' i
      rw [Nat.add_sub_of_le bi,add_comm]
      have h := g.symm.add_left a
      rwa [Nat.add_sub_of_le hj] at h
    · intro g
      apply Nat.ModEq.add_right_cancel' a
      rw [Nat.sub_add_cancel hj]
      have h := g.symm.add_left i
      rw [Nat.add_sub_of_le bi,add_comm i] at h
      rwa [add_comm]
  exact x

theorem sum_flip {ι : Type} (P : ι → ℤ[X]) (I : Finset ι) (n : ℕ) :
    reflect n (∑ i ∈ I, P i) = ∑ i ∈ I, reflect n (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,reflect_zero]
  | @insert i I ne h => rw [sum_insert ne,sum_insert ne,reflect_add,h]

theorem flip_slot (z : Word) (hi : i < q) (l : q ≤ n+1) :
    slot q i (reflect n (poly q z)) = z ((n-i)%q) := by
  simp only [poly,Obstruction.polynomial,sum_flip,map_sum,reflect_C_mul_X_pow,read_term]
  have b (j : ℕ) (u : j < q) : revAt n j%q = i ↔ j=(n-i)%q := by
    rw [revAt_le (by omega : j ≤ n), flip_index hi (by omega) l,Nat.mod_eq_of_lt u]
  rw [sum_eq_single_of_mem ((n-i)%q) (mem_range.mpr (Nat.mod_lt _ (by omega)))]
  · rw [if_pos ((b _ (Nat.mod_lt _ (by omega))).mpr rfl)]
  · intro j hj ne
    rw [if_neg (fun x => ne ((b _ (mem_range.mp hj)).mp x))]

theorem tiles_flip (z : Word) (c : ℤ) (p : 0 < q) (l : q ≤ n)
    (h : ∀ i < q, z ((n-1-i)%q) = (-1:ℤ)^r*z i) :
    SymCycle n r q (C c * poly q z) := by
  constructor
  · have g : (poly q z).natDegree < n := (poly_len p).trans_le l
    exact natDegree_mul_le.trans_lt (by rwa [natDegree_C,zero_add])
  rw [cycle_iff p]
  intro i hi
  rw [map_sub,scalar_slot,direct_slot _ hi,flipAt,scalar_slot,reflect_C_mul,scalar_slot,
    flip_slot _ hi (by omega),h i hi]
  rcases Reflection.sign_cases r with a|a <;> rw [a] <;> ring

end
end Shortest.Frequency
