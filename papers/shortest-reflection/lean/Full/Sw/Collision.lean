import Sw.Target
import Mathlib.Data.Fintype.Pi

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

abbrev Colour (N : ℕ) := Fin N → Fin 2

def bit {N : ℕ} (u : Colour N) (i : ℕ) : ℕ := if hi : i < N then (u ⟨i,hi⟩).val else 0
def readRow {N : ℕ} (u : Colour N) (s : ℕ) := ∑ i ∈ range N, bit u i * i^s

variable {N k m : ℕ}

theorem bit_small (u : Colour N) (i : ℕ) : bit u i ≤ 1 := by
  unfold bit
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · decide

theorem read_bound (u : Colour N) (p : 0 < N) (t : Fin k) : readRow u t ≤ N^k := by
  calc
    _ ≤ ∑ _ ∈ range N, N^(t:ℕ) := by
      exact sum_le_sum fun i hi => (Nat.mul_le_mul (bit_small _ _)
        (Nat.pow_le_pow_left (mem_range.mp hi).le t.val)).trans (one_mul _).le
    _ = N^(t.val+1) := by rw [sum_const,card_range,smul_eq_mul,pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right p t.isLt

def diffWord (u v : Colour N) (i : ℕ) : ℤ := bit u i - (bit v i:ℤ)

theorem collide (eq : N = 2^m) (small : (m*k+1)*k < N) :
    ∃ f : ℕ → ℤ, (∀ i, -1 ≤ f i ∧ f i ≤ 1) ∧ (∃ i < N, f i ≠ 0) ∧
      Obstruction.Order N f k := by
  have p : 0 < N := by rw [eq]; positivity
  let encode : Colour N → Fin k → Fin (N^k+1) :=
    fun u t => ⟨readRow u t,Nat.lt_succ_of_le (read_bound u p t)⟩
  have count : Fintype.card (Fin k → Fin (N^k+1)) < Fintype.card (Colour N) := by
    simp only [Colour,Fintype.card_fun,Fintype.card_fin]
    have h : N^k+1 ≤ 2^(m*k+1) := by rw [pow_succ,pow_mul,←eq]; have := pow_pos p k; omega
    exact (Nat.pow_le_pow_left h k).trans_lt (by
      rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) small)
  have no : ¬ Function.Injective encode := fun h =>
    (not_le_of_gt count) (Fintype.card_le_of_injective encode h)
  simp only [Function.Injective,not_forall,Classical.not_imp] at no
  obtain ⟨u,v,balance,ne⟩ := no
  refine ⟨diffWord u v,fun i => ?_,?_,?_⟩
  · unfold diffWord
    have := bit_small u i
    have := bit_small v i
    omega
  · by_contra! h
    apply ne
    funext i
    apply Fin.ext
    have a := h i i.isLt
    simpa [diffWord,bit,i.isLt,sub_eq_zero] using a
  · intro j hj
    have e : readRow u j = readRow v j := congrArg Fin.val (congrFun balance ⟨j,hj⟩)
    have h := congrArg (Nat.cast : ℕ → ℤ) e
    simpa only [Obstruction.moment,diffWord,sub_mul,sum_sub_distrib,sub_eq_zero,
      readRow,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using h

end
end Shortest.Frequency
