import Obstruction.Shift

namespace Obstruction
open Finset

/-! The nine reflected pairs already exclude symmetry before using
the finite search. -/

variable {n s r : ℕ} {u : Word}

theorem pairs (u : Word) :
    ∑ i ∈ range 18, u i = ∑ j ∈ range 9, (u j + u (17-j)) := by
  rw [sum_add_distrib, show 18 = 9+9 by decide, sum_range_add]
  congr 1
  apply sum_bij (fun i _ => 8-i)
  · intro i _
    exact mem_range.mpr (by omega)
  · intro i hi j hj e
    rw [mem_range] at hi hj
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨8-j,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_range] at hi
    rw [show 17-(8-i)=9+i by omega]

theorem Pattern.no_pairs (h : Pattern u r) (eq : ∀ i < 9, u (17-i) = u i) : False := by
  have bal := h.balance
  rw [pairs] at bal
  have sum : ∑ i ∈ range 9, (u i + u (17-i)) = 2 * ∑ i ∈ range 9, u i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [eq i (mem_range.mp hi),two_mul]
  rw [sum] at bal
  have odd : (2:ℤ) ∣ ∑ i ∈ range 9, (u i-1) := by
    apply dvd_sum
    intro i hi
    rw [mem_range] at hi
    rcases h.signs i (by omega) with e|e <;> rw [e] <;> decide
  rw [sum_sub_distrib] at odd
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at odd
  omega

theorem prime29 : Nat.Prime 29 := by decide
theorem odd29 : Odd (29:ℕ) := ⟨14,rfl⟩

theorem read_order (h : Layout n s) (sig : Signs n u) (o : Order n u (28*s+r))
    (hr : 0 < r) (le : r ≤ 29) :
    ∃ z, Reads 29 n s u z ∧ Allowed 29 n s r z ∧ Pattern (readBlock n z) r := by
  obtain ⟨z,d,a⟩ := necessary (s := s) prime29 odd29 hr le sig o
  exact ⟨z,d,a,projection h a⟩

theorem asymmetric (h : Layout n s) (sig : Signs n u) (o : Order n u (28*s+1)) :
    ¬Symmetric n u := by
  intro symm
  obtain ⟨z,d,_,a⟩ := read_order h sig o (by decide) (by decide)
  apply a.no_pairs
  intro i hi
  exact reads_mirror h d symm (show i < 18 by omega)

end Obstruction
