import LeastLength.Complete

namespace LeastLength
open Finset

/-! The integer search uses b = 1,...,k, not just an unspecified
asymptotic cutoff. -/

variable {k b : ℕ}

theorem empty_at (k : ℕ) : basket k (2 ^ k) = ∅ := by
  ext r
  have hn : r ∉ (∅ : Finset Row) := by simp
  simp only [hn, iff_false]
  intro hr
  have a := (mem_filter.mp hr).2
  have d := Nat.pow_le_pow_left (basket_valid hr).pow_ph k
  rw [← pow_mul, mul_comm, pow_mul] at d
  exact not_lt_of_ge d a

theorem search_exists (hk : 0 < k) :
    ∃ b : ℕ, 0 < b ∧ forced k (2^b) ≤ 2^b := by
  refine ⟨k,hk,?_⟩
  rw [forced, empty_at, factors, prod_empty]
  exact Nat.one_le_pow _ _ (by decide)

def first (hk : 0 < k) := Nat.find (search_exists hk)

theorem first_bounds (hk : 0 < k) : 0 < first hk ∧ first hk ≤ k := by
  refine ⟨(Nat.find_spec (search_exists hk)).1,Nat.find_min' (search_exists hk) ⟨hk,?_⟩⟩
  rw [forced, empty_at, factors, prod_empty]
  exact Nat.one_le_pow _ _ (by decide)

theorem bracket (hk : 0 < k) :
    (2:ℝ) ^ (first hk - 1) < lower k ∧ lower k ≤ (2:ℝ) ^ first hk := by
  have hp := (first_bounds hk).1
  have test (b : ℕ) (hb : 0 < b) :
      lower k ≤ (2 : ℝ)^b ↔ forced k (2^b) ≤ 2^b := by
    have d : 1 < (2:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using lower_test hk d
  refine ⟨?_,(test _ hp).mpr (Nat.find_spec (search_exists hk)).2⟩
  by_cases a : first hk = 1
  · rw [a, Nat.sub_self, pow_zero]
    exact Real.one_lt_exp_iff.mpr (mu_pos hk)
  apply lt_of_not_ge
  intro bad
  have pb : 0 < first hk - 1 := by omega
  have impossible : first hk ≤ first hk - 1 :=
    Nat.find_min' (search_exists hk) ⟨pb,(test _ pb).mp bad⟩
  omega

theorem integer_bracket (hk : 0 < k) :
    ∃ b : ℕ, 0 < b ∧ b ≤ k ∧ forced k (2^b) ≤ 2^b ∧
      (∀ j, 0 < j → j < b → 2^j < forced k (2^j)) ∧
      (2:ℝ) ^ (b - 1) < lower k ∧ lower k ≤ (2:ℝ)^b := by
  obtain ⟨l,u⟩ := first_bounds hk
  refine ⟨first hk,l,u,(Nat.find_spec (search_exists hk)).2,?_,bracket hk⟩
  intro j hj a
  exact lt_of_not_ge fun bad => Nat.find_min (search_exists hk) a ⟨hj,bad⟩

end LeastLength
