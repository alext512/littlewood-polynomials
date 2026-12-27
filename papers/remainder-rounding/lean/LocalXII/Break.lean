import Arithmetic.Divisors

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {g u n k e : ℕ}

def T (n : ℕ) := 2 ^ n.factorization 2

def dyads (u : ℕ) := (Icc 1 u).filter fun g => IsPrimePow (2*g)

def spend (u : ℕ) := ∑ g ∈ dyads u, g * (u/g)

theorem mem_dyads : g ∈ dyads u ↔ 0 < g ∧ g ≤ u ∧ IsPrimePow (2*g) := by
  simp only [dyads,mem_filter,mem_Icc,and_assoc]
  rfl

theorem spend_ge (u : ℕ) : u ≤ spend u := by
  rcases Nat.eq_zero_or_pos u with h|h
  · exact h ▸ Nat.zero_le _
  have one : 1 ∈ dyads u :=
    mem_dyads.mpr ⟨by decide,h,by simpa using Nat.prime_two.isPrimePow⟩
  simpa only [one_mul,Nat.div_one] using
    (single_le_sum (f:=fun g => g * (u/g)) (fun _ _ => Nat.zero_le _) one)

theorem has_break (e : ℕ) : ∃ u, 1 ≤ u ∧ e < spend u :=
  ⟨e+1, Nat.succ_pos _, lt_of_lt_of_le (Nat.lt_succ_self e) (spend_ge _)⟩

def cut (e : ℕ) := Nat.find (has_break e)

theorem cut_pos (e : ℕ) : 0 < cut e := (Nat.find_spec (has_break e)).1

theorem cut_break (e : ℕ) : e < spend (cut e) := (Nat.find_spec (has_break e)).2

theorem cut_first (lt : u < cut e) : spend u ≤ e := by
  by_cases z : u = 0
  · simp [spend,dyads,z]
  exact le_of_not_gt fun h => not_le.mpr lt (Nat.find_min' (has_break e) ⟨by omega,h⟩)

def r (n k : ℕ) := cut (T n - 1 - k)

theorem r_pos (n k : ℕ) : 0 < r n k := cut_pos _

def logTwoRate (k r : ℕ) : ℝ := k * Real.log 2 / r

def logRates (n k : ℕ) : Set ℝ :=
  insert (logTwoRate k (r n k)) {a | ∃ s : ℕ,
    IsPrimePow s ∧ ¬2 ∣ s ∧ ¬s ∣ n ∧ a = score k s}

def logB (n k : ℕ) := sSup (logRates n k)

def B (n k : ℕ) := Real.exp (logB n k)

end Spec

end
end LocalXII
