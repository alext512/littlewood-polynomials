import LocalXII.RootTest
import LocalXII.AdviceSize

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open scoped Classical
variable {n k i s t : ℕ}

def high (u : ℕ) (p : ℕ → Prop) : ℕ :=
  ((range (u+1)).filter p).sup id

theorem high_exact {m u : ℕ} {p : ℕ → Prop} (ht : m ≤ u)
    (pm : p m) (hs : ∀ j ≤ u, p j → j ≤ m) : high u p = m := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j h
    obtain ⟨le,t⟩ := mem_filter.mp h
    exact hs j (Nat.le_of_lt_succ (mem_range.mp le)) t
  · exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),pm⟩)

def lastTwo (n : ℕ) := 2 ^ high (digits n) (fun j => 2^j ∣ n)

theorem lastTwo_eq (hn : 0 < n) : lastTwo n = T n := by
  have he : 2^n.factorization 2 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have le : n.factorization 2 ≤ Nat.log 2 (2*n) :=
    Nat.le_log_of_pow_le (by decide)
      ((Nat.le_of_dvd hn he).trans (by omega))
  unfold lastTwo T
  congr 1
  apply high_exact (Nat.le_succ_of_le le) he
  intro j _ hj
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hj

def lastCut (n k : ℕ) :=
  high k fun j => ∀ t ∈ Ico 1 j, spend t ≤ lastTwo n - 1 - k

theorem lastCut_eq (hn : 0 < n) : lastCut n k = min (r n k) k := by
  unfold lastCut
  rw [lastTwo_eq hn]
  exact high_exact (min_le_right _ _) ((cut_decided n k _).mp le_rfl).2
    (fun j h s => (cut_decided n k j).mpr ⟨h,s⟩)

theorem rootCost_le (k : ℕ) : rootCost k ≤ 2*k := by
  rw [floor_decided]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]

def lastRoot (k : ℕ) := high (2*k) (fun j => j = 0 ∨ (j-1)^2 < 4*k)

theorem lastRoot_eq (k : ℕ) : lastRoot k = rootCost k := by
  apply high_exact (rootCost_le k)
  · by_cases eq : rootCost k = 0
    · exact .inl eq
    · exact .inr (lt_of_not_ge (fun h => by
        have := (floor_decided k _).mpr h
        omega))
  · rintro j _ (rfl | h)
    · exact Nat.zero_le _
    · have := lt_of_not_ge (mt (floor_decided k _).mp (not_le_of_gt h))
      omega

end Spec

end
end LocalXII
