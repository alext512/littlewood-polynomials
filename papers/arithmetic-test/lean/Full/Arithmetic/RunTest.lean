import Arithmetic.DenseSearch
import Arithmetic.DenseOrders

/-! An executable version of the finite tests. All real comparisons and
all quantification over real words are eliminated before execution. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {m n k u v : ℕ} {a : ℝ} {r : Bool} {c : ℚ}

def fourth (m : ℕ) : ℕ :=
  let s := (range (m+1)).filter (fun h => Nat.log 2 m ≤ h^4)
  s.min' (show s.Nonempty from ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.log_le_self _ _).trans (Nat.le_pow (by decide))⟩⟩)

def epsilon (m : ℕ) : ℚ := 1/(16*(fourth m:ℚ))
def allowance (m : ℕ) : ℚ := (2:ℚ)^⌈(m:ℚ)*(-1+epsilon m+epsilon m)⌉

def runList (m n k : ℕ) (r : Bool) (s : Finset ℕ) (c : ℚ) : Bool :=
  decide (0 < k ∧ k < n ∧ (k-1)*Nat.log 2 m < 2*m^2) &&
    classes n r (orderVec m k s) (retainedVec s) c

def runTest (m n k : ℕ) (r : Bool) (u v : ℕ) (c : ℚ) : Bool :=
  decide (n % 2 = 0) && runList m n k r (candidates m k u v) c

def fullTest (m n k : ℕ) (r inner : Bool) : Bool :=
  runTest m n k r 1 (16*fourth m) (if inner then 1-allowance m else 1)

theorem fourth_eq (m : ℕ) : fourth m = height m := by
  let s := (range (m+1)).filter (fun h => Nat.log 2 m ≤ h^4)
  have he : s.Nonempty := ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.log_le_self _ _).trans (Nat.le_pow (by decide))⟩⟩
  have hh : height m ≤ m :=
    (height_le_iff m m).mpr ((Nat.log_le_self _ _).trans (Nat.le_pow (by decide)))
  exact le_antisymm (s.min'_le _ (mem_filter.mpr ⟨mem_range.mpr (by omega),
    (height_le_iff m _).mp le_rfl⟩)) ((height_le_iff m _).mpr (mem_filter.mp (s.min'_mem he)).2)

theorem orderFromList_monic (m k : ℕ) (s : Finset ℕ) : (orderFromList m k s).Monic := by
  have hx : (X-1:ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  exact (hx.pow k).mul (monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _)

theorem runList_iff {s : Finset ℕ} (hs : ∀ d ∈ s, IsPrimePow d) :
    runList m n k r s c = true ↔ testList m n k r s c = true := by
  rw [runList,testList,Bool.and_eq_true,Bool.and_eq_true,
    classes_iff (orderVec_spec hs m k) (retainedVec_spec hs)
      (orderFromList_monic _ _ _) (list_monic _)]
  rfl

theorem runTest_iff (hm : 2 ≤ m) (hn : InBlock m n) (hu : 0 < u) (hv : 0 < v)
    (ha : Allowed m ((u:ℝ)/v)) (hc : c ≤ 1) :
    runTest m n k r u v c = true ↔ Box m n k r ((u:ℝ)/v) (c:ℝ) := by
  rw [runTest,Bool.and_eq_true,decide_eq_true_iff,runList_iff (fun _ hd => candidates_power hd),
    candidates_eq,rational_test hm hn hu hv ha hc]
  exact and_iff_right_of_imp fun ⟨_,h⟩ => Nat.even_iff.mp h.even

theorem allowance_eq (m : ℕ) : allowance m = rationalMargin m (rationalEps m) := by
  simp only [allowance,epsilon,rationalMargin,rationalEps,integerRoot_eq,fourth_eq]

theorem fullTest_iff (hm : 2 ≤ m) (hn : InBlock m n) (inner : Bool) :
    fullTest m n k r inner = true ↔ fullCheck m n k r inner = true := by
  rw [fullTest,runTest,Bool.and_eq_true,decide_eq_true_iff,
    runList_iff (fun _ hd => candidates_power hd),candidates_eq,allowance_eq,
    show fourth m = integerRoot m by rw [integerRoot_eq,fourth_eq]]
  change _ ∧ fullCheck m n k r inner = true ↔ _
  refine and_iff_right_of_imp ?_
  cases inner
  · rw [outer_check hm hn]
    exact fun ⟨_,h⟩ => Nat.even_iff.mp h.even
  · rw [inner_check hm hn]
    exact fun ⟨_,h⟩ => Nat.even_iff.mp h.even

theorem outer (hm : 2 ≤ m) (hn : InBlock m n) :
    fullTest m n k r false = true ↔ Outer m n k r :=
  (fullTest_iff hm hn false).trans (outer_check hm hn)

theorem inner (hm : 2 ≤ m) (hn : InBlock m n) :
    fullTest m n k r true = true ↔ Inner m n k r :=
  (fullTest_iff hm hn true).trans (inner_check hm hn)

end Arithmetic.Machine
