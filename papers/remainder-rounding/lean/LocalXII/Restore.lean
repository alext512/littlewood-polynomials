import LocalXII.Plane

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve
open scoped Classical
namespace Eliminate
variable {S : Sheet} {a p : Row} {x : Point} {r m : ℕ}
theorem projected (ok : Fits S r (m+1) x) :
    Fits (fun i => shrink m (select S r m) (S i)) r m x := by
  intro i hi
  have source := ok i hi
  rw [total,Finset.sum_range_succ,← total] at source
  by_cases zero : (S i).cell m = 0
  · rw [shrink_sum]
    simp only [shrink,zero,zero_mul,sub_zero]
    simpa [zero] using source
  let t := active S r m
  have avail : t.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,zero⟩⟩
  let j := t.min' avail
  have mem := mem_filter.mp (show j ∈ active S r m from t.min'_mem avail)
  have one : (S j).cell m = 1 :=
    (by decide : ∀ a : F, a ≠ 0 → a = 1) _ mem.2
  have key := ok j (mem_range.mp mem.1)
  rw [total,Finset.sum_range_succ,← total,one,mul_one] at key
  rw [select,dif_pos avail,shrink_sum]
  change total (S i) m x - (S i).cell m * total (S j) m x =
    (S i).rhs - (S i).cell m * (S j).rhs
  rw [← key,← source]
  ring

theorem solve_correct (ok : Fits S r m x) : Fits S r m (solve r m S) := by
  induction m generalizing S with
  | zero =>
    intro i hi
    simpa [total] using ok i hi
  | succ m ih =>
    intro i hi
    rw [solve,restore]
    exact ih (projected ok) i hi

def steps (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => steps r m + (r + 2*r*(m+1) + 2*m+1)

theorem steps_le (r m : ℕ) :
    steps r m ≤ m*(r + 2*r*(m+1) + 2*m+1) := by
  induction m with
  | zero => simp [steps]
  | succ m ih =>
    rw [steps,Nat.succ_mul (m) (r+_+_+1)]
    apply Nat.add_le_add (ih.trans (Nat.mul_le_mul_left m _)) <;>
      simp only [Nat.mul_succ] <;> omega

end Eliminate

end Direct

end
end LocalXII
