import Block14.Positive
import Block14.Exhibits
import Block14.Cover

open Finset
namespace Block14

def Same (x y : Word) : Prop := ∀ i < 31, x i = y i

theorem same_tot {x y : Word} (h : Same x y) : tot x 31 = tot y 31 := by
  rw [tot_eq,tot_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem either_bit {u v n : ℕ} (a : ((2^u ||| 2^v) : ℕ).testBit n = true) :
    u = n ∨ v = n := by
  simpa only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] using a

/-- Classification with the integer sum requirement temporarily removed. -/
theorem plus_only {z : Word} (h : Modular 20 4 z) (s : Reflects 20 1 z) :
    Same z low ∨ Same z high := by
  have f : Frame 20 4 9 := ⟨.inr rfl,by decide,by decide⟩
  have bit := survives f h (.inr s) positive_valid
  rw [positive_mask] at bit
  have cv : cover 20 9 positive = true := by decide +kernel
  rcases either_bit bit with a|a
  · have key : code 4 low 9 = 148480 := by decide +kernel
    exact .inl (code_determines f positive_valid cv h s low_case.1 low_case.2.1
      (key.trans a).symm)
  · have key : code 4 high 9 = 113663 := by decide +kernel
    exact .inr (code_determines f positive_valid cv h s high_case.1 high_case.2.1
      (key.trans a).symm)

theorem imbalance {z : Word} (h : Modular 20 4 z) (s : Reflects 20 1 z) :
    (∑ i ∈ range 31, z i) = -62 ∨ (∑ i ∈ range 31, z i) = 62 := by
  rw [← tot_eq]
  rcases plus_only h s with e|e
  · exact .inl ((same_tot e).trans low_case.2.2)
  · exact .inr ((same_tot e).trans high_case.2.2)

theorem no_plus {z : Word} (h : Pass 20 4 z) : ¬ Reflects 20 1 z := by
  intro s
  have bad := imbalance h.1 s
  rw [h.2] at bad
  omega

end Block14
