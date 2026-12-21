import Reflection.Bounds
import Mathlib.Data.Nat.Totient

open Finset
namespace Reflection

theorem even_count :
    ((Icc 168779537 168781723).filter (fun r : ℕ => Even r)).card = 1093 := by
  rw [← card_range 1093]
  symm
  apply card_bij (fun i _ => 168779538 + 2*i)
  · intro i hi
    have := mem_range.mp hi
    rw [mem_filter, mem_Icc, Nat.even_iff]
    omega
  · intro i _ j _ eq
    omega
  · intro j hj
    rw [mem_filter, mem_Icc, Nat.even_iff] at hj
    exact ⟨(j-168779538)/2, mem_range.mpr (by omega), by omega⟩

theorem Four.failure {N r : ℕ} (a : Four N r) (pos : 0 < N) :
    ¬ Possible r false true N ↔ Even r := by
  have b := a.2.1
  by_cases odd : r % 2 = 1
  · rw [if_pos odd] at b
    exact iff_of_false (fun h => h b.1) (by rw [Nat.even_iff]; omega)
  · rw [if_neg odd] at b
    exact iff_of_true (fun h => by have := b.2 N h; omega) (by rw [Nat.even_iff]; omega)

open Classical in
theorem failing_count {N : ℕ} (pos : 0 < N)
    (a : ∀ r, 168779537 ≤ r → r ≤ 168781723 → Four N r) :
    ((Icc 168779537 168781723).filter (fun r => ¬ Possible r false true N)).card = 1093 := by
  rw [← even_count]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_Icc]
  exact and_congr_right (fun h => (a i h.1 h.2).failure pos)

end Reflection
