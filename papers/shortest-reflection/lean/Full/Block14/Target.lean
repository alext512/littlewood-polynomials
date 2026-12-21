import Block14.Hits

open Finset
namespace Block14

def target (d j : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℤ :=
  (if i = j then 1 else 0) - (if i < d then (a i : ℤ) else 0)

theorem target_value {d j : ℕ} (a : ℕ → ℕ) (z : Word) (hd : d ≤ 31)
    (hj : j < 31) : (∑ i ∈ range 31, target d j a i * z i) = z j - dot a z d := by
  have eq : (∑ i ∈ range 31, (if i < d then (a i : ℤ) else 0)*z i) = dot a z d := by
    rw [← sum_subset (range_mono hd)]
    · apply sum_congr rfl
      intro i hi
      rw [if_pos (mem_range.mp hi)]
    · intro i _ ne
      rw [if_neg (mt mem_range.mpr ne),zero_mul]
  simp only [target,sub_mul,sum_sub_distrib,eq]
  simp [hj]

end Block14
