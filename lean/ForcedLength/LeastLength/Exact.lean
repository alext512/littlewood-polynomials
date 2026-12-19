import LeastLength.Plateau

namespace LeastLength
open Finset

/-! The integer product has exactly the selected powers. -/

variable {k m n : ℕ} {x : ℝ} {r : Row}

theorem count_below (h : Valid r) (no : r ∉ below x) :
    (fiber (below x) r.1).card < r.2 := by
  have ht : (fiber (below x) r.1).card ≤ (Ico 1 r.2).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro i hi
      obtain ⟨hb,eq⟩ := mem_filter.mp hi
      refine mem_Ico.mpr ⟨(mem_below.mp hb).1.2.2,lt_of_not_ge ?_⟩
      intro ge
      have z := downward hb h.2.2 ge
      rw [eq, Prod.mk.eta] at z
      exact no z
    · intro i hi j hj e
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
  rw [Nat.card_Ico] at ht
  exact lt_of_le_of_lt ht (Nat.sub_lt h.2.2 Nat.one_pos)

theorem present_iff (h : Valid r) : power r ∣ factors (below x) ↔ r ∈ below x := by
  refine ⟨?_,divides_product⟩
  intro hd
  by_contra hn
  have hv : ∀ i ∈ below x, Valid i := fun _ hi => (mem_below.mp hi).1
  have a := (h.1.pow_dvd_iff_le_factorization (factors_pos hv).ne').mp hd
  rw [factor_count hv] at a
  exact not_lt_of_ge a (count_below h hn)

theorem forced_iff (hk : 0 < k) (hn : 1 < n) (hr : Valid r) :
    power r ∣ forced k n ↔ n ^ ph r < r.1 ^ k := by
  have t := all_test hk hn (r := r)
  rw [all_basket hk hn] at t
  rw [forced, all_basket hk hn, present_iff hr, t, and_iff_right hr]

theorem exact_threshold (hk : 0 < k) (hm : 0 < m)
    (test : m = forced k (candidate k m)) (hr : Valid r) :
    power r ∣ m ↔ (candidate k m) ^ ph r < r.1 ^ k := by
  rw [← forced_iff hk (candidate_gt hk hm) hr, ← test]

end LeastLength
