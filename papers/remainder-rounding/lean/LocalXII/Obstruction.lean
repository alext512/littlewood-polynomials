import LocalXII.Rows

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve

theorem packed_at_one {R : Type} [CommRing R] (n : ℕ) (H : ℕ → R) :
    (X-1) ∣ pack n H ↔ ∑ i ∈ range n, H i = 0 := by
  rw [show (1:R[X]) = C 1 by rw [_root_.map_one],dvd_iff_isRoot]
  simp [IsRoot,pack,eval_finset_sum]

theorem symmetric_sum {l : ℕ} {a : ℕ → ℤ} (sym : Sym (l+l) 1 a) :
    ∑ i ∈ range (l+l), a i = 2 * ∑ i ∈ range l, a i := by
  rw [sum_range_add,two_mul]
  congr 1
  refine Eq.trans ?_ (flip_sum l a)
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    have e := sym (l+i) (by omega)
    rw [show l+l-1-(l+i) = l-1-i by omega,one_mul] at e
    exact e.symm

/-- An unrestricted odd lift and a symmetric real lift do not suffice. -/
theorem folded_obstruction {n : ℕ} (residue : n % 4 = 2) :
    (∃ h : ℕ → ℤ, AllOdd n h ∧ X-1 ∣ pack n h) ∧
    (∃ w : ℕ → ℝ, Sym n 1 w ∧ (∀ i < n, |w i| ≤ 0) ∧ X-1 ∣ pack n w) ∧
    ¬∃ h : ℕ → ℤ, AllOdd n h ∧ Sym n 1 h ∧ X-1 ∣ pack n h := by
  obtain ⟨l,rfl⟩ : ∃ l, n = l+l := ⟨n/2,by omega⟩
  refine ⟨⟨fun i => if i < l then 1 else -1,?_,?_⟩,⟨fun _ => 0,?_,?_,?_⟩,?_⟩
  · intro i _
    by_cases h : i < l <;> norm_num [h]
  · rw [packed_at_one,sum_range_add]
    have left : ∑ i ∈ range l, (if i < l then (1:ℤ) else -1) = l :=
      (sum_congr rfl fun i hi => if_pos (mem_range.mp hi)).trans (by simp)
    rw [left]
    simp
  · intro i _
    simp
  · simp
  · rw [packed_at_one]; simp
  · rintro ⟨h,odd,sym,zero⟩
    rw [packed_at_one,symmetric_sum sym] at zero
    have small : ∑ i ∈ range l, h i = 0 := (mul_eq_zero.mp zero).resolve_left (by norm_num)
    have par : (2:ℤ) ∣ ∑ i ∈ range l, (h i - 1) :=
      Finset.dvd_sum fun _ hi => odd _ ((mem_range.mp hi).trans_le (by omega))
    rw [sum_sub_distrib,small,zero_sub,dvd_neg] at par
    have div : 2 ∣ l := by exact_mod_cast (show (2:ℤ) ∣ l by simpa using par)
    omega

end
end LocalXII
