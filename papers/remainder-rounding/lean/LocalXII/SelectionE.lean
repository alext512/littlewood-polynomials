import LocalXII.WindowE
import LocalXII.Dyads

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k d j g : ℕ}

def b (n k d : ℕ) :=
  if d = 1 then k else
  if IsPrimePow d then ⌈score k d / rate n k⌉₊ - 1 else 0

@[simp] theorem b_one (n k : ℕ) : b n k 1 = k := by simp [b]

theorem b_pp (hd : IsPrimePow d) : b n k d = ⌈score k d / rate n k⌉₊ - 1 :=
  by simp [b,hd.ne_one,hd]

theorem b_non (h1 : d ≠ 1) (hd : ¬IsPrimePow d) : b n k d = 0 := by simp [b,h1,hd]

theorem b_bound (hk : 0 < k) (hd : IsPrimePow d) :
    (b n k d:ℝ) * rate n k < score k d := by
  have pos := div_pos (score_pos hk hd) (rate_pos n hk)
  rw [b_pp hd,← lt_div_iff₀ (rate_pos n hk)]
  rw [Nat.cast_sub (show 1 ≤ ⌈score k d / rate n k⌉₊ from Nat.ceil_pos.mpr pos),
    Nat.cast_one]
  linarith [Nat.ceil_lt_add_one pos.le]

theorem b_next (hk : 0 < k) (hd : IsPrimePow d) :
    score k d ≤ ((b n k d:ℝ)+1) * rate n k := by
  rw [b_pp hd,← div_le_iff₀ (rate_pos n hk)]
  apply (Nat.le_ceil _).trans
  exact_mod_cast (show ∀ x:ℕ, x ≤ x-1+1 by intro x; omega) ⌈score k d / rate n k⌉₊

theorem b_size (n d : ℕ) (hk : 0 < k) : b n k d ≤ k := by
  by_cases hd : IsPrimePow d
  · have l := b_bound (n:=n) hk hd
    have le : (b n k d:ℝ) < k := calc
      _ ≤ (b n k d:ℝ) * rate n k := le_mul_of_one_le_right (by positivity) (rate_one n hk)
      _ < score k d := l
      _ ≤ (k:ℝ)*Real.log 2 := score_bound hd k
      _ ≤ k := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    exact_mod_cast le.le
  · by_cases o : d = 1
    · simp [o]
    · simp [b_non o hd]

theorem b_act (hk : 0 < k) (ne : d ≠ 1) (pos : 0 < b n k d) :
    IsPrimePow d ∧ rate n k < score k d ∧ d ≤ radius k := by
  have hd : IsPrimePow d := by
    by_contra h
    simp [b_non ne h] at pos
  have h : rate n k < score k d :=
    (le_mul_of_one_le_left (rate_pos n hk).le
      (by exact_mod_cast pos : (1:ℝ) ≤ b n k d)).trans_lt (b_bound hk hd)
  exact ⟨hd,h,local_power hk hd ((le_max_right _ _).trans h.le)⟩

theorem b_odd (hk : 0 < k) (ne : d ≠ 1) (pos : 0 < b n k d) (odd : ¬2 ∣ d) :
    d ∣ n := by
  obtain ⟨hd,gt,_⟩ := b_act hk ne pos
  by_contra miss
  exact (not_le_of_gt gt) ((missB hk hd odd miss).trans (le_max_left _ _))

end Spec

end
end LocalXII
