import Arithmetic.TimeStep

/-! Sliding a reflected window by one site changes two endpoints
in each of its two halves. -/
namespace Arithmetic
open Finset
noncomputable section

variable {T i d B : ℕ} {u : ℕ → ℝ} {a : ℝ}

theorem ahead_succ (T i d : ℕ) : ahead T (i+1) d = ahead T i (d+1) := by
  rw [ahead,ahead,show i+1+d=i+(d+1) by omega]

theorem behind_succ (i d : ℕ) : behind (i+1) (d+1) = behind i d := by
  unfold behind
  split_ifs <;> omega

theorem blur_diff (u : ℕ → ℝ) (T B i : ℕ) :
    blur T B u (i+1) - blur T B u i =
      ((u (ahead T i B) - u (ahead T i 0)) +
      (u (behind (i+1) 0) - u (behind (i+1) B))) / (2*(B:ℝ)) := by
  have hf := sum_range_sub (fun d => u (ahead T i d)) B
  have hg := sum_range_sub (fun d => u (behind (i+1) d)) B
  simp only [behind_succ,sum_sub_distrib] at hg
  rw [sum_sub_distrib] at hf
  simp only [blur,timeStep,← sub_div,sum_add_distrib,ahead_succ]
  apply congrArg (· / (2*(B:ℝ)))
  linarith only [hf,hg]

theorem blur_lip (hu : ∀ i < T, |u i| ≤ 1) (hi : i+1 < T) (hb : 0 < B) (ht : B ≤ T) :
    |blur T B u (i+1) - blur T B u i| ≤ 2/(B:ℝ) := by
  have hh (j k : ℕ) (hj : j < T) (hk : k < T) : |u j-u k| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [hu j hj,hu k hk])
  rw [blur_diff,abs_div,abs_of_pos (by positivity : 0 < 2*(B:ℝ))]
  have he := (abs_add_le _ _).trans (add_le_add
    (hh _ _ (ahead_lt (by omega : i < T) ht) (ahead_lt (by omega : i < T) (Nat.zero_le _)))
    (hh _ _ (behind_lt hi (Nat.zero_le _)) (behind_lt hi ht)))
  exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*(B:ℝ))).trans_eq (by ring)

theorem line_lip {v : ℕ → ℝ} (hl : ∀ j, j+1 < T → |v (j+1) - v j| ≤ a)
    (hi : i+d < T) : |v (i+d) - v i| ≤ (d:ℝ)*a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ a]
    exact (abs_sub_le _ (v (i+d)) _).trans (add_le_add (hl (i+d) (by omega)) (ih (by omega)))

theorem line_sign {v : ℕ → ℝ} (ha : 0 ≤ a)
    (hl : ∀ j, j+1 < T → |v (j+1) - v j| ≤ a)
    (h : ∀ i < T, a < |v i|) (hi : i < T) :
    (0 ≤ v i ↔ 0 ≤ v 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    have he := abs_le.mp (hl i hi)
    rcases lt_abs.mp (h i (by omega)) with hp|hp
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith

end
end Arithmetic
