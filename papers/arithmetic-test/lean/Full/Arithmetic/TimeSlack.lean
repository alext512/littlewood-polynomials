import Arithmetic.TimeLip

/-! A time column either stays of constant sign after smoothing, or
an interval containing a near-zero value has substantial deficit. -/
namespace Arithmetic
open Finset
noncomputable section

variable {T J B i j : ℕ} {u v : ℕ → ℝ} {a : ℝ} {f : Table}

theorem near_zero (hl : ∀ j, j+1 < T → |v (j+1) - v j| ≤ 2/(B:ℝ))
    (hi : i < T) (hj : j < T) (hb : 8 ≤ B)
    (hz : |v i| ≤ 2/(B:ℝ)) (hij : i ≤ j+B/8) (hji : j ≤ i+B/8) :
    |v j| ≤ 1/2 := by
  have hb' : (8:ℝ) ≤ B := by exact_mod_cast hb
  have hh : |v j - v i| ≤ ((B/8:ℕ):ℝ)*(2/B) := by
    rcases le_total i j with hu|hu
    · have he := line_lip (i := i) (d := j-i) hl (by omega)
      rw [Nat.add_sub_of_le hu] at he
      exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-i ≤ B/8 by omega))
        (by positivity))
    · have he := line_lip (i := j) (d := i-j) hl (by omega)
      rw [Nat.add_sub_of_le hu,abs_sub_comm] at he
      exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i-j ≤ B/8 by omega))
        (by positivity))
  have hp : (0:ℝ) < B := by linarith
  have h8 : ((B/8:ℕ):ℝ) * 8 ≤ B := by exact_mod_cast Nat.div_mul_le_self B 8
  have he : |v j| ≤ ((B/8:ℕ):ℝ)*(2/B)+2/B := by
    calc _ = |v j-v i+v i| := by rw [sub_add_cancel]
         _ ≤ _ := (abs_add_le _ _).trans (add_le_add hh hz)
  refine he.trans ?_
  rw [← mul_div_assoc,← add_div,div_le_iff₀ hp]
  linarith

theorem deficit_line (hv : ∀ i < T, |v i| ≤ 1)
    (hl : ∀ j, j+1 < T → |v (j+1) - v j| ≤ 2/(B:ℝ))
    (hb : 8 ≤ B) (ht : B ≤ T) :
    min ((B:ℝ)/32) (T - |∑ i ∈ range T, v i|) ≤ ∑ i ∈ range T, (1-|v i|) := by
  by_cases hh : ∀ i < T, 2/(B:ℝ) < |v i|
  · have he (i : ℕ) (hi : i ∈ range T) := line_sign (by positivity) hl hh (mem_range.mp hi)
    have hu : ∑ i ∈ range T, |v i| ≤ |∑ i ∈ range T, v i| := by
      by_cases h : 0 ≤ v 0
      · exact le_trans (le_of_eq (sum_congr rfl fun i hi => abs_of_nonneg ((he i hi).mpr h)))
          (le_abs_self _)
      · refine le_trans (b := ∑ i ∈ range T, -v i) (le_of_eq (sum_congr rfl fun i hi =>
          abs_of_neg (not_le.mp (mt (he i hi).mp h)))) ?_
        rw [sum_neg_distrib]
        exact neg_le_abs _
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact (min_le_right _ _).trans (sub_le_sub_left hu _)
  push_neg at hh
  obtain ⟨i,hi,hz⟩ := hh
  let d := B/8
  let l := min i (T-d)
  have he : l ≤ i ∧ i ≤ l+d ∧ l+d ≤ T := by unfold l d; omega
  have hD : B ≤ 16*d := by unfold d; omega
  have hs : Ico l (l+d) ⊆ range T := fun j hj => mem_range.mpr ((mem_Ico.mp hj).2.trans_le he.2.2)
  refine (min_le_left _ _).trans ?_
  calc _
      ≤ ∑ _ ∈ Ico l (l+d), (1:ℝ)/2 := by
        rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
        linarith [show (B:ℝ) ≤ 16*d by exact_mod_cast hD]
    _ ≤ ∑ j ∈ Ico l (l+d), (1-|v j|) := by
        apply sum_le_sum
        intro j hj
        have := mem_Ico.mp hj
        have hh := near_zero hl hi (mem_range.mp (hs hj)) hb hz
          (by change i ≤ j+d; omega) (by change j ≤ i+d; omega)
        linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => sub_nonneg.mpr (hv _ (mem_range.mp hj)))

theorem blur_slack (hu : ∀ i < T, |u i| ≤ 1) (hb : 8 ≤ B) (ht : B ≤ T) :
    min ((B:ℝ)/32) (T - |∑ i ∈ range T, u i|) ≤ ∑ i ∈ range T, (1-|blur T B u i|) := by
  have hp : 0 < B := by omega
  rw [← blur_sum u hp ht]
  exact deficit_line (fun _ hi => blur_bound hu hi hp ht)
    (fun _ hi => blur_lip hu hi hp ht) hb ht

end
end Arithmetic
