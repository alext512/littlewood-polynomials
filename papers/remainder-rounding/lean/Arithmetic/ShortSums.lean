import Arithmetic.Regular

/-! Elementary sums over the short list and over a single prime base. -/
namespace Arithmetic
open Finset
noncomputable section

variable {m n d D p k : ℕ} {s : Finset ℕ}

theorem log_sq_le (hd : 0 < d) : Real.log d ^ 2 ≤ 4 * (d:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := Real.log_le_self (Real.sqrt_nonneg d)
  rw [Real.log_sqrt hd'.le] at h
  have hc : Real.log d ≤ 2 * Real.sqrt d := by linarith
  refine (pow_le_pow_left₀ (Real.log_natCast_nonneg d) hc 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hd'.le]
  norm_num

theorem harmonic_le (hs : s ⊆ Icc 1 D) :
    ∑ i ∈ s, (i:ℝ)⁻¹ ≤ 2 * Real.log (D+1 : ℝ) := by
  rw [← Nat.Ico_succ_right] at hs
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans ?_
  calc _
      ≤ ∑ i ∈ Ico 1 D.succ, 2 * (Real.log ((i+1:ℕ):ℝ) - Real.log i) := by
        apply sum_le_sum
        intro i hi
        have hi' : (1:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
        have hp : (0:ℝ) < i := by linarith
        have he := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((i:ℝ)+1) / i)
        rw [Real.log_div (by positivity) hp.ne',inv_div] at he
        push_cast
        refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
        field_simp
        rw [div_le_div_iff₀ hp (by positivity)]
        linarith
    _ = _ := by
      rw [← mul_sum,sum_Ico_sub (fun i => Real.log (i:ℝ)) (by omega : 1 ≤ D.succ)]
      simp

theorem geometric_inv (hp : 2 ≤ p) (D : ℕ) :
    ∑ i ∈ range D, ((p:ℝ)^(i+1))⁻¹ ≤ 2 / p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  calc _
      ≤ ∑ i ∈ range D, 2 * (((p:ℝ)^(i+1))⁻¹ - ((p:ℝ)^(i+1+1))⁻¹) := by
        apply sum_le_sum
        intro i _
        rw [pow_succ (p:ℝ) (i+1)]
        field_simp
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ (p:ℝ)^(i+1))]
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub' (fun i => ((p:ℝ)^(i+1))⁻¹) D]
      rw [zero_add,pow_one,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

theorem single_base_cover (hp : p.Prime)
    (hs : ∀ d ∈ s, IsPrimePow d ∧ d.minFac = p ∧ d ≤ D) :
    s ⊆ (range (Nat.log p D)).image (fun i => p^(i+1)) := by
  intro d hd
  obtain ⟨hd,hp',hle⟩ := hs d hd
  obtain ⟨q,i,hq,rfl⟩ := power_cases hd
  rw [minFac_pow_succ hq] at hp'
  subst q
  exact mem_image.mpr ⟨i,mem_range.mpr (Nat.le_log_of_pow_le hp.one_lt hle),rfl⟩

theorem single_base_log (hp : p.Prime) (hD : 0 < D)
    (hs : ∀ d ∈ s, IsPrimePow d ∧ d.minFac = p ∧ d ≤ D) :
    (s.card:ℝ) * Real.log p ≤ Real.log D := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by have := hp.pos; positivity)
  have hc := (card_le_card (single_base_cover hp hs)).trans card_image_le
  rw [card_range] at hc
  exact_mod_cast (Nat.pow_le_pow_right hp.pos hc).trans (Nat.pow_log_le_self _ hD.ne')

theorem single_base_inv (hp : p.Prime)
    (hs : ∀ d ∈ s, IsPrimePow d ∧ d.minFac = p ∧ d ≤ D) :
    ∑ i ∈ s, (i:ℝ)⁻¹ ≤ 2 / p := by
  refine (sum_le_sum_of_subset_of_nonneg (single_base_cover hp hs)
    (fun i _ _ => by positivity)).trans ?_
  rw [sum_image (by
    intro i _ j _ he
    exact Nat.succ.inj (Nat.pow_right_injective hp.two_le he))]
  push_cast
  exact geometric_inv hp.two_le _

theorem log_extra (hm : Room m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    Real.log d ≤ 5 * Real.log m := by
  have he := extra_le hm.1 hm.2.1 hk hd
  have hp := (powers_primePow hd).pos
  have h := Real.log_le_log (by positivity : 0 < (d:ℝ)) (by exact_mod_cast he : (d:ℝ) ≤ (m:ℝ)^5)
  rw [Real.log_pow] at h
  simpa using h

theorem log_minFac_le (hd : 0 < d) : Real.log d.minFac ≤ Real.log d :=
  Real.log_le_log (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast Nat.minFac_le hd)

theorem log_min_extra (hm : Room m) (hk : k ≤ cap m) (hd : d ∈ extra m k) :
    Real.log d.minFac ≤ 5 * Real.log m :=
  (log_minFac_le (powers_primePow hd).pos).trans (log_extra hm hk hd)

theorem harmonic_extra (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    ∑ d ∈ s, (d:ℝ)⁻¹ ≤ 12 * Real.log m := by
  apply (harmonic_le (size_sub hm.room.1 hm.room.2.1 hk hs)).trans
  have he : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := hm.ge; omega)
  have hp : ((m^5:ℕ):ℝ) + 1 ≤ 2 * (m:ℝ)^5 := by
    push_cast
    linarith [one_le_pow₀ (n := 5) he]
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  push_cast at hl ⊢
  linarith [hm.log_one,Real.log_two_lt_d9]

end
end Arithmetic
