import Sw.Charge

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d e t L : ℕ}

theorem first_quot (dv : d ∣ e) (pe : 0 < e) : 0 < e/d := by
  exact Nat.div_pos (Nat.le_of_dvd pe dv) (Nat.pos_of_dvd_of_pos dv pe)

theorem large_quot (dv : d ∣ e) (pe : 0 < e) (ne : d ≠ e) : 1 < e/d := by
  have p := first_quot dv pe
  have h := Nat.mul_div_cancel' dv
  by_contra! h'
  rw [show e / d = 1 by omega,mul_one] at h
  exact ne h

theorem multiples (pt : 0 < t) (L : ℕ) :
    (∑ _ ∈ (orders L).filter (t ∣ ·), charge t) = (L/t:ℕ) * charge t := by
  have h : (∑ e ∈ (orders L).filter (t ∣ ·), charge t) =
      ∑ _ ∈ orders (L/t), charge t := by
    refine sum_nbij' (· / t) (t * ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      obtain ⟨m,d⟩ := mem_filter.mp ha
      have ⟨p,l⟩ := orders_mem.mp m
      exact orders_mem.mpr ⟨first_quot d p,Nat.div_le_div_right l⟩
    · intro b hb
      obtain ⟨p,l⟩ := orders_mem.mp hb
      rw [Nat.le_div_iff_mul_le pt,mul_comm] at l
      exact mem_filter.mpr ⟨orders_mem.mpr ⟨by positivity,l⟩,dvd_mul_right _ _⟩
    · exact fun a ha => Nat.mul_div_cancel' (mem_filter.mp ha).2
    · exact fun a _ => Nat.mul_div_cancel_left a pt
  rw [h,sum_const,nsmul_eq_mul,orders_card]

theorem total (L : ℕ) :
    (∑ t ∈ band L, (L/t:ℕ) * charge t) = ∑ m ∈ orders L, lg m := by
  calc
    _ = ∑ t ∈ band L, ∑ m ∈ orders L, if t ∣ m then charge t else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter,multiples (Nat.zero_lt_of_lt (mem_band.mp ht).1)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨p,l⟩ := orders_mem.mp hm
      have e : (band L).filter (· ∣ m) = m.divisors.erase 1 := by
        ext t
        rw [mem_filter,mem_band,mem_divs p]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_of_dvd p h.2).trans l⟩,h.2⟩⟩
      rw [← sum_filter,e,charge_sum p]

theorem harmonic (L : ℕ) : ∑ t ∈ band L, charge t / t ≤ 2*lg L := by
  rcases Nat.eq_zero_or_pos L with rfl|p
  · simp [band,orders,lg_zero]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr p : (0:ℝ) < L)
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ band L, 2*((L/t:ℕ) * charge t) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨a,b⟩ := mem_band.mp ht
      have pt : 0 < t := by omega
      have small : L < (L/t+1)*t := (Nat.div_lt_iff_lt_mul pt).mp (Nat.lt_succ_self _)
      have bound : L ≤ 2*(L/t)*t := small.le.trans (Nat.mul_le_mul_right _
        (by have := Nat.div_pos b pt; omega))
      have c : (L:ℝ) ≤ 2*(L/t:ℕ)*(t:ℝ) := by exact_mod_cast bound
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_right c (charge_nonneg _)) (le_of_eq (by ring))
    _ = 2*∑ m ∈ orders L, lg m := by rw [← mul_sum,total]
    _ ≤ 2*∑ _ ∈ orders L, lg L := mul_le_mul_of_nonneg_left
        (sum_le_sum fun m hm => lg_le (orders_mem.mp hm).2) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul,orders_card]; ring

end
end Shortest.Frequency
