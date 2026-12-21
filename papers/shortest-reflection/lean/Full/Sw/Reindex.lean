import Sw.Harmonic

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d e t L : ℕ}

theorem filtered (hd : d ∈ orders L) (f : ℕ → ℝ) :
    (∑ e ∈ ((orders L).erase d).filter (· ∣ d), f e) =
      ∑ t ∈ d.divisors.erase 1, f (d/t) := by
  obtain ⟨p,l⟩ := orders_mem.mp hd
  refine sum_nbij' (d / ·) (d / ·) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨m,u⟩ := mem_filter.mp he
    exact (mem_divs p).mpr ⟨large_quot u p (mem_erase.mp m).1,Nat.div_dvd_of_dvd u⟩
  · intro t ht
    obtain ⟨a,u⟩ := (mem_divs p).mp ht
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(Nat.div_lt_self p a).ne,
      orders_mem.mpr ⟨first_quot u p,(Nat.div_le_self _ _).trans l⟩⟩,Nat.div_dvd_of_dvd u⟩
  · exact fun _ h => Nat.div_div_self (mem_filter.mp h).2 p.ne'
  · exact fun _ h => Nat.div_div_self ((mem_divs p).mp h).2 p.ne'
  · intro e he
    rw [Nat.div_div_self (mem_filter.mp he).2 p.ne']

theorem filtered_mul (hd : d ∈ orders L) (f : ℕ → ℝ) :
    (∑ e ∈ ((orders L).erase d).filter (d ∣ ·), f e) =
      ∑ t ∈ band (L/d), f (d*t) := by
  have p := (orders_mem.mp hd).1
  refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨m,u⟩ := mem_filter.mp he
    obtain ⟨ne,w⟩ := mem_erase.mp m
    obtain ⟨pe,b⟩ := orders_mem.mp w
    exact mem_band.mpr ⟨large_quot u pe ne.symm,Nat.div_le_div_right b⟩
  · intro t ht
    obtain ⟨a,u⟩ := mem_band.mp ht
    rw [Nat.le_div_iff_mul_le p,mul_comm] at u
    have h : d < d*t := by simpa using Nat.mul_lt_mul_of_pos_left a p
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h.ne',orders_mem.mpr ⟨p.trans h,u⟩⟩,dvd_mul_right _ _⟩
  · exact fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  · exact fun x _ => Nat.mul_div_cancel_left x p
  · intro _ h
    rw [Nat.mul_div_cancel' (mem_filter.mp h).2]

theorem split_bill (hd : d ∈ orders L) (μ : ℕ → ℕ) :
    (∑ e ∈ (orders L).erase d, lg (price d e (μ e))) =
      (∑ t ∈ d.divisors.erase 1, (up (μ (d/t)) t.totient:ℝ) * charge t) +
      (∑ t ∈ band (L/d), (μ (d*t):ℝ) * charge t) := by
  have p := (orders_mem.mp hd).1
  calc
    _ = ∑ e ∈ (orders L).erase d,
        ((if e ∣ d then (up (μ e) (d/e).totient:ℝ)*charge (d/e) else 0) +
          (if d ∣ e then (μ e:ℝ)*charge (e/d) else 0)) := by
      refine sum_congr rfl fun e he => ?_
      by_cases dv : e ∣ d
      · have ns : ¬d ∣ e := fun g => (mem_erase.mp he).1 (Nat.dvd_antisymm dv g)
        simp only [price,if_pos dv,if_neg ns,lg_pow,charge,add_zero]
      · by_cases s : d ∣ e <;> simp [price,dv,s,lg_pow,charge,lg_one]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,← sum_filter,filtered hd,filtered_mul hd]
      congr 1
      · refine sum_congr rfl fun t ht => ?_
        rw [Nat.div_div_self ((mem_divs p).mp ht).2 p.ne']
      · refine sum_congr rfl fun t _ => ?_
        rw [Nat.mul_div_cancel_left t p]

def below (μ : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∑ t ∈ d.divisors.erase 1, (μ (d/t):ℝ) / t.totient * charge t

def above (μ : ℕ → ℕ) (L d : ℕ) : ℝ :=
  ∑ t ∈ band (L/d), (μ (d*t):ℝ) * charge t

theorem bill (hd : d ∈ orders L) (μ : ℕ → ℕ) :
    (∑ e ∈ (orders L).erase d, lg (price d e (μ e))) ≤
      below μ d + lg d + above μ L d := by
  rw [split_bill hd,below,above,← charge_sum (orders_mem.mp hd).1,← sum_add_distrib]
  apply add_le_add_right
  refine sum_le_sum fun t ht => ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right
    (up_round _ (Nat.totient_pos.mpr (Nat.zero_lt_of_lt (large_divisor ht)))) (charge_nonneg _)

end
end Shortest.Frequency
