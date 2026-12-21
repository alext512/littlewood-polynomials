import Sw.NeighborTop

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

open Real

theorem upper_weight (pd : 0 < d) (ht : 1 < t) :
    (d.totient:ℝ)*charge t/(d*t).totient ≤ 2*(charge t/t) := by
  by_cases z : charge t = 0
  · simp [z]
  have pt := Nat.zero_lt_of_lt ht
  have pm := Nat.totient_pos.mpr (Nat.mul_pos pd pt)
  have f : (d.totient:ℝ)*t ≤ 2*(↑((d*t).totient):ℝ) := by
    exact_mod_cast (show d.totient*t ≤ 2*(d*t).totient from
      calc
        _ ≤ d.totient*(2*t.totient) := Nat.mul_le_mul_left _ (charge_tot ht z)
        _ = 2*(d.totient*t.totient) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative d t))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right f (charge_nonneg t)]

theorem unroll (hd : d ∈ orders L) :
    (∑ e ∈ (orders L).erase d, binary d e) =
      lg d + (∑ t ∈ band (L/d), d.totient*charge t/(d*t).totient) := by
  have p := (orders_mem.mp hd).1
  calc
    _ = ∑ e ∈ (orders L).erase d, ((if e ∣ d then charge (d/e) else 0)+
        (if d ∣ e then d.totient*charge (e/d)/e.totient else 0)) := by
      refine sum_congr rfl fun e he => ?_
      by_cases dv : e ∣ d
      · have ns : ¬d ∣ e := fun g => (mem_erase.mp he).1 (Nat.dvd_antisymm dv g)
        simp only [binary,if_pos dv,if_neg ns,add_zero]
      simp only [binary,if_neg dv,zero_add]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,← sum_filter,filtered hd,filtered_mul hd,← charge_sum p]
      congr 1
      · refine sum_congr rfl fun t ht => ?_
        rw [Nat.div_div_self ((mem_divs p).mp ht).2 p.ne']
      exact sum_congr rfl fun t _ => by rw [Nat.mul_div_cancel_left t p]

theorem weight_bound (hd : d ∈ orders L) :
    (∑ e ∈ (orders L).erase d, weight d e) ≤ 5*log L := by
  obtain ⟨p,h⟩ := orders_mem.mp hd
  simp only [weight,←sum_mul]
  rw [unroll hd]
  have a := sum_le_sum (s:=band (L/d)) fun t ht => upper_weight p (mem_band.mp ht).1
  rw [←mul_sum] at a
  have b := (harmonic (L/d)).trans (mul_le_mul_of_nonneg_left (lg_le (Nat.div_le_self L d))
    (show (0:ℝ) ≤ 2 by norm_num))
  have g : lg d + (∑ t ∈ band (L/d), d.totient*charge t/(d*t).totient) ≤
      5*lg L := by linarith only [a,b,lg_le h]
  apply (mul_le_mul_of_nonneg_right g log2pos.le).trans
  rw [mul_assoc,lg,div_mul_cancel₀ _ log2pos.ne']

end Neighbor

end
end Shortest.Frequency
