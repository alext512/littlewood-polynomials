import Sw.Cap

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d L k p j : ℕ} {μ : ℕ → ℕ} {M : ℝ}

theorem smaller (a : Cap L k M μ) (hd : d ∈ band L) (hp : Nat.Prime p)
    (eq : d = p^(j+1)) :
    (d:ℝ)*below μ d ≤ (d:ℝ)*((k:ℝ)*lg p / d.totient) +
      2*M*lg p*(lg d - lg p) := by
  obtain ⟨l,u⟩ := mem_band.mp hd
  have pd : 0 < d := by omega
  have mem := (mem_divs pd).mpr ⟨l,dvd_refl d⟩
  have cd : charge d = lg p := by rw [eq,charge_pow hp]
  have pc : charge d ≠ 0 := by
    have t := lg_le hp.two_le
    rw [lg_two] at t
    linarith
  let S := (d.divisors.erase 1).erase d
  have es : ∑ t ∈ S, charge t = lg d - lg p := by
    have b := add_sum_erase (d.divisors.erase 1) charge mem
    rw [charge_sum pd,cd] at b
    change lg p + (∑ t ∈ S, charge t) = lg d at b
    linarith
  unfold below
  rw [← add_sum_erase _ _ mem,Nat.div_self pd,a.constant,cd,mul_add,
    div_mul_eq_mul_div,← es,mul_sum,mul_sum]
  apply add_le_add_left
  refine sum_le_sum fun t ht => le_trans (est_term pd (mem_erase.mp ht).2) ?_
  obtain ⟨ne,g⟩ := mem_erase.mp ht
  obtain ⟨_,v⟩ := (mem_divs pd).mp g
  have m := large_quot v pd ne
  have h := a.bound (d/t) (mem_band.mpr ⟨m,(Nat.div_le_self _ _).trans u⟩)
  rw [charge_factor m (Nat.div_dvd_of_dvd v) pc pd,cd] at h
  rw [mul_assoc (2:ℝ) _ (μ (d/t):ℝ),mul_assoc (2:ℝ) M (lg p)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (charge_nonneg _)

end
end Shortest.Frequency
