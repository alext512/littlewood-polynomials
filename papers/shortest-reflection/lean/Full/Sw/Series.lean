import Sw.Smaller

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d L k p j : ℕ} {μ : ℕ → ℕ} {M : ℝ}

theorem powers_series (hp : Nat.Prime p) (L : ℕ) :
    (∑ i ∈ range L, (1:ℝ) / (p:ℝ)^(i+1)) ≤ 1 / ((p:ℝ)-1) := by
  have b : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have c : 0 < (p:ℝ) := by linarith
  have h (u : ℕ) :
      (∑ i ∈ range u, (1:ℝ) / (p:ℝ)^(i+1))*((p:ℝ)-1) = 1 - 1/(p:ℝ)^u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ]
      field_simp
      ring
  rw [le_div_iff₀ (by linarith),h]
  exact sub_le_self _ (by positivity)

theorem one_prime (a : Cap L k M μ) (hd : d ∈ band L) (hp : Nat.Prime p)
    (div : p ∣ d) (t : ℕ) (ht : t ∈ band (L/d)) (act : 0 < μ (d*t)) :
    ∃ i ∈ range L, p^(i+1) = t := by
  obtain ⟨m,l⟩ := mem_band.mp ht
  have pd := Nat.zero_lt_of_lt (mem_band.mp hd).1
  rw [Nat.le_div_iff_mul_le pd,mul_comm] at l
  have dd : d < d*t := by simpa using Nat.mul_lt_mul_of_pos_left m pd
  obtain ⟨r,j,hr,eq,_⟩ := a.prime (mem_band.mpr ⟨by omega,l⟩) act
  have e : p ∣ r^(j+1) := by rw [← eq]; exact dvd_mul_of_dvd_left div t
  have z := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow e)
  subst r
  have u : t ∣ p^(j+1) := by rw [← eq]; exact dvd_mul_left _ _
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp u
  cases i with
  | zero => simp at m
  | succ i =>
    have w := Nat.pow_le_pow_left hp.two_le (i+1)
    have y := Nat.le_mul_of_pos_left (p^(i+1)) pd
    have q := Nat.lt_two_pow_self (n:=i+1)
    exact ⟨i,mem_range.mpr (by omega),rfl⟩

theorem larger (a : Cap L k M μ) (pm : 0 ≤ M) (hd : d ∈ band L) (hp : Nat.Prime p)
    (eq : d = p^(j+1)) :
    (d:ℝ)*above μ L d ≤ M*(lg p)^2/((p:ℝ)-1) := by
  let S := (band (L/d)).filter fun t => 0 < μ (d*t)
  let F (t : ℕ) := M*(lg p)^2*(1/(t:ℝ))
  have sub : S ⊆ (range L).image (fun i => p^(i+1)) := by
    intro t ht
    obtain ⟨l,u⟩ := mem_filter.mp ht
    exact mem_image.mpr (one_prime a hd hp (by rw [eq,pow_succ]; exact dvd_mul_left _ _) t l u)
  have pd := Nat.zero_lt_of_lt (mem_band.mp hd).1
  have fd : 0 ≤ M*(lg p)^2 := mul_nonneg pm (sq_nonneg _)
  have g : above μ L d = ∑ t ∈ S, (μ (d*t):ℝ)*charge t := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro t ht hu
    have b : μ (d*t) = 0 := Nat.eq_zero_of_not_pos fun r => hu (mem_filter.mpr ⟨ht,r⟩)
    simp [b]
  rw [g,mul_sum]
  calc
    _ ≤ ∑ t ∈ S, F t := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨m,h⟩ := mem_filter.mp ht
      obtain ⟨v,u⟩ := mem_band.mp m
      have pt : 0 < t := by omega
      rw [Nat.le_div_iff_mul_le pd,mul_comm] at u
      have lt : 1 < d*t := (mem_band.mp hd).1.trans (by simpa using Nat.mul_lt_mul_of_pos_left v pd)
      have e := a.bound (d*t) (mem_band.mpr ⟨lt,u⟩)
      have y := charge_desc (mem_band.mp hd).1 (dvd_mul_right d t) (by omega)
      have cd : charge d = lg p := by rw [eq,charge_pow hp]
      rw [cd] at y
      obtain ⟨i,_,ct⟩ := mem_image.mp (sub ht)
      have q : charge t = lg p := by rw [←ct,charge_pow hp]
      have r := mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left y pm)) (lg_pos p)
      rw [Nat.cast_mul] at r
      unfold F
      rw [q,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith
    _ ≤ ∑ t ∈ (range L).image (fun i => p^(i+1)), F t :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg fd (by positivity)
    _ ≤ ∑ i ∈ range L, F (p^(i+1)) :=
      sum_image_le_of_nonneg fun _ _ => mul_nonneg fd (by positivity)
    _ = M*(lg p)^2 * (∑ i ∈ range L, (1:ℝ) / (p:ℝ)^(i+1)) := by
      simp only [F,Nat.cast_pow,mul_sum]
    _ ≤ _ := by
      simpa only [← mul_div_assoc,mul_one] using
        mul_le_mul_of_nonneg_left (powers_series hp L) fd

end
end Shortest.Frequency
