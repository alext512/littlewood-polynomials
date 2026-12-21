import Sw.PrimeBill

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d L k p j q n G : ℕ} {μ : ℕ → ℕ} {M : ℝ}

theorem count_bound (j p : ℕ) (h : 3 ≤ p) : 2*j+1 ≤ p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    exact le_trans (by omega : 2*(j+1)+1 ≤ (2*j+1)*3) (Nat.mul_le_mul ih h)

theorem special_bill (a : Cap L k M μ) (pm : 0 ≤ M) (hd : d ∈ band L)
    (hp : Nat.Prime p) (h : 3 ≤ p) (eq : d = p^(j+1)) :
    below μ d + above μ L d ≤ (k:ℝ)*lg p / d.totient + M*(lg p)^2/p := by
  have b := combined a pm hd hp eq
  have pd := Nat.zero_lt_of_lt (mem_band.mp hd).1
  have c : 2*(j:ℝ)+1 ≤ (p:ℝ)^j := by exact_mod_cast count_bound j p h
  have z : ((p:ℝ)^j)*(p:ℝ) = d := by exact_mod_cast (by rw [eq,pow_succ] : p^j*p=d)
  have f : (2*(j:ℝ)+1)*M*(lg p)^2 ≤ (d:ℝ)*(M*(lg p)^2/p) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),← z]
    have w := mul_le_mul_of_nonneg_right c (show 0 ≤ M*(lg p)^2*(p:ℝ) by positivity)
    linarith
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pd : (0:ℝ)<d)
  rw [mul_add (d:ℝ) _ (_ / _)]
  exact b.trans (add_le_add le_rfl f)

theorem chain_φ (hp : Nat.Prime p) (eq : d = p^(j+1))
    (h : d ∣ p^q) :
    (p^q).totient = (p^q/d) * d.totient := by
  have e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (show p^(j+1) ∣ p^q by rwa [←eq])
  have y : 0 < q := by omega
  rw [eq,Nat.totient_prime_pow hp y,Nat.totient_prime_pow hp (Nat.succ_pos j),
    Nat.succ_sub_one,←mul_assoc]
  congr 1
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  rw [mul_assoc,← pow_succ p j,Nat.div_mul_cancel (by rwa [← eq] : p^(j+1) ∣ p^q),
    ←pow_succ,Nat.sub_add_cancel y]

theorem special_guard (a : Cap L k M μ) (pm : 0 ≤ M) (hd : d ∈ band L)
    (hp : Nat.Prime p) (h : 3 ≤ p) (eq : d = p^(j+1))
    (dv : d ∣ p^q) {G B : ℝ} (low : M*(lg p)^2/p < G)
    (main : (k:ℝ)*lg p ≤ B*(p^q).totient) :
    below μ d + above μ L d < G + (p^q/d:ℕ)*B := by
  have b := special_bill a pm hd hp h eq
  have pd := Nat.zero_lt_of_lt (mem_band.mp hd).1
  have pφ := Nat.totient_pos.mpr pd
  have c : (k:ℝ)*lg p / d.totient ≤ (p^q/d:ℕ)*B := by
    rw [div_le_iff₀ (by positivity)]
    rw [chain_φ hp eq dv,Nat.cast_mul] at main
    linarith
  linarith

end
end Shortest.Frequency
