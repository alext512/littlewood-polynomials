import Sw.Centers

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d n k q L j p C G i : ℕ} {μ : ℕ → ℕ} {T M : ℝ}

theorem internal (a : Cap L k M μ) (r : Restriction L k q n G μ)
    (s : Setting L k q n G T M) (hT : 0 < T)
    (hd : d ∈ band L) (hp : Nat.Prime p) (e : d = p^(j+1))
    (size : d < 2^i) (exc : ¬d ∣ q)
    (cost : ((k:ℝ)+2*M*lg L)*i ≤ T*C) :
    d.totient * μ d ≤ C := by
  by_cases z : μ d = 0
  · rw [z,mul_zero]; exact Nat.zero_le _
  obtain ⟨l,u⟩ := mem_band.mp hd
  have po := orders_mem.mpr (show 0 < d ∧ d ≤ L by omega)
  have ex : base k q d < μ d := by rw [base,if_neg l.ne',if_neg exc]; omega
  have b := (spent s r po ex).trans (outer_bill a s.money hd hp e)
  have t := Nat.totient_pos.mpr (orders_mem.mp po).1
  rw [le_div_iff₀ (by positivity)] at b
  have le : p ≤ d := by rw [e]; exact Nat.le_self_pow (by omega) _
  have g : lg p ≤ i := (lg_le (le.trans size.le)).trans (lg_bin _).le
  have w := mul_le_mul_of_nonneg_left g
    (add_nonneg (Nat.cast_nonneg k) (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.money) (lg_pos L)))
  have o : T*((d.totient:ℝ)*μ d) ≤ T*C := by linarith
  exact_mod_cast le_of_mul_le_mul_left o hT

theorem away {r m : ℕ} (p' : Nat.Prime r) (ne : p ≠ r) (hp : Nat.Prime p)
    (e : d = p^(j+1)) (dv : q ∣ r^m) : ¬d ∣ q := by
  intro h
  have b : p ∣ d := by rw [e,pow_succ]; exact dvd_mul_left _ _
  exact ne ((Nat.prime_dvd_prime_iff_eq hp p').mp (hp.dvd_of_dvd_pow (b.trans (h.trans dv))))

end
end Shortest.Frequency
