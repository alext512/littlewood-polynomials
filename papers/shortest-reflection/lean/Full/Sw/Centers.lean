import Sw.Guard
import Sw.Both

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d n k q j : ℕ} {μ : ℕ → ℕ}

theorem log_num {p x y : ℕ} (e : p^x ≤ 2^y) : (x:ℝ)*lg p ≤ y := by
  have b := lg_le e
  rwa [lg_pow,lg_bin] at b

theorem special_31 (a : Cap (2^88) k 725000 μ) (k0 : k ≤ 1028812880431)
    (r : Restriction (2^88) k q n 2851000 μ)
    (nd : 5703028 ≤ lg n) (hd : d ∈ band (2^88)) (eq : d = 31^(j+1)) (l : 0 < μ d) :
    d ∣ 31^4 ∧ μ d ≤ 31^4/d := by
  have hp : Nat.Prime 31 := by decide
  have ub := log_num (show 31^3646 ≤ 2^18063 by decide +kernel)
  norm_num at ub
  have bound : lg 31 ≤ 5 := by linarith
  have low := lg_pos 31
  have m := a.bound d hd
  rw [show charge d = lg 31 by rw [eq,charge_pow hp]] at m
  have cost : (d:ℝ) ≤ 725000*lg 31 :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right d l) m
  have dv : d ∣ 31^4 := by
    rw [eq]
    apply pow_dvd_pow
    by_contra! h
    have e := Nat.pow_le_pow_right (by decide : 0 < 31) (show 5 ≤ j+1 by omega)
    rw [← eq] at e
    have b : (31:ℝ)^5 ≤ d := by exact_mod_cast e
    linarith
  have p := first_quot dv (show 0 < 31^4 by decide)
  have size := log_num (show (12*31^4)^1 ≤ 2^24 by decide)
  rw [Nat.cast_one,one_mul] at size
  push_cast at size
  refine ⟨dv,guard r hd (Nat.div_mul_cancel dv) p (B:=5703000) (H:=2850800)
    (by norm_num) (by norm_num; linarith) (by rw [lg_bin]; norm_num; linarith)
    (by rw [lg_bin]; norm_num) ?_⟩
  apply special_guard a (by norm_num) hd hp (by decide) eq dv
  · have c := mul_le_mul bound bound low (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  · have c := mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ 1028812880431 by exact_mod_cast k0) low
    rw [Nat.totient_prime_pow hp (by decide : 0 < 4)]
    norm_num
    linarith

theorem special_3 (a : Cap (2^88) k 11400 μ) (k0 : k ≤ 168781724)
    (r : Restriction (2^88) k q n 30200 μ)
    (nd : 61181 ≤ lg n) (hd : d ∈ band (2^88)) (eq : d = 3^(j+1)) (l : 0 < μ d) :
    d ∣ 3^8 ∧ μ d ≤ 3^8/d := by
  have hp : Nat.Prime 3 := by decide
  have ub := log_num (show 3^306 ≤ 2^485 by decide +kernel)
  norm_num at ub
  have bound : lg 3 ≤ 8/5 := by linarith
  have low := lg_pos 3
  have m := a.bound d hd
  rw [show charge d = lg 3 by rw [eq,charge_pow hp]] at m
  have cost : (d:ℝ) ≤ 11400*lg 3 :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right d l) m
  have dv : d ∣ 3^8 := by
    rw [eq]
    apply pow_dvd_pow
    by_contra! h
    have e := Nat.pow_le_pow_right (by decide : 0 < 3) (show 9 ≤ j+1 by omega)
    rw [← eq] at e
    have b : (3:ℝ)^9 ≤ d := by exact_mod_cast e
    linarith
  have p := first_quot dv (show 0 < 3^8 by decide)
  have size := log_num (show (12*3^8)^1 ≤ 2^17 by decide)
  rw [Nat.cast_one,one_mul] at size
  push_cast at size
  refine ⟨dv,guard r hd (Nat.div_mul_cancel dv) p (B:=61160) (H:=30000)
    (by norm_num) (by norm_num; linarith) (by rw [lg_bin]; norm_num; linarith)
    (by rw [lg_bin]; norm_num) ?_⟩
  apply special_guard a (by norm_num) hd hp (by decide) eq dv
  · have c := mul_le_mul bound bound low (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  · have c := mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ 168781724 by exact_mod_cast k0) low
    rw [Nat.totient_prime_pow hp (by decide : 0 < 8)]
    norm_num
    linarith

end
end Shortest.Frequency
