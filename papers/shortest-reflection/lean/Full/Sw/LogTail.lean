import Sw.LogFixed

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve
set_option exponentiation.threshold 6000000

theorem addition (p : 0 < x) (q : 1 ≤ y) (a : (3953353:ℝ)*1000000 < x) :
    log (y*x+3953353) < log x + log y + 1/1000000 := by
  have b := zero_lt_one.trans_le q
  have h := Real.log_le_sub_one_of_pos (show 0 < (y*x+3953353)/(y*x) by positivity)
  have f : (y*x+3953353)/(y*x) < 1+1/1000000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [a,mul_le_mul_of_nonneg_right q p.le]
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul b.ne' p.ne'] at h
  linarith only [f,h]

theorem scale_gap (n : ℕ) (g : 0 < n) :
    log ((n:ℝ)*large+3953353) < log large + log n + 1/1000000 := by
  have a : 3953353*1000000 < large := lt_of_lt_of_le (by decide +kernel) largeProof.1
  apply addition
  · exact_mod_cast large_window.1
  · exact_mod_cast g
  exact_mod_cast a

theorem paper_50 :
    log (11*(large:ℝ)+3953353) - log 3953352/2 < price 1028811986701 0 3953353 ∧
    log (23*(large:ℝ)+3953353) - log 3953352/2 < price (1028811986701+6*29791) 0 3953353 := by
  have x := scale_gap 11 (by decide)
  have y := scale_gap 23 (by decide)
  have h := large_log.2
  have l := (integer (d:=3953352) (j:=21) (by decide) (by decide)).thousand
    (l:=15190) (u:=15191) (by decide +kernel) (by decide +kernel)
  have i := (integer (d:=11) (j:=3) (by decide) (by decide)).thousand
    (l:=2397) (u:=2398) (by decide +kernel) (by decide +kernel)
  have j := (integer (d:=23) (j:=4) (by decide) (by decide)).thousand
    (l:=3135) (u:=3136) (by decide +kernel) (by decide +kernel)
  have w := (integer (d:=3953353) (j:=21) (by decide) (by decide)).1
  have m : (15190074637:ℝ)*10^9 < low 3953353 21 :=
    by exact_mod_cast (show 15190074637*10^9 < low 3953353 21 by decide +kernel)
  have z := m.trans_le w
  norm_num only [scale,Nat.cast_ofNat,Nat.cast_pow] at z
  simp only [Nat.cast_ofNat] at i j l x y
  norm_num only [price,pow_zero,one_mul,show (3953353:ℝ)-1=3953352 by norm_num]
  constructor
  · linarith only [i.2,l.1,x,h,z]
  linarith only [j.2,l.1,y,h,z]

end LogTest

end
end Shortest.Frequency
