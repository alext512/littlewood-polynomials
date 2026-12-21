import Sw.Reindex

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m : ℕ}

theorem log_minor (h : 2 ≤ d) (u : lg d ≤ m) (b : 4*m*(m-1) ≤ 5*d)
    (pm : 1 ≤ m) : 4*lg d*(lg d-1) ≤ 5*d := by
  have b' : 4*(m:ℝ)*(m-1) ≤ 5*d := by
    have e : ((m-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub pm,Nat.cast_one]
    rw [← e]; exact_mod_cast b
  have a : 1 ≤ lg d := by rw [← lg_two]; exact lg_le h
  exact le_trans (mul_le_mul (by linarith : 4*lg d ≤ 4*(m:ℝ)) (by linarith)
    (by linarith) (by positivity)) b'

theorem log_area (d : ℕ) (h : 2 ≤ d) : 4*lg d*(lg d-1) ≤ 5*d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have u (m : ℕ) (l : d ≤ 2^m) : lg d ≤ m := (lg_le l).trans (lg_bin _).le
    by_cases c : d ≤ 4
    · exact log_minor h (u 2 c) (by omega) (by decide)
    by_cases a : d ≤ 8
    · exact log_minor h (u 3 a) (by omega) (by decide)
    by_cases g : d = 9
    · subst d
      have l := lg_le (show 9^2 ≤ 2^7 by decide)
      rw [lg_pow,lg_bin] at l
      norm_num at l ⊢
      nlinarith [lg_pos 9]
    by_cases f : d ≤ 16
    · exact log_minor h (u 4 f) (by omega) (by decide)
    by_cases z : d ≤ 32
    · exact log_minor h (u 5 z) (by omega) (by decide)
    let e := (d+1)/2
    have p : 2^4 ≤ e := by unfold e; omega
    have s := ih e (by unfold e; omega) (by omega)
    have l := lg_le p
    rw [lg_bin] at l
    have q := lg_le (show d ≤ 2*e by unfold e; omega)
    rw [lg_mul (by decide) (by omega),lg_two] at q
    have y : 1 ≤ lg d := by rw [←lg_two]; exact lg_le h
    have b : 2*(e:ℝ) ≤ d+1 := by exact_mod_cast (show 2*e ≤ d+1 by unfold e; omega)
    norm_num at l
    have r := mul_le_mul (show lg d ≤ lg e+1 by linarith)
      (show lg d-1 ≤ lg e by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg (lg e-4)]

end
end Shortest.Frequency
