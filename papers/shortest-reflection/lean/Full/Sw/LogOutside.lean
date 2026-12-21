import Sw.LogInner

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve
set_option maxRecDepth 3000

theorem outer31 (hp : Nat.Prime p) (h2 : p ≠ 2) (h31 : p ≠ 31)
    (h : cut31 j < p) (j0 : 0 < j) :
    price (1028812880431:ℕ) j p < ((3946000:ℕ):ℝ) := by
  have t := hp.two_le
  by_cases hj : 11 ≤ j
  · exact external 3 11 1028812880431 3946000 1 (by decide) (by omega) hj (by decide +kernel)
  by_cases hj' : 8 ≤ j
  · have l : 3 < p := by
      have m : j=8 ∨ j=9 ∨ j=10 := by omega
      rcases m with rfl|rfl|rfl <;> exact h
    exact external 5 8 1028812880431 3946000 2 (by decide) (prev_gap (lo:=3) (by decide) l hp) hj' (by decide +kernel)
  by_cases g : 6 ≤ j
  · have l : 5 < p := by
      have m : j=6 ∨ j=7 := by omega
      rcases m with rfl|rfl <;> exact h
    exact external 7 6 1028812880431 3946000 2 (by decide) (prev_gap (lo:=5) (by decide) l hp) g (by decide +kernel)
  have f : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact external 1373 1 1028812880431 3946000 10 (by decide) (prev_gap (lo:=1367) (by decide +kernel) h hp) le_rfl (by decide +kernel)
  · exact external 109 2 1028812880431 3946000 6 (by decide) (prev_gap (lo:=107) (by decide +kernel) h hp) le_rfl (by decide +kernel)
  · have l : 31 < p := by
      have := prev_gap (lo:=29) (hi:=31) (by decide +kernel) h hp
      omega
    exact external 37 3 1028812880431 3946000 5 (by decide) (prev_gap (lo:=31) (by decide) l hp) le_rfl (by decide +kernel)
  · exact external 17 4 1028812880431 3946000 4 (by decide) (prev_gap (lo:=13) (by decide +kernel) h hp) le_rfl (by decide +kernel)
  · exact external 11 5 1028812880431 3946000 3 (by decide) (prev_gap (lo:=7) (by decide +kernel) h hp) le_rfl (by decide +kernel)

theorem outer3 (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h : cut3 j < p) (j0 : 0 < j) :
    price (168781724:ℕ) j p < ((38300:ℕ):ℝ) := by
  have t := hp.two_le
  by_cases hj : 5 ≤ j
  · exact external 5 5 168781724 38300 2 (by decide) (prev_gap (lo:=3) (by decide) (by omega) hp) hj (by decide +kernel)
  have f : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases f with rfl|rfl|rfl|rfl
  · exact external 149 1 168781724 38300 7 (by decide) (prev_gap (lo:=139) (by decide +kernel) h hp) le_rfl (by decide +kernel)
  · exact external 29 2 168781724 38300 4 (by decide) (prev_gap (lo:=23) (by decide +kernel) h hp) le_rfl (by decide +kernel)
  · exact external 11 3 168781724 38300 3 (by decide) (prev_gap (lo:=7) (by decide +kernel) h hp) le_rfl (by decide +kernel)
  · exact external 7 4 168781724 38300 2 (by decide) (prev_gap (lo:=5) (by decide +kernel) h hp) le_rfl (by decide +kernel)

theorem power_three (hp : Nat.Prime p) (dv : ¬ p^(j+1) ∣ small) (pos : 0 < j)
    (exc : p^(j+1) ≠ 6561) : price (168781724:ℕ) j p < ((38300:ℕ):ℝ) := by
  by_cases e : p = 2
  · subst p
    have low : 28 ≤ j := by rw [small_two] at dv; omega
    apply lt_of_le_of_lt _ (ceil 2 28 168781724 38300 1 (by decide) (by decide +kernel))
    rcases low.eq_or_lt with rfl|a
    · exact le_rfl
    exact (later _ (by norm_num) (by norm_num) a).le
  have t := hp.two_le
  have h := lt_of_not_ge (mt (small_cut hp (by omega)).mpr dv)
  by_cases x : p = 3
  · subst p
    have m : 8 ≤ j := by
      by_contra! h'
      by_cases last : j = 7
      · subst j
        exact exc rfl
      have := cut3_decreasing (show j ≤ 6 by omega)
      exact not_le_of_gt h ((show 3 ≤ cut3 6 by decide).trans this)
    exact external 3 8 168781724 38300 1 (by decide) le_rfl m (by decide +kernel)
  exact outer3 hp e x h pos

theorem power_thirty_one (hp : Nat.Prime p) (odd : 2 < p) (except : p ≠ 31)
    (dv : ¬ p^(j+1) ∣ large) (pos : 0 < j) :
    price (1028812880431:ℕ) j p < ((3946000:ℕ):ℝ) :=
  outer31 hp (by omega) except (lt_of_not_ge (mt (large_cut hp odd).mpr dv)) pos

end LogTest

end
end Shortest.Frequency
