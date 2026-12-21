import Sw.LogFixed
import Sw.CutLaw

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve
set_option maxRecDepth 4000

theorem internal_three_strong (hp : Nat.Prime p) (odd : 2 < p)
    (div : p^(j+1) ∣ small) (sm : j = 0 → p ≤ 4096) :
    ((42412:ℕ):ℝ) < price (168779537:ℕ) j p := by
  have h := (small_cut hp odd).mp div
  have lt : j < 7 := by
    by_contra! no
    have := h.trans (cut3_decreasing no)
    exact not_le_of_gt (by decide : cut3 7 < 2) (odd.le.trans this)
  interval_cases j
  · exact internal 4096 0 168779537 42412 12 odd (sm rfl) (by decide +kernel)
  · exact internal 139 1 168779537 42412 7 odd h (by decide +kernel)
  · exact internal 23 2 168779537 42412 4 odd h (by decide +kernel)
  · exact internal 7 3 168779537 42412 2 odd h (by decide +kernel)
  · exact internal 5 4 168779537 42412 2 odd h (by decide +kernel)
  · exact internal 3 5 168779537 42412 1 odd h (by decide +kernel)
  · exact internal 3 6 168779537 42412 1 odd h (by decide +kernel)

theorem internal_three (hp : Nat.Prime p) (odd : 2 < p) (div : p^(j+1) ∣ small) :
    ((42406:ℕ):ℝ) < price (168779537:ℕ) j p := by
  by_cases a : j = 0
  · subst j
    exact internal 42409 0 168779537 42406 15 odd ((small_cut hp odd).mp div) (by decide +kernel)
  exact lt_trans (by norm_num : ((42406:ℕ):ℝ) < 42412)
    (by simpa only [Nat.cast_ofNat] using internal_three_strong hp odd div (by intro h; contradiction))

theorem internal_thirty_one (hp : Nat.Prime p) (odd : 2 < p) (div : p^(j+1) ∣ large)
    (edge : p^(j+1) ≠ 3953353) : ((3953043:ℕ):ℝ) < price (1028811986701:ℕ) j p := by
  have h := (large_cut hp odd).mp div
  have lt : j < 11 := by
    by_contra! no
    have := h.trans (cut31_decreasing no)
    exact not_le_of_gt (by decide : cut31 11 < 2) (odd.le.trans this)
  interval_cases j
  · change p ≤ 3953353 at h
    simp only [zero_add,pow_one] at edge
    have f : p ≤ 3953317 := by
      by_contra! m
      exact gap m (lt_of_le_of_ne h edge) hp
    exact internal 3953317 0 1028811986701 3953043 21 odd f (by decide +kernel)
  · exact internal 1367 1 1028811986701 3953043 10 odd h (by decide +kernel)
  · exact internal 107 2 1028811986701 3953043 6 odd h (by decide +kernel)
  · exact internal 29 3 1028811986701 3953043 4 odd h (by decide +kernel)
  · exact internal 13 4 1028811986701 3953043 3 odd h (by decide +kernel)
  · exact internal 7 5 1028811986701 3953043 2 odd h (by decide +kernel)
  · exact internal 5 6 1028811986701 3953043 2 odd h (by decide +kernel)
  · exact internal 5 7 1028811986701 3953043 2 odd h (by decide +kernel)
  · exact internal 3 8 1028811986701 3953043 1 odd h (by decide +kernel)
  · exact internal 3 9 1028811986701 3953043 1 odd h (by decide +kernel)
  · exact internal 3 10 1028811986701 3953043 1 odd h (by decide +kernel)

end LogTest

end
end Shortest.Frequency
