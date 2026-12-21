import Sw.Edge

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

set_option maxRecDepth 3000
variable {p j k n u i b a r : ℕ}

theorem out31 (hp : Nat.Prime p) (h2 : p ≠ 2) (h31 : p ≠ 31)
    (h : cut31 j < p) (j0 : 0 < j) :
    ((1028812880431:ℕ):ℝ)*lg p < ((5693000:ℕ):ℝ) * (p^(j+1)).totient := by
  have t := hp.two_le
  by_cases hj : 11 ≤ j
  · exact endpoint (show 2 ≤ 3 by decide) (by omega) hp hj
      (show 3^3 ≤ 2^5 by decide) (by decide)
  by_cases hj' : 8 ≤ j
  · have l : 3 < p := by
      have m : j=8 ∨ j=9 ∨ j=10 := by omega
      rcases m with rfl|rfl|rfl <;> exact h
    exact endpoint (show 2 ≤ 5 by decide) (prev_gap (lo:=3) (by decide) l hp) hp hj'
      (show 5^1 ≤ 2^3 by decide) (by decide)
  by_cases g : 6 ≤ j
  · have l : 5 < p := by
      have m : j=6 ∨ j=7 := by omega
      rcases m with rfl|rfl <;> exact h
    exact endpoint (show 2 ≤ 7 by decide) (prev_gap (lo:=5) (by decide) l hp) hp g
      (show 7^1 ≤ 2^3 by decide) (by decide)
  have f : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact endpoint (show 2 ≤ 1373 by decide) (prev_gap (lo:=1367) (by decide +kernel) h hp) hp le_rfl
      (show 1373^59 ≤ 2^615 by decide +kernel) (by decide)
  · exact endpoint (show 2 ≤ 109 by decide) (prev_gap (lo:=107) (by decide +kernel) h hp) hp le_rfl
      (show 109^1 ≤ 2^7 by decide) (by decide)
  · have l : 31 < p := by
      have := prev_gap (lo:=29) (hi:=31) (by decide +kernel) h hp
      omega
    exact endpoint (show 2 ≤ 37 by decide) (prev_gap (lo:=31) (by decide) l hp) hp le_rfl
      (show 37^1 ≤ 2^6 by decide) (by decide)
  · exact endpoint (show 2 ≤ 17 by decide) (prev_gap (lo:=13) (by decide +kernel) h hp) hp le_rfl
      (show 17^1 ≤ 2^5 by decide) (by decide)
  · exact endpoint (show 2 ≤ 11 by decide) (prev_gap (lo:=7) (by decide +kernel) h hp) hp le_rfl
      (show 11^1 ≤ 2^4 by decide) (by decide)

theorem out3 (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h : cut3 j < p) (j0 : 0 < j) :
    ((168781724:ℕ):ℝ)*lg p < ((55258:ℕ):ℝ) * (p^(j+1)).totient := by
  have t := hp.two_le
  by_cases hj : 5 ≤ j
  · exact endpoint (show 2 ≤ 5 by decide) (prev_gap (lo:=3) (by decide) (by omega) hp) hp hj
      (show 5^1 ≤ 2^3 by decide) (by decide)
  have f : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases f with rfl|rfl|rfl|rfl
  · exact endpoint (show 2 ≤ 149 by decide) (prev_gap (lo:=139) (by decide +kernel) h hp) hp le_rfl
      (show 149^41 ≤ 2^296 by decide +kernel) (by decide)
  · exact endpoint (show 2 ≤ 29 by decide) (prev_gap (lo:=23) (by decide +kernel) h hp) hp le_rfl
      (show 29^1 ≤ 2^5 by decide) (by decide)
  · exact endpoint (show 2 ≤ 11 by decide) (prev_gap (lo:=7) (by decide +kernel) h hp) hp le_rfl
      (show 11^1 ≤ 2^4 by decide) (by decide)
  · exact endpoint (show 2 ≤ 7 by decide) (prev_gap (lo:=5) (by decide +kernel) h hp) hp le_rfl
      (show 7^1 ≤ 2^3 by decide) (by decide)

end
end Shortest.Frequency
