import Sw.Far

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {p j k n u i b a r : ℕ}

theorem later31 (h : 3953437 ≤ p) (hp : Nat.Prime p) :
    (1028812880431:ℝ)*lg p < 5702914 * p.totient := by
  have g := endpoint (u:=5702914) (k:=1028812880431)
    (show 2 ≤ 3953437 by decide) h hp (le_refl 0)
    (show 3953437^797 ≤ 2^17466 by decide +kernel) (by decide)
  norm_num at g
  exact g

theorem later3 (h : 42473 ≤ p) (hp : Nat.Prime p) :
    (168781724:ℝ)*lg p < 61100 * p.totient := by
  have g := endpoint (u:=61100) (k:=168781724)
    (show 2 ≤ 42473 by decide) h hp (le_refl 0)
    (show 42473^8 ≤ 2^123 by decide) (by decide)
  norm_num at g
  exact g

theorem every31 (hp : Nat.Prime p) (h2 : p ≠ 2) (h31 : p ≠ 31)
    (h : cut31 j < p) :
    (1028812880431:ℝ)*lg p < 5704000 * (↑(p^(j+1)).totient:ℝ) := by
  cases j with
  | zero =>
    have g := endpoint (u:=5704000) (k:=1028812880431)
      (show 2 ≤ 3953354 by decide) (show 3953354 ≤ p from h) hp (le_refl 0)
      (show 3953354^12 ≤ 2^263 by decide +kernel) (by decide)
    norm_num at g ⊢
    exact g
  | succ j =>
    have g := out31 hp h2 h31 h (Nat.succ_pos j)
    push_cast at g
    linarith [Nat.cast_nonneg (α:=ℝ) (p^(j+1+1)).totient]

theorem every3 (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h : cut3 j < p) :
    (168781724:ℝ)*lg p < 61500 * (↑(p^(j+1)).totient:ℝ) := by
  cases j with
  | zero =>
    have g := endpoint (u:=61500) (k:=168781724)
      (show 2 ≤ 42410 by decide) (show 42410 ≤ p from h) hp (le_refl 0)
      (show 42410^5 ≤ 2^77 by decide) (by decide)
    norm_num at g ⊢
    exact g
  | succ j =>
    have g := out3 hp h2 h3 h (Nat.succ_pos j)
    push_cast at g
    linarith [Nat.cast_nonneg (α:=ℝ) (p^(j+1+1)).totient]

end
end Shortest.Frequency
