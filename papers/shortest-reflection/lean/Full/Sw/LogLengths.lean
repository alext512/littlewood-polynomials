import Sw.LogCellsFull
import Sw.Windows

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve
set_option exponentiation.threshold 6000000

theorem Bound.thousand (v : Bound x a b) (h : l*scale < 1000*a)
    (u' : 1000*b < u*scale) : (l:ℝ)/1000 < log x ∧ log x < u/1000 := by
  have g : (l:ℝ)*scale < 1000*a := by exact_mod_cast h
  have m : (1000:ℝ)*b < u*scale := by exact_mod_cast u'
  constructor
  · apply lt_of_mul_lt_mul_left _ scale_pos.le
    linarith only [v.1,g]
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  linarith only [v.2,m]

theorem paper_11 : 42407 < log (small:ℝ) ∧ log (small:ℝ) < 42409 ∧
    42391 < log ((3:ℝ)^38587) ∧ log ((3:ℝ)^38587) < 42393 := by
  have b := block smallBox.l smallBox.u smallBox.e 149
    smallProof.1 smallProof.2.1 (by decide) (by decide) (by decide) (by decide)
  have f := b.natural (l:=42407) (u:=42409) (by decide +kernel) (by decide +kernel)
  have g := ((integer (j:=1) (d:=3) (by decide) (by decide)).pow 38587).natural
    (l:=42391) (u:=42393) (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat] at f g
  exact ⟨f.1,f.2,g⟩

theorem large_log : 3953038104/1000 < log (large:ℝ) ∧ log (large:ℝ) < 3953038105/1000 := by
  have b := block largeBox.l largeBox.u largeBox.e 149
    largeProof.1 largeProof.2.1 (by decide) (by decide) (by decide) (by decide)
  simpa only [Nat.cast_ofNat] using b.thousand (l:=3953038104) (u:=3953038105) (by decide +kernel) (by decide +kernel)

theorem precise_two : 693147180559945/10^15 < log 2 ∧ log 2 < 693147180559946/10^15 := by
  have a : (693147180559945000:ℝ) ≤ baseTwo :=
    by exact_mod_cast (show 693147180559945000 ≤ baseTwo by decide +kernel)
  have b : ((baseTwo+32:ℕ):ℝ) < 693147180559946000 :=
    by exact_mod_cast (show baseTwo+32 < 693147180559946000 by decide +kernel)
  have c := two
  have l := a.trans c.1
  have u := c.2.trans_lt b
  have m : (693147180559945000:ℝ) < baseTwo :=
    by exact_mod_cast (show 693147180559945000 < baseTwo by decide +kernel)
  have r := m.trans_le c.1
  norm_num [scale] at l u r
  constructor <;> linarith only [r,u]

end LogTest

end
end Shortest.Frequency
