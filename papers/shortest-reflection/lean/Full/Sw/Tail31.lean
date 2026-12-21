import Sw.Ratings
import Sw.Uniform

open Finset Block14
namespace Grid31

def bigAnti (w i : ℕ) : ℤ := if i < w then if i < w/2 then 31 else -31 else 0
def bigPal (w i : ℕ) : ℤ := (if i < w then 31 else 0) - w

variable {w h : ℕ}

theorem even_width (h : ℕ) : width h%2 = 0 ∧ width h ≤ 30 := by
  unfold width residue
  omega

theorem big_anti (e : w%2 = 0) (b : w ≤ 30) : Possible w 31 30 (-1) := by
  have law : Reflects w (-1) (bigAnti w) := by
    intro i hi
    simp only [bigAnti,mate,neg_one_mul]
    split_ifs <;> omega
  refine ⟨bigAnti w,⟨?_,?_,.inr law⟩,?_⟩
  · intro i hi
    simp only [Position,bigAnti,abs_le]
    split_ifs <;> omega
  · intro t _
    apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    unfold bigAnti
    split_ifs <;> decide
  · have eq : ∑ i ∈ range 31, bigAnti w i = ∑ i ∈ range 31, (-(bigAnti w i)) := by
      refine sum_bij' (fun i _ => mate w i) (fun i _ => mate w i)
        (fun i _ => mem_range.mpr (mate_lt w i))
        (fun i _ => mem_range.mpr (mate_lt w i))
        (fun i hi => mate_twice (by omega) (mem_range.mp hi))
        (fun i hi => mate_twice (by omega) (mem_range.mp hi)) ?_
      intro i hi
      rw [law i (mem_range.mp hi),neg_one_mul,neg_neg]
    rw [sum_neg_distrib] at eq
    omega

theorem big_pal (e : w%2 = 0) (b : w ≤ 30) : Possible w 31 30 1 := by
  refine ⟨bigPal w,⟨?_,?_,.inr ?_⟩,?_⟩
  · intro i hi
    simp only [Position,bigPal,abs_le]
    split_ifs <;> omega
  · intro t ht
    simp only [moment,bigPal,mul_sub,sum_sub_distrib,← sum_mul,Shortest.Frequency.totals]
    apply dvd_sub
    · apply dvd_sum
      intro i _
      apply dvd_mul_of_dvd_right
      split <;> decide
    · apply dvd_mul_of_dvd_left
      apply Int.ofNat_dvd.mpr
      have hg := Rays.one_factor (by decide : Nat.Prime 31) (m:=1)
        ⟨0,rfl⟩ (i:=t+1) (by omega) (by omega)
      exact hg
  · intro i hi
    simp only [bigPal,mate,one_mul]
    split_ifs <;> omega
  · have he : (∑ i ∈ range 31, if i < w then (31:ℤ) else 0) = ∑ _i ∈ range w, (31:ℤ) := by
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [show bigPal w = (fun i => (if i < w then (31:ℤ) else 0) - w) from rfl,
      sum_sub_distrib,he]
    simp
    ring

theorem tail (p : 23 ≤ h) : GridLine h := by
  have neg := big_anti (even_width h).1 (even_width h).2
  have pos := big_pal (even_width h).1 (even_width h).2
  rw [GridLine,show cap h=31 by unfold cap; omega]
  simp only [anyRate,antiRate,palRate,if_neg (show ¬h ≤ 22 by omega)]
  exact ⟨Rated (fun _ => pos.ordinary) (by omega), Rated (fun _ => neg) (by omega),
    Rated (fun _ => pos) (by omega)⟩

end Grid31
