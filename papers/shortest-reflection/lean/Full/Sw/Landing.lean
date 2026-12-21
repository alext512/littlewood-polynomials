import Sw.TargetRow

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Biased
variable {s : Frame} {n m k G r d L : ℕ} {u w : Bias m}
  {x y g : Fin m → ℤ} {V : Table m d} {a : Mode d L}

def rowRound (V : Table m d) (L : ℕ) : Rounding m d L :=
  fun a i => -⌊phaseRow V a i + 1/2⌋
def frac (V : Table m d) (a : Mode d L) : Bias m := residual V (rowRound V L) a

theorem frac_near (V : Table m d) (a : Mode d L) (i : Fin m) : |frac V a i| ≤ 1/2 := by
  have p := Int.floor_le (phaseRow V a i + 1/2)
  have q := Int.lt_floor_add_one (phaseRow V a i + 1/2)
  simp only [frac,residual,rowRound,Int.cast_neg]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem frac_succ (V : Table m d) (x : Fin m → ℤ) (a : Mode d L) (i : Fin m) :
    frac (raised V x) a i.succ = frac V a i := by
  simp only [frac,residual,rowRound,phaseRow,raised_succ]

theorem frac_energy (V : Table m d) (w : Bias m) (x : Fin m → ℤ) (a : Mode d L) :
    Biased.energy (headed w) (frac (raised V x) a) = Biased.energy w (frac V a) := by
  rw [Biased.energy,Fin.sum_univ_succ]
  simp [Biased.energy,frac_succ,variance]

theorem headed_dot (V : Table m d) (a : Mode d L)
    (eq : ∑ i, w i*frac V a i = ∑ i, (x i:ℝ)*frac V a i) :
    ∑ i, headed w i*frac (raised V x) a i =
      ∑ i, (↑(headed (α:=ℤ) x i):ℝ)*frac (raised V x) a i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun i => (↑(headed (α:=ℤ) x i):ℝ)*frac (raised V x) a i)]
  simp only [headed_zero,headed_succ,frac_succ,Int.cast_one,eq]

def OddAt (x : Fin m → ℤ) : Prop := ∀ j, (2:ℤ) ∣ x j-1

theorem OddAt.headed (h : OddAt x) : OddAt (Shortest.Frequency.headed x) := by
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i => rw [headed_succ]; exact h i

theorem dot_even (h : OddAt x) (g : Fin m → ℤ) :
    ∃ z : ℤ, (∑ i, (x i:ℝ)*(g i:ℝ)) - ∑ i, (g i:ℝ) = 2*z := by
  have q : (2:ℤ) ∣ (∑ i, x i*g i) - ∑ i, g i := by
    rw [←sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [←sub_one_mul]
    exact dvd_mul_of_dvd_left (h i) _
  obtain ⟨z,e⟩ := q
  exact ⟨z,by exact_mod_cast e⟩

theorem odd_phase (a : Mode d L) (p : OddAt x) (e : ∀ i, reading V x i = 0)
    (eq : ∑ i, w i * frac V a i = ∑ i, (x i:ℝ)*frac V a i) :
    ∃ z : ℤ, (∑ i, w i*frac V a i) - ∑ i, (rowRound V L a i:ℝ) = 2*z := by
  rw [eq]
  simp only [frac,residual,mul_add,sum_add_distrib,phase_zero e a,zero_add]
  exact dot_even p _

theorem forced_row {s : Biased.Sample m} (pos : 0 < Biased.weight w s) (j : Fin m)
    (extr : |w j|=1) : (sign (s j):ℝ) = w j := by
  have z : tilt (w j) (s j) ≠ 0 := by
    intro eq
    exact pos.ne' (prod_eq_zero (f:=fun i => tilt (w i) (s i)) (mem_univ j) eq)
  simp only [tilt,sign] at z ⊢
  rcases eq_or_eq_neg_of_abs_eq (extr.trans (abs_one : |(1:ℝ)|=1).symm) with h|h <;>
    rw [h] at z ⊢ <;> cases b : s j <;> simp [b] at z ⊢

end
end Shortest.Frequency
