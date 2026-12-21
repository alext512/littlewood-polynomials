import Sw.Halves

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

def SymInt (m : ℕ) (σ : ℤ) (x : Fin (m+m) → ℤ) : Prop :=
  ∀ i, (4:ℤ) ∣ x (leftOf i) - σ*x (rightOf i)

def avg (σ : ℤ) (w : Biased.Bias (m+m)) : Biased.Bias m :=
  fun i => (w (leftOf i)+σ*w (rightOf i))/2

def avgZ (σ : ℤ) (x : Fin (m+m) → ℤ) (i : Fin m) :=
  (x (leftOf i)+σ*x (rightOf i))/2

theorem avg_bd (sg : σ=1 ∨ σ= -1) (b : Biased.bounded w) :
    Biased.bounded (avg σ w) := by
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (b (leftOf i))
  obtain ⟨rl,ru⟩ := abs_le.mp (b (rightOf i))
  rw [avg,abs_le]
  rcases sg with rfl|rfl <;> norm_num <;> constructor <;> linarith

variable {X : Fin (m+m) → ℤ}

theorem SymInt.twice (p : SymInt m σ X) (i : Fin m) :
    2*avgZ σ X i = X (leftOf i)+σ*X (rightOf i) := by
  obtain ⟨v,e⟩ := p i
  rw [avgZ]
  omega

theorem SymInt.odd (p : SymInt m σ X) (t : OddAt X) : OddAt (avgZ σ X) := by
  intro i
  have a := t (leftOf i)
  have e := p i
  have b := p.twice i
  omega

theorem avg_dot (w : Biased.Bias (m+m)) (u : Biased.Bias m) (σ : ℤ) :
    ∑ i, w i*doubled (σ:ℝ) u i = 2 * ∑ i, avg σ w i*u i := by
  rw [pair_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [doubled_left,doubled_right,avg]
  ring

theorem SymInt.dot (p : SymInt m σ X) (u : Biased.Bias m) :
    ∑ i, (X i:ℝ)*doubled (σ:ℝ) u i = 2 * ∑ i, (avgZ σ X i:ℝ)*u i := by
  rw [pair_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [doubled_left,doubled_right,←mul_assoc 2]
  have e : (2:ℝ)*(avgZ σ X i:ℝ) = X (leftOf i)+(σ:ℝ)*X (rightOf i) := by
    exact_mod_cast p.twice i
  rw [e]
  ring

theorem avg_equal (p : SymInt m σ X)
    (e : ∑ i, w i*doubled (σ:ℝ) u i = ∑ i, (X i:ℝ)*doubled (σ:ℝ) u i) :
    ∑ i, avg σ w i*u i = ∑ i, (avgZ σ X i:ℝ)*u i := by
  rw [avg_dot,p.dot] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

end
end Shortest.Frequency
