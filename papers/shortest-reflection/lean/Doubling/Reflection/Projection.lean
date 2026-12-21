import Reflection.Pivots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace Reflection

/-- Subtract the literal mean of the three class sums in the same block. -/
noncomputable def avg (l : ℕ) (R : ℕ → ℤ) (i : ℕ) : ℝ :=
  (↑(R i + R (i+l) + R (i+2*l)) : ℝ) / 3

noncomputable def project (l : ℕ) (R : ℕ → ℤ) (j : ℕ) : ℝ :=
  (R j : ℝ) - avg l R (j%l)

def Peak (l : ℕ) (c : ℤ) (R : ℕ → ℤ) :=
  ∀ j < 3*l, |project l R j| ≤ 12*(c : ℝ)

theorem one_entry {a b c d : ℤ} (hc : 0 ≤ c) (hd : |d| ≤ 18)
    (e : 3*a - b = 2*c*d) : |(a : ℝ) - (b : ℝ)/3| ≤ 12*(c : ℝ) := by
  obtain ⟨neg,pos⟩ := abs_le.mp hd
  have lo : -36*c ≤ 3*a-b := by nlinarith
  have hi : 3*a-b ≤ 36*c := by nlinarith
  have g : -36*(c : ℝ) ≤ 3*(a : ℝ)-b := by exact_mod_cast lo
  have h : 3*(a : ℝ)-b ≤ 36*(c : ℝ) := by exact_mod_cast hi
  rw [abs_le]
  constructor <;> linarith

theorem three_entries {u v w c : ℤ} {x : Coord} (hc : 0 ≤ c) (h : Close x)
    (e : coords u v w = times (2*c) x) :
    let M := (↑(u+v+w) : ℝ)/3
    |(u : ℝ) - M| ≤ 12*(c : ℝ) ∧ |(v : ℝ) - M| ≤ 12*(c : ℝ) ∧
      |(w : ℝ) - M| ≤ 12*(c : ℝ) := by
  have a : u-w = 2*c*x.1 := congrArg Prod.fst e
  have b : v-w = 2*c*x.2 := congrArg Prod.snd e
  have d : |-(x.1+x.2)| ≤ 18 := by rw [abs_neg]; exact h.2.2
  exact ⟨one_entry hc h.1 (by linear_combination 2*a-b),
    one_entry hc h.2.1 (by linear_combination 2*b-a),
    one_entry hc d (by linear_combination -a-b)⟩

theorem projection {l : ℕ} {R : ℕ → ℤ} {X : Family} {c : ℤ}
    (hc : 0 ≤ c) (rep : Represents l c R X) (small : ∀ i < l, Close (X i)) :
    Peak l c R := by
  intro j hj
  have e : j = j%l ∨ j = j%l+l ∨ j = j%l+2*l := by
    have q : j/l < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < l)).mpr hj
    have d := Nat.mod_add_div j l
    have small : ∀ t : ℕ, t < 3 → t = 0 ∨ t = 1 ∨ t = 2 := by intro t ht; omega
    rcases small _ q with v|v|v <;> rw [v] at d <;> omega
  have hi := Nat.mod_lt j (show 0 < l by omega)
  have bd := three_entries hc (small _ hi) (rep _ hi)
  unfold project
  rcases e with eq|eq|eq
  · exact (congrArg (fun z => |(R z : ℝ) - avg l R (j%l)|) eq).trans_le bd.1
  · exact (congrArg (fun z => |(R z : ℝ) - avg l R (j%l)|) eq).trans_le bd.2.1
  · exact (congrArg (fun z => |(R z : ℝ) - avg l R (j%l)|) eq).trans_le bd.2.2

end Reflection
