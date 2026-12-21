import Residues.Assembly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset
namespace Residues
noncomputable section

/-- Conditions after extension by zero. No global positive lower bound
on l is required. -/
def Slack (ρ : ℝ) (v l : Seq ℝ) :=
  ∀ j, 0 ≤ l j ∧ |v j| ≤ 1-ρ ∧ |v j| + l j ≤ 1

variable {ρ : ℝ} {J m : ℕ} {ms : List ℕ} {v l : Seq ℝ}

theorem average_slack (hm : 0 < m) (b : Slack ρ v l) :
    Slack ρ (average J m v) (average J m l) := by
  intro j
  rw [average_value,average_value]
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let i := fun d : ℕ => j-(d:ℤ)*J
  have ab := abs_sum_le_sum_abs (fun d => v (i d)) (range m)
  have bd := sum_le_card_nsmul (range m) (fun d => |v (i d)|) (1-ρ)
    (fun d _ => (b (i d)).2.1)
  have both := sum_le_card_nsmul (range m) (fun d => |v (i d)| + l (i d)) 1
    (fun d _ => (b (i d)).2.2)
  rw [card_range,nsmul_eq_mul] at bd
  rw [sum_add_distrib,card_range,nsmul_eq_mul,mul_one] at both
  rw [abs_div,abs_of_pos pos]
  refine ⟨div_nonneg (sum_nonneg (fun d _ => (b (i d)).1)) pos.le,?_,?_⟩
  · rw [div_le_iff₀ pos,mul_comm]
    exact ab.trans bd
  · rw [← add_div,div_le_iff₀ pos,one_mul]
    exact (add_le_add_right ab _).trans both

theorem chain_slack (pos : Positive ms) (h : Slack ρ v l) :
    Slack ρ (chain J ms v) (chain J ms l) := by
  induction ms generalizing v l with
  | nil => exact h
  | cons n ns ih =>
    exact ih (tail_positive pos) (average_slack (pos n List.mem_cons_self) h)

variable {S : ℝ} {R : Finset ℕ} {g : ℕ → ℕ → ℝ} {A : ℕ → ℝ}

/-- The finite sup-norm budget of (52) via any valid upper bounds. -/
def Budget (R : Finset ℕ) (g : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (S : ℝ) :=
  (∀ p ∈ R, ∀ i < p, |g p i| ≤ A p) ∧ ∑ p ∈ R, A p ≤ S/2

theorem corrections_bound (pr : ∀ p ∈ R, 0 < p) (b : Budget R g A S) (i : ℤ) :
    |corrections R g i| ≤ S/2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans b.2)
  exact fun p hp => b.1 p hp _ (res_lt (pr p hp) _)

theorem radius (pos : Positive ms) (pr : ∀ p ∈ R, 0 < p)
    (h : Slack ρ v l) (budget : Budget R g A S) (hs : 0 < S) (j : ℤ) :
    |output J ms R g S v l j| ≤ 1-ρ/2 := by
  obtain ⟨nz,hv,hl⟩ := chain_slack (J := J) pos h j
  have adj : |corrections R g j / S| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [corrections_bound pr budget j]
  rw [output,Finsupp.add_apply,modulate_value]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg nz]
  linarith only [mul_le_mul_of_nonneg_left adj nz,hv,hl]

end
end Residues
