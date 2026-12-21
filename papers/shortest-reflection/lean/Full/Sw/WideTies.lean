import Sw.WideWhole

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

variable {w : Seq ℝ} {Y : ℤ[X]} {u' v' : Biased.Bias n} {g' : Fin n → ℤ}
    {σ : ℤ} {V : Biased.Table n d} {a : Biased.Mode d Q}

open Criteria Criteria.Coins
variable {Y' : Fin n → ℤ} {W : Biased.Bias (m+m)}
  {A : Biased.Table (m+m) d} {Z : Fin (m+m) → ℤ}

theorem angle_tiny (pn : 2^5703028 ≤ n) : √(limit n) < exp (-21000) := by
  apply lt_of_pow_lt_pow_left₀ (n:=2) (by positivity)
  rw [Real.sq_sqrt (proper n),sq,←Real.exp_add]
  exact (paper_73_upper pn).trans (exp_lt_exp.mpr (by norm_num))

theorem untie (sg : σ=1 ∨ σ= -1) (p : 0 < Q)
    (small : ∀ i, |doubled (σ:ℝ) (angles (halfV σ A) a) i| < exp (-21000)) :
    angles (totalV σ A) a = doubled (σ:ℝ) (angles (halfV σ A) a) := by
  rw [←half_angle _ a p] at small
  rw [←half_angle _ a p,←half_angle _ a p]
  funext j
  revert j
  apply halves
  · intro i
    rw [doubled_left]
    rfl
  · intro i
    rw [centering,totalV_wave sg,doubled_right,doubled_right,centering]
    rcases sg with rfl|rfl
    · simp
    rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_one_mul]
    rcases center_neg_alt (Biased.phaseRow (halfV (-1) A) (halfAngle a p) i) with h|⟨h,_⟩
    · exact h
    have e := (small (leftOf i)).trans exp_small
    rw [doubled_left,centering,h] at e
    linarith [neg_le_abs ((-1:ℝ)/2)]

theorem whole_bar (hs : 2^5703028 ≤ n) (s : Interior n w bad) (V : Biased.Table n d)
    (co : Columns k 923521 V) (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (a : Biased.Mode d (modulus n))
    (h : variation (traceAt w n) (angles V a) ≤ cost n k) :
    InList k (angles V a) ∧ ∀ i, angles V a i ^ 2 ≤ limit n ∧ limit n < exp (-3952000) := by
  obtain ⟨z,t,_⟩ := charge_full s V co lo hi hs a h
  exact ⟨t,fun i => paper_73 hs (z i)⟩

theorem folded_bar (hs : 2^5703028 ≤ m+m) (s : Interior (m+m) w bad)
    (co : Columns k 923521 (totalV σ A)) (sg : σ=1 ∨ σ= -1)
    (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (a : Biased.Mode d (modulus (m+m)))
    (h : variation (avg σ (traceAt w (m+m))) (angles (halfV σ A) a) ≤ cost (m+m) k) :
    InList k (angles (totalV σ A) a) ∧
    (∀ i, angles (totalV σ A) a i ^ 2 ≤ limit (m+m) ∧ limit (m+m) < exp (-3952000)) ∧
    angles (totalV σ A) a = doubled (σ:ℝ) (angles (halfV σ A) a) := by
  obtain ⟨z,t,_⟩ := charge_folded s A co sg lo hi hs a h
  rw [untie sg (modulus_pos (enough hs)) (fun i => (z i).trans_lt (angle_tiny hs))]
  exact ⟨t,fun i => paper_73 hs (z i),rfl⟩

end Wide

end
end Shortest.Frequency
