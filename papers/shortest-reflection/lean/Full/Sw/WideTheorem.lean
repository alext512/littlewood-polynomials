import Sw.WideChance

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

theorem full (s : Interior n w bad) (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (pn : 2^5703028 ≤ n) (eq : Aligned frame31 k n w Y) (p : Parity n Y) :
    Certificate n k (modulus n) (joint n k 923521) (traceAt w n) (valuesOf Y n) := by
  have t := joint_columns n k 923521
  have kp := lt_of_lt_of_le (by decide : 0 < 725000) lo
  exact certificate (modulus_pos (enough pn)) (count_cost n k) pn hi s.bounded
    (col_budget (enough pn) kp hi) (fun i => p.sign _ i.isLt)
    (Columns.agreement (s:=frame31) t kp eq) (clears s _ t lo hi pn eq)

theorem folded (s : Interior (m+m) w bad) (sg : σ=1 ∨ σ= -1) (lo : 725000 ≤ k)
    (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ m+m)
    (eq : Aligned frame31 k (m+m) w Y) (p : Parity (m+m) Y)
    (ok : SymInt m σ (valuesOf Y (m+m))) :
    Certificate (m+m) k (modulus (m+m)) (halfV σ (joint (m+m) k 923521))
      (avg σ (traceAt w (m+m))) (avgZ σ (valuesOf Y (m+m))) := by
  have t : Columns k 923521 (totalV σ (joint (m+m) k 923521)) :=
    mirror_columns (joint_columns _ _ _) (joint_back _ _ _) _
  have kp := lt_of_lt_of_le (by decide : 0 < 725000) lo
  exact certificate (modulus_pos (enough pn)) (count_cost (m+m) k) pn hi (avg_bd sg s.bounded)
    (mirror_budget (enough pn) kp hi sg) (ok.odd (fun i => p.sign _ i.isLt))
    (compressed_agreement (s:=frame31) sg kp t ok eq) (mirrored s t sg lo hi pn eq ok)

theorem reflection (s : Interior (m+m) w bad) (sg : σ=1 ∨ σ= -1) (lo : 725000 ≤ k)
    (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ m+m)
    (eq : Aligned frame31 k (m+m) w Y) (p : Parity (m+m) Y)
    (sym : ∀ i : Fin (m+m), w i.rev = σ*w i)
    (sym' : ∀ i : Fin (m+m), Y.coeff i.rev = σ*Y.coeff i) :
    Certificate (m+m) k (modulus (m+m)) (halfV σ (joint (m+m) k 923521))
      (front (traceAt w (m+m))) (front (valuesOf Y (m+m))) := by
  have t : ∀ i : Fin m, σ * Y.coeff (rightOf i) = Y.coeff (leftOf i) := by
    intro i
    rw [rightOf,sym']
    rcases sg with rfl|rfl <;> ring
  have g : SymInt m σ (valuesOf Y (m+m)) := by
    intro i
    rw [valuesOf,valuesOf,t,sub_self]
    exact dvd_zero _
  have e : avg σ (traceAt w (m+m)) = front (traceAt w (m+m)) := by
    funext i
    simp only [avg,front,traceAt,rightOf,sym]
    rcases sg with rfl|rfl <;> push_cast <;> ring
  have v : avgZ σ (valuesOf Y (m+m)) = front (valuesOf Y (m+m)) := by
    funext i
    simp only [avgZ,front,valuesOf,t]
    omega
  rw [←e,←v]
  exact folded s sg lo hi pn eq p g

end Wide

end
end Shortest.Frequency
