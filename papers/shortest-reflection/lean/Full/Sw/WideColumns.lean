import Sw.WideMass
import Sw.Compressed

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

theorem column (p : 2 ≤ n) (k' : 0 < k) (t : Fin (k+923521)) :
    ∑ i, |joint n k 923521 i t| ≤ (n:ℤ)^k := by
  have pos : 0 < n := by omega
  have lx : 1 ≤ (n:ℤ) := by exact_mod_cast pos
  have h (i : Fin n) : |joint n k 923521 i t| ≤ (n:ℤ)^(k-1) := by
    rw [joint]
    split
    next ht =>
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.pow_le_pow_left i.isLt.le t.val).trans
        (Nat.pow_le_pow_right pos (by omega : t.val ≤ k-1))
    split
    · rw [abs_one]; exact one_le_pow₀ lx
    rw [abs_zero]; positivity
  have a := sum_le_sum (s:=univ) (fun i _ => h i)
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←pow_succ',
    Nat.sub_add_cancel k'] at a

theorem col_budget (p : 2 ≤ n) (k' : 0 < k) (h : k ≤ 1028812880431) :
    Biased.budget (joint n k 923521) (modulus n) := by
  intro t
  refine lt_of_le_of_lt (column p k' t) ?_
  have step (v : ℕ) (u : k < v) : (n:ℤ)^k < (↑(n^v:ℕ):ℤ) := by
    exact_mod_cast Nat.pow_lt_pow_right p u
  exact step 1028812880433 (lt_of_le_of_lt h (by decide))

theorem mirror_budget (p : 2 ≤ m+m) (k' : 0 < k) (h : k ≤ 1028812880431)
    (sg : σ=1 ∨ σ= -1) :
    Biased.budget (halfV σ (joint (m+m) k 923521)) (modulus (m+m)) :=
  fun i => (half_cost sg _ i).trans_lt (col_budget p k' h i)

theorem clears (s : Interior n w bad) (V : Biased.Table n d) (co : Columns k 923521 V)
    (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ n)
    (eq : Aligned frame31 k n w Y) :
    Clears n k V (modulus n) (traceAt w n) (valuesOf Y n) := by
  intro a e
  obtain ⟨z,_,t⟩ := charge_full s V co lo hi pn a e
  exact ⟨z,t Y eq⟩

theorem mirrored (s : Interior (m+m) w bad) (co : Columns k 923521 (totalV σ A))
    (sg : σ=1 ∨ σ= -1) (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (pn : 2^5703028 ≤ m+m) (eq : Aligned frame31 k (m+m) w Y)
    (ok : SymInt m σ (valuesOf Y (m+m))) :
    Clears (m+m) k (halfV σ A) (modulus (m+m))
      (avg σ (traceAt w (m+m))) (avgZ σ (valuesOf Y (m+m))) := by
  intro a e
  obtain ⟨small,_,z⟩ := charge_folded s A co sg lo hi pn a e
  have t := z Y eq
  refine ⟨fun i => ?_,?_⟩
  · simpa only [doubled_left] using small (leftOf i)
  simp_rw [mul_sub,sum_sub_distrib,sub_eq_zero,mul_comm (doubled _ _ _)] at t
  simp_rw [mul_sub,sum_sub_distrib,sub_eq_zero,mul_comm (angles _ _ _)]
  exact avg_equal ok t

end Wide

end
end Shortest.Frequency
