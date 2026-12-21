import Sw.Halves

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

theorem power_left (a : ℝ) (l : d < k) : Plain k (fun j => (a-(j:ℝ))^d) := by
  apply act_kill (pow_dvd_pow _ (show d+1 ≤ k from l))
  clear l
  induction d with
  | zero =>
    funext j
    simp [act_delta]
  | succ d ih =>
    let f : Seq ℝ := fun j => (a-(j:ℝ))^d
    have e : (fun j : ℕ => (a-(j:ℝ))^(d+1)) = a • f - (fun j : ℕ => (j:ℝ)*f j) := by
      funext i; simp [f,pow_succ',sub_mul]
    have y : act (delta 1^(d+1+1)) f = 0 := by rw [act_pow,show act (delta 1^(d+1)) f=0 from ih,act_nil]
    rw [e,act_minus,act_scale,y,smul_zero,difference_next ih,sub_zero]

def backwards (V : Biased.Table n d) : Biased.Table n d := fun i j => V i.rev j

theorem rev_val (i : Fin n) : i.rev.val = n-1-i.val := by
  simp only [Fin.rev]
  omega

theorem joint_back (n k q : ℕ)  :
    Columns k q (backwards (joint n k q)) := by
  intro j
  by_cases h : j.val < k
  · have e (i : Fin n) : ((i.rev.val:ℕ):ℝ) = ((n-1:ℕ):ℝ) - i.val := by
      rw [rev_val,Nat.cast_sub (by omega)]
    simp only [backwards,joint,if_pos h,Int.cast_pow,Int.cast_natCast,e]
    exact InSpan.plain (power_left _ h)
  let c : Seq ℝ := fun i => if (((n-1:ℕ):ℤ)-i)%q = ((j.val-k:ℕ):ℤ) then 1 else 0
  have y : Repeats q c := by
    intro i
    simp only [c,Nat.cast_add,←sub_sub,Int.sub_emod_right]
  convert InSpan.periodic (n:=n) (k:=k) y using 1
  funext i
  have e : ((n-1:ℕ):ℤ)-i.val = i.rev.val := by rw [rev_val,Nat.cast_sub (show i.val ≤ n-1 by omega)]
  simp only [c,backwards,joint,if_neg h,e,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
    ←Int.natCast_emod,Int.ofNat_inj]

end
end Shortest.Frequency
