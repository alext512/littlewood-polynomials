import Sw.SmallMatched

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 200000

variable {v : Tag} {p i j d k n r a b c m t W M D R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

def stencil : List ℤ → ℤ[X] → ℤ[X]
  | [],_ => 0
  | t::ts,X => C t + X * stencil ts X

theorem stencil_step (ht : Z.natDegree < d) (t : ℤ) (ts : List ℤ) (i : ℕ) :
    (stencil (t::ts) (X^d)*Z).coeff i =
      if d ≤ i then (stencil ts (X^d)*Z).coeff (i-d) else t*Z.coeff i := by
  rw [stencil,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']
  split
  next h => rw [coeff_eq_zero_of_natDegree_lt (ht.trans_le h),mul_zero,zero_add]
  rw [add_zero]

theorem stencil_stop (ht : Z.natDegree < d) (hi : B.length*d ≤ i) :
    (stencil B (X^d)*Z).coeff i = 0 := by
  induction B generalizing i with
  | nil => simp [stencil]
  | cons t ts ih =>
    rw [List.length_cons,Nat.succ_mul] at hi
    rw [stencil_step ht,if_pos (by omega)]
    exact ih (by omega)

theorem stencil_cap (ht : Z.natDegree < d) (C : ℤ) (hp : 0 ≤ C)
    (lo : ∀ i, (W:ℤ)*|Z.coeff i| ≤ C) (h : ∀ t ∈ B, |t| ≤ (b:ℤ)) (i : ℕ) :
    (W:ℤ)*|(stencil B (X^d)*Z).coeff i| ≤ C*b := by
  induction B generalizing i with
  | nil =>
    simp only [stencil,zero_mul,coeff_zero,abs_zero,mul_zero]
    positivity
  | cons t ts ih =>
    rw [stencil_step ht]
    split
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _
    rw [abs_mul,mul_left_comm,mul_comm C]
    exact mul_le_mul (h t (List.mem_cons_self ..)) (lo _) (by positivity) (by positivity)

end Refinement

end
end Shortest.Frequency
