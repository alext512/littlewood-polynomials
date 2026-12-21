import Sw.TrimStart
import Sw.Wave

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

open Real

open Reflection

theorem difference_int (k i : ℕ) :
    act (delta 1 ^ k) (fun j => (j:ℤ)^k) i = (k.factorial:ℤ) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have e : (fun j : ℕ => (j:ℤ)^(k+1)) = fun j : ℕ => (j:ℤ)*(j:ℤ)^k :=
      funext fun _ => pow_succ' _ _
    rw [e,difference_linear (fun j => (j:ℤ)^k),ih,power_order (Nat.lt_succ_self _),
      Pi.zero_apply,mul_zero,zero_add,Nat.factorial_succ]
    push_cast
    rfl


theorem difference_read {f : Word} (h : poly n f = (X-1)^r * F) :
    Reflection.moment n f r = (r.factorial:ℤ) * F.eval 1 := by
  change Obstruction.moment n f r = _
  rw [←integer_moment]
  change act (poly n f) _ 0 = _
  rw [h,mul_comm,act_mul]
  have e : act ((X-1)^r) (fun j => (j:ℤ)^r) = (fun _ => (r.factorial:ℤ)) := by
    funext i; simpa only [delta,pow_one] using difference_int r i
  rw [e,act,eval_eq_sum]
  simp only [Polynomial.sum,one_pow,mul_one,Int.cast_id,mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem top_moment {f : Word} (hm : BoundedMoment P r (poly n f)) :
    0 < Reflection.moment n f r ∧ Reflection.moment n f r ≤
      4 * (r.factorial:ℤ)*P.eval 1 := by
  obtain ⟨Y,h,v,z⟩ := hm
  rw [difference_read h]
  have k : 0 < (r.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos r
  exact ⟨mul_pos k v,(mul_le_mul_of_nonneg_left z k.le).trans (le_of_eq (by ring))⟩

end Refinement

end
end Shortest.Frequency
