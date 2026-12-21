import Arithmetic.Pad
import Arithmetic.Taylor
import Arithmetic.Oscillating

/-! The exact derivative in (30), and the corresponding power moment. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k n : ℕ} {a : ℝ} {s : Finset ℕ}

theorem top_hasse {R : Type} [CommRing R] (Q : R[X]) (k : ℕ) :
    eval 1 (hasseDeriv k ((X-1)^k * Q)) = eval 1 Q := by
  rw [← taylor_coeff]
  have h := _root_.map_mul (taylorAlgHom (1:R)) ((X-1)^k) Q
  rw [_root_.map_pow,_root_.map_sub,map_one,taylorAlgHom_apply,taylorAlgHom_apply,taylor_X,C_1,
    add_sub_cancel_right,taylorAlgHom_apply] at h
  rw [h,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,taylor_coeff]
  simp

theorem top_derivative {R : Type} [CommRing R] (Q : R[X]) (k : ℕ) :
    eval 1 (derivative^[k] ((X-1)^k * Q)) = (k.factorial:R) * eval 1 Q := by
  rw [← factorial_smul_hasseDeriv]
  change eval 1 (k.factorial • hasseDeriv k ((X-1)^k * Q)) = _
  rw [nsmul_eq_mul,eval_mul,eval_natCast,top_hasse]

theorem thirty (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) :
    eval 1 (derivative^[k] (pad m k s)) =
      (k.factorial:ℤ)*scalarProduct m k s := by
  rw [pad_eq hm hk ha hs ht,top_derivative,product_eval _ _ (fun _ he => powers_primePow (ht he))]

theorem top_pair (Q : ℂ[X]) (k : ℕ) :
    pair ((X-1)^k * Q) 1 k = (k.factorial:ℂ) * eval 1 Q := by
  induction k with
  | zero => simp [pair_zero]
  | succ k ih =>
    have hh := (pair_dvd (one_ne_zero : (1:ℂ) ≠ 0) k _).mp
      (dvd_mul_right ((X-C (1:ℂ))^k) Q)
    rw [C_1] at hh
    rw [pow_succ',mul_assoc,← C_1,pair_step,Finset.sum_range_succ,C_1,sum_eq_zero]
    · rw [zero_add,Nat.choose_succ_self_right,ih,one_mul,Nat.factorial_succ,Nat.cast_mul]
      ring
    · intro i hi
      rw [hh i (mem_range.mp hi),mul_zero]

end
end Arithmetic
