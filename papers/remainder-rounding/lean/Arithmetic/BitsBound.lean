import Arithmetic.ListHeight
import Arithmetic.Sizes

/-! Explicit bits per signed coefficient and for the entire class list.
Here d denotes the total degree. One additional bit stores the sign. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def classBits (n d : ℕ) := (ell (n+d+2)+1) * (3*(d+1)) + 1

variable {m n d k : ℕ} {a : ℝ} {s : Finset ℕ}

theorem integerHeight_le (n d : ℕ) :
    integerHeight n d ≤ (n+d+2)^(3*(d+1)) := by
  let b := n+d+2
  have hb : 2 ≤ b := by unfold b; omega
  have hp := Nat.pow_le_pow_left hb d
  have hc : (n+d).choose d ≤ b^d :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by unfold b; omega) d)
  have he : 2^d * (n+1) * (n+d).choose d ≤ b^(2*d+1) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hp (by unfold b; omega : n+1 ≤ b)) hc).trans_eq ?_
    rw [show 2*d+1 = d+1+d by omega,pow_add,pow_succ]
  have hr : remainderHeight n d ≤ b^(2*d+2) := by
    have hh := Nat.mul_le_mul_right (b^(2*d+1)) hb
    rw [show 2*d+2 = 2*d+1+1 by omega,pow_succ']
    have hh' : 0 < b^(2*d+1) := pow_pos (by omega) _
    unfold remainderHeight
    omega
  have hq : (d+1)^d ≤ b^(d+1) := (Nat.pow_le_pow_left
    (by unfold b; omega : d+1 ≤ b) d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (Nat.mul_le_mul hr hq).trans_eq (by rw [← pow_add]; congr 1; omega)

theorem integerHeight_lt (n d : ℕ) :
    integerHeight n d < 2^(classBits n d-1) := by
  apply (integerHeight_le n d).trans_lt
  rw [classBits,Nat.add_sub_cancel,pow_mul 2]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (by omega)

theorem classBits_le (hm : Room m) (hn : InBlock m n) (hd : d+1 ≤ m^14) :
    classBits n d ≤ m^16 := by
  have h0 := hm.1
  have he : ell (n+d+2) ≤ m+2 := by
    have hh := hm.2.2
    have hx := hn.2
    have hupper : n+d+2 ≤ block (m+2) := by
      rw [block_succ,block_succ]
      omega
    exact (Nat.log_mono_right hupper).trans_eq (Nat.log_pow (by decide) _)
  have h1 : ell (n+d+2)+1 ≤ 2*m := by omega
  have h2 := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 3 hd)
  have he' : 2*m*(3*m^14) = 6*m^15 := by ring
  have hh : 7*m^15 ≤ m^16 := by
    rw [show m^16 = m*m^15 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hp : 0 < m^15 := pow_pos (by omega) _
  unfold classBits
  omega

theorem class_list_bits (hm : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a) :
    (listPoly (retained m k a)).natDegree *
      classBits n ((orderPoly m k)*(listPoly (retained m k a))).natDegree ≤ m^30 := by
  have := hm.1
  have hb := (hm.order_le hk).trans (by omega : block m ≤ 2*block m)
  have hd := total_size hm.1 hm.2.1 hk hb (retained_sub_extra (by omega) ha.1)
  rw [natDegree_mul (order_monic (by omega) hb).ne_zero (list_monic _).ne_zero]
  have he := classBits_le hm hn hd
  refine (Nat.mul_le_mul (by omega : (listPoly (retained m k a)).natDegree ≤ m^14)
    he).trans_eq ?_
  ring

end
end Arithmetic
