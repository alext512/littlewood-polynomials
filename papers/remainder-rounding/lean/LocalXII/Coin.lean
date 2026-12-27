import LocalXII.Account

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

def stepBits (D n : ℕ) := (2*D+2) * Spec.digits n
def shiftBits (D n : ℕ) := D * stepBits D n

theorem stride_bound (p : 0 < n) (j : ℕ) : stride n j ≤ n := by
  rcases Nat.eq_zero_or_pos j with rfl|a
  · simpa [stride] using p
  have t := (stride_bracket p a).2
  have one := Nat.le_mul_of_pos_left n (by omega : 0 < 3*j)
  by_contra! h
  have := Nat.mul_le_mul_left (3*j) h
  rw [Nat.mul_succ] at this
  omega

theorem boxDiv_bound {e : Entry} (h : Small D e) (long : 100*D^7 ≤ n) :
    0 < boxDiv e.s D e.g ∧ boxDiv e.s D e.g ≤ n^D := by
  obtain ⟨p,le⟩ := mem_Icc.mp h.mem
  have hd := p.trans le
  have bound : D*D ≤ n :=
    (show D*D ≤ D^3 by rw [← sq]; exact Nat.pow_le_pow_right hd (by decide)).trans
      (by have := (long_enough hd long).2; omega)
  refine ⟨Finset.prod_pos fun i hi => pow_pos (Nat.mul_pos p (mem_Icc.mp hi).1) _,?_⟩
  have hn := (Nat.mul_pos hd hd).trans_le bound
  refine le_trans (b := ∏ t ∈ Icc 1 D, n^e.g t)
    (Finset.prod_le_prod' ?_) ?_
  · intro i hi
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul le (mem_Icc.mp hi).2).trans bound) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right hn h.mass

theorem token_bound {e : Entry} (h : Small D e) (long : 100*D^7 ≤ n) :
    0 < token D n e ∧ token D n e ≤ 2^stepBits D n := by
  have two : 2 ≤ n := by
    obtain ⟨p,le⟩ := mem_Icc.mp h.mem
    have := (long_enough (p.trans le) long).1
    omega
  have hn : 0 < n := by omega
  have nn : n ≤ 2^Spec.digits n := by
    have : 2*n < 2^Spec.digits n := Nat.lt_pow_succ_log_self (by decide) _
    omega
  obtain ⟨p,u⟩ := boxDiv_bound h long
  let j := before e.g e.s e.s
  have z : 0 < stride n j := stride_pos hn j
  have hi : stride n j ^ j ≤ n^D :=
    (Nat.pow_le_pow_left (stride_bound hn j) _).trans (Nat.pow_le_pow_right hn h.index)
  change 0 < 2 * stride n j ^ j * (boxDiv e.s D e.g * (n/2)) ∧ _ ≤ _
  refine ⟨by
    have : 0 < n/2 := by omega
    positivity,?_⟩
  apply (Nat.mul_le_mul (Nat.mul_le_mul two hi) (Nat.mul_le_mul u (Nat.div_le_self n 2))).trans
  unfold stepBits
  rw [mul_comm (2*D+2),pow_mul]
  convert Nat.pow_le_pow_left nn (2*D+2) using 1
  ring

end Cost

end
end LocalXII
