import Arithmetic.Action
import Arithmetic.Taylor

/-! Vanishing of all oscillating power sums below a specified order is
equivalent to divisibility by the corresponding linear factor power. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def oscillation (z : ℂ) (r j : ℕ) := z^j * (j:ℂ)^r
def pair (P : ℂ[X]) (z : ℂ) (r : ℕ) := drive P (oscillation z r) 0

variable {P Q : ℂ[X]} {z : ℂ} {r b : ℕ}

theorem oscillation_diff (z : ℂ) (r j : ℕ) :
    drive (X-C z) (oscillation z r) j =
      z * ∑ i ∈ range r, (r.choose i:ℂ) * oscillation z i j := by
  have he : drive (X:ℂ[X]) = stepEnd ℂ := by rw [drive,aeval_X]
  rw [drive_sub,Pi.sub_apply,drive_C,he]
  change oscillation z r (j+1) - _ = _
  simp only [oscillation,pow_succ,Nat.cast_succ,add_pow,one_pow,mul_one,
    Finset.sum_range_succ,Nat.choose_self,Nat.cast_one]
  rw [mul_add,mul_assoc,sub_eq_iff_eq_add]
  have hw : (∑ i ∈ range r, (r.choose i:ℂ) * (z^j * (j:ℂ)^i)) =
      z^j * ∑ i ∈ range r, (j:ℂ)^i * r.choose i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hw]
  ring

theorem pair_zero (P : ℂ[X]) (z : ℂ) : pair P z 0 = eval z P := by
  rw [pair,drive_range _ _ _ (Nat.lt_succ_self _),eval_eq_sum_range]
  simp [oscillation]

theorem pair_step (P : ℂ[X]) (z : ℂ) (r : ℕ) :
    pair ((X-C z)*P) z r = z * ∑ i ∈ range r, (r.choose i:ℂ) * pair P z i := by
  rw [pair,mul_comm,drive_mul,drive_range _ _ _ (Nat.lt_succ_self _)]
  simp only [oscillation_diff,pair,drive_range P _ _ (Nat.lt_succ_self _),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pair_lower (hz : z ≠ 0)
    (h : ∀ i < b+1, pair ((X-C z)*P) z i = 0) : ∀ i < b, pair P z i = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := h (i+1) (by omega)
    rw [pair_step,Finset.sum_range_succ,Nat.choose_succ_self_right] at he
    have hh : ∑ j ∈ range i, ((i+1).choose j:ℂ) * pair P z j = 0 :=
      sum_eq_zero fun j hj => by rw [ih _ (mem_range.mp hj) ((mem_range.mp hj).trans hi),mul_zero]
    rw [hh,zero_add] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz)).resolve_left (by exact_mod_cast i.succ_ne_zero)

theorem pair_dvd (hz : z ≠ 0) (b : ℕ) (P : ℂ[X]) :
    (X-C z)^b ∣ P ↔ ∀ r < b, pair P z r = 0 := by
  induction b generalizing P with
  | zero => simp
  | succ b ih =>
    constructor
    · rintro ⟨Q,rfl⟩
      rw [pow_succ',mul_assoc]
      intro r hr
      rw [pair_step,sum_eq_zero,mul_zero]
      intro i hi
      have hh := (ih _).mp (dvd_mul_right ((X-C z)^b) Q)
      rw [hh _ (by have := mem_range.mp hi; omega),mul_zero]
    · intro h
      have h0 := h 0 (Nat.succ_pos _)
      rw [pair_zero] at h0
      obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot z from h0)
      rw [pow_succ']
      exact mul_dvd_mul_left _ ((ih Q).mpr (pair_lower hz h))

theorem pair_word (w : ℕ → ℂ) (z : ℂ) (n r : ℕ) :
    pair (wordPoly ℂ n w) z r = ∑ j ∈ range n, w j * z^j * (j:ℂ)^r := by
  simp only [pair,wordPoly,drive_sum,drive_mul,drive_C,drive_Xpow,zero_add,oscillation,mul_assoc]

end
end Arithmetic
