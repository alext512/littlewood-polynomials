import Symmetry.Period
import Symmetry.Descent

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A purely rational projection. At the overlap the extra constant
is ruled out by the original large-period annihilator. -/

variable {a b k Z : ℕ} {u : Seq ℝ}

theorem act_scale (P : ℤ[X]) (c : ℝ) (u : Seq ℝ) :
    act P (c • u) = c • act P u := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,act_range _ _ _ (Nat.lt_succ_self _),
    act_range _ _ _ (Nat.lt_succ_self _), Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem block_null (pos : 0 < k) (p : Repeats 29 u)
    (h : act (block Z 29 ^ k) u = 0) : act (block Z 29) u = 0 := by
  have t : Repeats Z (act (block Z 29) u) := by
    rw [repeats_iff, ← act_mul,mul_comm, ← block_difference]
    exact act_kill (delta_dvd (dvd_mul_right _ _)) (repeats_iff.mp p)
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ,act_mul] at h
    funext j
    have e := congrFun h j
    rw [t.block_pow,Pi.zero_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)

def complement (Z : ℕ) := C 29 - block Z 29

theorem complement_pow (h : act (block Z 29) u = 0) (k : ℕ) :
    act (complement Z ^ k) u = ((29:ℝ)^k) • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [act_pow,ih,act_scale,complement,act_sub,h,sub_zero]
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,act_C,Int.cast_ofNat,pow_succ,mul_assoc]

theorem split_mode (hk : 0 < k)
    (h : act (delta (29*Z) ^ k) u = 0)
    (p : Repeats 29 (act (delta Z ^ k) u)) :
    ∃ a c : Seq ℝ, u = a + c ∧ act (delta Z ^ k) a = 0 ∧ Repeats 29 c := by
  rw [block_difference,mul_pow,act_mul] at h
  have z := block_null hk p h
  let c : Seq ℝ := ((29:ℝ)^k)⁻¹ • act (complement Z ^ k) u
  have d : delta Z ^ k ∣ complement Z ^ k := by
    apply pow_dvd_pow_of_dvd
    simpa [complement] using block_center Z 29
  obtain ⟨Q,hQ⟩ := d
  refine ⟨u-c,c,(sub_add_cancel _ _).symm,?_,?_⟩
  · rw [act_minus,sub_eq_zero]
    unfold c
    rw [act_scale,act_swap,complement_pow z,inv_smul_smul₀ (by positivity : (29:ℝ)^k ≠ 0)]
  · unfold c
    rw [hQ,mul_comm,act_mul]
    intro j
    simp only [Pi.smul_apply,(p.op Q) j]

end

end Symmetry
