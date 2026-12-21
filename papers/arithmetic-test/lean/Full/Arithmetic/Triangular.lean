import Arithmetic.Harmonics

/-! Delete all other roots, then recover the coefficients of one wave
from highest to lowest. The diagonal has the precise factorial. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D d h i : ℕ} {f : ℕ → ℕ} {v : ℕ → ℂ} {c : Coeffs D f} {z : ℂ}

def isolate (f : ℕ → ℕ) (t : Root D) (h : ℕ) : ℂ[X] :=
  (X-C (rate t))^h * side D t.1 f (rate t)

theorem diagonal (hz : z ≠ 0) (h : ℕ) (P : ℂ[X]) :
    pair ((X-C z)^h * P) z h = z^h * h.factorial * eval z P := by
  induction h with
  | zero => simp [pair_zero]
  | succ h ih =>
    rw [pow_succ',mul_assoc,pair_step,Finset.sum_range_succ,Nat.choose_succ_self_right]
    have he : ∑ i ∈ range h, ((h+1).choose i:ℂ) * pair ((X-C z)^h * P) z i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [(pair_dvd hz h _).mp (dvd_mul_right _ P) _ (mem_range.mp hi),mul_zero]
    rw [he,zero_add,ih,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

theorem other_root {s t : Root D} (hne : s ≠ t) (f : ℕ → ℕ) (h : ℕ) :
    (X-C (rate s))^(f s.1) ∣ isolate f t h := by
  have he := layers_root s.1.property (primitive s) f
  rw [layers_side t.1.property (primitive t)] at he
  have hcop := isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((rate_inj D).ne hne)))
  exact dvd_mul_of_dvd_right (hcop.pow.dvd_of_dvd_mul_left he) _

theorem below (t : Root D) (f : ℕ → ℕ) (hi : i < h) :
    pair (isolate f t h) (rate t) i = 0 :=
  (pair_dvd (rate_ne t) h _).mp (dvd_mul_right _ _) _ hi

theorem Expanded.filtered (hc : Expanded v c) (t : Root D) (h : ℕ) :
    drive (isolate f t h) v 0 =
      ∑ i : Fin (f t.1), c t i * pair (isolate f t h) (rate t) i := by
  rw [hc,sum_eq_single_of_mem t (mem_univ t)]
  intro s _ hne
  apply sum_eq_zero
  intro i _
  rw [(pair_dvd (rate_ne s) _ _).mp (other_root hne f h) _ i.isLt,mul_zero]

theorem diagonal_ne (hf : ∀ i ∈ Icc 1 D, f i ≤ D) (t : Root D) (h : ℕ) :
    pair (isolate f t h) (rate t) h ≠ 0 := by
  rw [isolate,diagonal (rate_ne t)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (rate_ne _))
    (by exact_mod_cast (Nat.factorial_pos h).ne')) (side_ne t.1.property (primitive t) hf)

theorem Expanded.recover (hc : Expanded v c) (hf : ∀ i ∈ Icc 1 D, f i ≤ D)
    (t : Root D) (i : Fin (f t.1)) :
    c t i = (drive (isolate f t i) v 0 - ∑ j ∈ univ.erase i,
      c t j * pair (isolate f t i) (rate t) j) / pair (isolate f t i) (rate t) i := by
  rw [eq_div_iff (diagonal_ne hf t _),hc.filtered t i,← add_sum_erase _ _ (mem_univ i),
    add_sub_cancel_right]

theorem Expanded.unique {c' : Coeffs D f} (hc : Expanded v c) (hc' : Expanded v c')
    (hf : ∀ i ∈ Icc 1 D, f i ≤ D) : c = c' := by
  funext t i
  induction i using WellFounded.induction (wellFounded_gt (α := Fin (f t.1))) with
  | h i ih =>
    rw [hc.recover hf t i,hc'.recover hf t i]
    congr 2
    apply sum_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · rw [below t f (show j.val < i.val from h),mul_zero,mul_zero]
    · rw [ih j h]

end
end Arithmetic.Harmonic
