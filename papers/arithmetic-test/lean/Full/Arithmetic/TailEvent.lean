import Arithmetic.ChoosePair

/-! A pair whose conditional errors are small has many tails for which
the two actual means are separated and one is away from either endpoint. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

def interior (a : ℝ) (x : ℝ) : ℝ := if a/32 ≤ 1-|x| then 1 else 0
def between (D x y : ℝ) : ℝ := if D/2 ≤ |x-y| ∧ |x-y| ≤ 3*D/2 then 1 else 0

variable {J L r s : ℕ} {u c : ℕ → ℝ} {a D x y b b' : ℝ}

theorem between_bound (h : D = |b-b'|) (x y : ℝ) :
    D/2 * (1 - between D x y) ≤ |x-b|+|y-b'| := by
  rw [between]
  split_ifs with he
  · rw [sub_self,mul_zero]
    positivity
  · rw [sub_zero,mul_one]
    rw [not_and_or] at he
    rcases he with he|he
    · have h₁ := abs_sub_le b x b'
      rw [abs_sub_comm b x] at h₁
      linarith only [h,h₁,abs_sub_le x y b',he]
    · have h₁ := abs_sub_le b b' y
      rw [abs_sub_comm b' y] at h₁
      linarith only [h,abs_sub_le x b y,h₁,he]

theorem between_interior (ha : a/8 ≤ D) (hd : D ≤ 1/2) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    between D x y ≤ interior a x + interior a y := by
  rw [between,interior,interior]
  split_ifs with h h₁ h₂ <;> try norm_num
  rename_i h₂
  have ht := abs_sub_le_iff.mp h.2
  have hxy := h.1
  rw [abs_le] at hx hy
  rw [le_abs] at hxy
  rw [not_le,sub_lt_comm,lt_abs] at h₁ h₂
  rcases hxy with hxy|hxy <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    linarith only [ha,hd,hx.1,hx.2,hy.1,hy.2,ht.1,ht.2,hxy,h₁,h₂]

theorem abundant_tails (hj : 0 < J) (hc : Function.Periodic c L)
    (hd : D = |c r - c s|) (hp : 0 < D)
    (he : fiberError J L u c r + fiberError J L u c s < D/8) :
    1/2 ≤ mean J (fun i => between D (u (r+i*L)) (u (s+i*L))) := by
  have h : mean J (fun i => D/2*(1-between D (u (r+i*L)) (u (s+i*L)))) ≤
      fiberError J L u c r + fiberError J L u c s := by
    change _ ≤ mean J (fun i => |u (r+i*L)-c (r+i*L)|) +
      mean J (fun i => |u (s+i*L)-c (s+i*L)|)
    rw [← mean_add]
    refine mean_le fun i _ => ?_
    rw [repeats hc (dvd_mul_left L i) r,repeats hc (dvd_mul_left L i) s]
    exact between_bound hd _ _
  rw [mul_mean,mean_sub,mean_const hj] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,he,hp]

end
end Arithmetic.ContinuousTime
