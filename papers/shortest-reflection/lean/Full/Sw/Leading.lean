import Sw.Expose
import Sw.Recovery

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d D b h n k : ℕ} {a : Seq ℂ} {H : ℝ} {μ : ℕ → ℕ} {s : Finset ℕ}

theorem Bound.diff (q : Bound n a H) (l : k + b*h ≤ n) :
    Bound k (act (delta h^b) a) (2^b*H) := by
  induction b generalizing k with
  | zero =>
    rw [pow_zero,act_one,pow_zero,one_mul]
    exact q.short (by omega)
  | succ b ih =>
    rw [Nat.succ_mul] at l
    have u := ih (k:=k+h) (by omega)
    rw [act_pow]
    intro i hi
    rw [act_delta,pow_succ',mul_assoc,two_mul]
    exact le_trans (norm_sub_le ..) (add_le_add (u _ (by omega)) (u _ (by omega)))

theorem Bound.scale (q : Bound n a H) (D : ℕ) :
    Bound n (act (C (D:ℤ)) a) (D*H) := by
  intro i hi
  rw [act_C,Int.cast_natCast,norm_mul]
  simpa using mul_le_mul_of_nonneg_left (q i hi) (Nat.cast_nonneg (α:=ℝ) D)

def cost (d : ℕ) (s : Finset ℕ) (μ : ℕ → ℕ) := ∏ e ∈ s, price d e (μ e)
def radius (d : ℕ) (s : Finset ℕ) (μ : ℕ → ℕ) := d+d+∑ e ∈ s, μ e*(d*e)
def fieldP (s : Finset ℕ) (μ : ℕ → ℕ) := ∏ e ∈ s, phi e ^ μ e

theorem leading (hd : 0 < d) (hs : ∀ e ∈ s, 0 < e ∧ e ≠ d)
    (kill : act (phi d) (act (phi d ^ b) (act (fieldP s μ) a)) = 0)
    (hit : act (phi d ^ b) (act (fieldP s μ) a) ≠ 0)
    (whole : Integral (act (phi d ^ b) (act (fieldP s μ) a)))
    (pos : 0 ≤ H) (bound : Bound n a H) (len : radius d s μ + b*(h*d) ≤ n) :
    (h:ℝ)^b ≤ d*((cost d s μ:ℝ)*(2^b*H)) := by
  obtain ⟨pay,pc⟩ := others hd hs μ
  obtain ⟨v,hv,nv,iv,eq⟩ := expose hd pc pay kill hit whole
  have hj : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  obtain ⟨j,hj⟩ := hj
  rw [(period hv).remainder j] at hj
  have high := iv.large hj
  have close := (bound.diff len).scale (cost d s μ)
  have f := (eq h)
  have target := op_phi (C ((h^b:ℕ):ℤ)) hv
  have fit : j%d + d + (∑ e ∈ s, μ e*(d*e)) ≤ radius d s μ := by
    have hm := Nat.mod_lt j hd
    unfold radius
    omega
  have test := isolation hd hs f target
    (show (0:ℝ) ≤ cost d s μ*(2^b*H) by positivity)
    (by rw [sub_add_cancel]; exact close) fit
  rw [act_C,norm_mul] at test
  simp at test
  exact le_trans (le_mul_of_one_le_right (by positivity) high) test

end
end Shortest.Frequency
